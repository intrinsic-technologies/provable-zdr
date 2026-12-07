import ProvableZdr.Llama2c.Parts.ChatLoop.FgetsLoop.Closure
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers

namespace ProvableZdr.Llama2c.Parts.ChatLoop.FgetsLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Musl.Stdio
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Parts.Chat Parts.Chat.NativePrompt

/-! ### 1. Disjunctive slice bind -/

/-- Map the postcondition of a `ChatSlice` without adding any step. -/
theorem mapSlice {l ds point mid dest p x}
    (seg : ChatSlice l ds point mid p x)
    (f : ∀ {q y}, mid q y → dest q y) :
    ChatSlice l ds point dest p x := by
  obtain ⟨live, atStart, step⟩ := seg
  exact ⟨live, atStart, fun h => ⟨(step h).1, fun stop go eff => ((step h).2 stop go eff).imp_right f⟩⟩

/-- Bind when the first slice either already reaches `dest` or hands off to `mid`. -/
theorem bindOr {l ds point} {mid dest : ChatPred} {p x}
    (first : ChatSlice l ds point (fun q y => dest q y ∨ mid q y) p x)
    (next : ∀ {q y}, mid q y → ChatSlice l ds point dest q y) :
    ChatSlice l ds point dest p x := by
  obtain ⟨live, atStart, step⟩ := first
  refine ⟨fun q y => live q y ∨ ChatSlice l ds point dest q y, .inl atStart, ?_⟩
  rintro q y (h | ⟨tail, h, run⟩)
  · refine ⟨(step h).1, fun stop go eff => ?_⟩
    rcases (step h).2 stop go eff with more | (done | hand)
    · exact .inl (.inl more)
    · exact .inr done
    · exact .inl (.inr (next hand))
  · refine ⟨(run h).1, fun stop go eff => ?_⟩
    rcases (run h).2 stop go eff with more | done
    · exact .inl (.inr ⟨tail, more, run⟩)
    · exact .inr done

/-! ### 2. Transport lemmas across `TimersExpired` -/

theorem timers_memByte {m k : KernelData} (el : TimersExpired m k) (x : Ptr) :
    memByte k x = memByte m x := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem timers_memLoad {m k : KernelData} (el : TimersExpired m k) (a : Ptr) (bits : Nat) :
    memLoad k a bits = memLoad m a bits := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem timers_space {m k : KernelData} (el : TimersExpired m k) :
    k.currentSpace? = m.currentSpace? :=
  el.memory.1

theorem timers_fs {m k : KernelData} (el : TimersExpired m k) :
    k.fileSystem = m.fileSystem := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem timers_taskEntry {m k : KernelData} {tid : Tid}
    (el : TimersExpired m k) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid :=
  h.of_tasks el.memory.2.2.1 el.memory.2.2.2

theorem timers_exitFrame {c} {m k : KernelData}
    (el : TimersExpired m k) (h : Fgets.ExitFrame c m) : Fgets.ExitFrame c k := by
  have hView : Memory.space k = Memory.space m := by simp [Memory.space, el.memory.1]
  exact ⟨fun i hi => ⟨(h.read i hi).1, Accessible.of_space' hView (h.read i hi).2⟩,
    fun i hi => (timers_memLoad el _ _).trans (h.saved i hi), h.low⟩

theorem timers_sentinel {p} {m k : KernelData}
    (el : TimersExpired m k) (h : Prompt.Sentinel m p) : Prompt.Sentinel k p :=
  (timers_memLoad el _ _).trans h

theorem timers_fgetsBytesKept {entry sp dst m0 m k}
    (el : TimersExpired m k) (h : FgetsBytesKept entry sp dst m0 m) :
    FgetsBytesKept entry sp dst m0 k :=
  fun x hx hs hd hi hb he => (timers_memByte el x).trans (h x hx hs hd hi hb he)

theorem timers_promptLine {p body} {m k : KernelData}
    (el : TimersExpired m k) (h : Prompt.Line m p body) : Prompt.Line k p body := by
  have hView : Memory.space k = Memory.space m := by simp [Memory.space, el.memory.1]
  exact ⟨h.ok, h.room.ofSpace hView, fun i hi => (timers_memLoad el _ _).trans (h.bytes i hi)⟩

theorem timers_pipeReadResult {l before p res rem phase} {m k : KernelData}
    (el : TimersExpired m k)
    (h : Guide.PipeReadResult l before { l.initial with external := m } p res rem phase) :
    Guide.PipeReadResult l before { l.initial with external := k } p res rem phase := by
  cases h with
  | line entry split line ret next =>
    exact .line entry split (timers_promptLine el line) ret (Guide.windowAfterTimers el next)
  | failed entry suffix ret next =>
    exact .failed entry suffix ret (Guide.windowAfterTimers el next)

theorem pipeInputWindow_of_ext {l s1 s2 suffix} (h : s2.external = s1.external)
    (w : PipeInputWindow l s1 suffix) : PipeInputWindow l s2 suffix := by
  obtain ⟨buf, hb, hp⟩ := w
  exact ⟨buf, h ▸ hb, by simpa only [Spec.Llama2c.pipeBytes, h] using hp⟩

/-! ### 3. Rebuilding `Mark` and running pure `fgets` steps/returns via `PureTransport` -/

/-- Rebuild `Mark` at any state reachable from `GatewayOf` via `FgetsBytesKept`. -/
theorem markAfterFgets {l ds t g q y}
    (gw : GatewayFacts l (atPrefix l ds) t g)
    (p0 : ChatPersistent l (atPrefix l ds) (Fgets.pushed g.c))
    (inv0 : HeapInv (heapEnv l) (Fgets.pushed g.c) t.J)
    (sorted0 : t.visits = 0 ↔ memLoad (Fgets.pushed g.c) (mainBase (atPrefix l ds) + 384) 64 = 0)
    (cur : Cursor l ds t.J t.visits q y)
    (per : ChatPersistent l (atPrefix l ds) y.machine.external)
    (fbk : FgetsBytesKept (atPrefix l ds) (g.c.rsp - 48) (Fgets.dest g.c) (Fgets.pushed g.c) y.machine.external)
    (hSp : y.machine.external.currentSpace? = (Fgets.pushed g.c).currentSpace?)
    (hFs : y.machine.external.fileSystem = (Fgets.pushed g.c).fileSystem) :
    Mark l ds t.J t.visits q y := by
  have hSpB := gw.geom.sp48_bounds p0
  have hDstB := gw.geom.dest_bounds p0
  have hSb := p0.layout.stackBase
  have hHi := p0.window.high
  have hDLo := gw.geom.hDstLo
  have hDHi := gw.geom.hDstHi
  have hDN : (Fgets.dest g.c).toNat = (mainBase (atPrefix l ds) + 968).toNat - guideDestOff t.site := by
    rw [gw.geom.hDst]; exact p0.window.at_ (by omega)
  have hInv : HeapInv (heapEnv l) y.machine.external t.J :=
    (FgetsBytesKept.heapInv p0 inv0 hSp hFs fbk (by omega) ⟨by omega, by omega⟩).1
  have hSlotEq : memLoad y.machine.external (mainBase (atPrefix l ds) + 384) 64 =
      memLoad (Fgets.pushed g.c) (mainBase (atPrefix l ds) + 384) 64 := by
    have hEq384 : mainBase (atPrefix l ds) + 384 = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 584 := by bv_omega
    have hNat384 : (mainBase (atPrefix l ds) + 384).toNat = (mainBase (atPrefix l ds) + 968).toNat - 584 := by
      rw [hEq384]; exact p0.window.at_ (by decide : 584 ≤ 32712)
    exact fbk.loadAboveOutsideDest p0 hSpB.2.1 (by omega) (by change _ + 8 ≤ _; omega) (.inr (by omega))
  exact cur.mark per hInv (by rw [hSlotEq]; exact sorted0)

/-- Transport a non-empty `StepsLe` inside `fgets` (built on `stack = []`) into `Chunk .input`. -/
theorem pureStep {l ds} {t : Turn} {p x blk body v m b B}
    (pure : PureTransport l ds)
    (mark : Mark l ds t.J t.visits p x)
    (hBody : (Img.Fn.fgets.ir Img.place_fgets).blocks blk = some (body Img.place_fgets))
    (hBStack : b.stack = []) (hNe : Fgets.block blk body v m [] ≠ b)
    (run : Running x l.tid (Fgets.block blk body v m (Guide.readFrames t.site mainCaller)))
    (steps : StepsLe Img.image B (Fgets.block blk body v m []) b) :
    Chunk .input l ds t.J t.visits (fun q y =>
      Cursor l ds t.J t.visits q y ∧
      Running y l.tid ((b.withStack (Guide.readFrames t.site mainCaller)).withStore y.machine.external) ∧
      TimersExpired b.cursor.store y.machine.external) p x := by
  obtain ⟨k, _, hSteps⟩ := steps
  cases k with
  | zero =>
    cases hSteps
    exact (hNe rfl).elim
  | succ n =>
    have hEnter : Thread.enter Img.image "fgets" blk v m [] = some (Fgets.block blk body v m []) := by
      rw [Thread.enter_of_func Fgets.lookup, hBody]; rfl
    have hStore : m = x.machine.external := (running_relation mark.agrees run).store
    have hApart : Basic.Space.FilesApart m := hStore ▸ mark.phys.kernel.filesApart
    have hSt := chatStack_readFrames t.site
    have hPath : PurePath l (Fgets.block blk body v m (Guide.readFrames t.site mainCaller)) (n + 1) :=
      fgetsPurePath hEnter hApart hSt hSteps
    have hLifted : StepsN Img.image (n + 1) (Fgets.block blk body v m (Guide.readFrames t.site mainCaller))
        (b.withStack (Guide.readFrames t.site mainCaller)) := by
      have h := hSteps.append (Guide.readFrames t.site mainCaller)
      simpa only [Fgets.block, Thread.withStack, hBStack, List.nil_append] using h
    exact Chunk.ofPure (pure mark.cursor run hLifted hPath)

/-- Transport an `ExecWithin` returning from `fgets` to `Guide.LineCall.result` into `Chunk .input`. -/
theorem pureExec {l ds t g p x blk body v m B out}
    (pure : PureTransport l ds)
    (gw : GatewayFacts l (atPrefix l ds) t g)
    (mark : Mark l ds t.J t.visits p x)
    (hBody : (Img.Fn.fgets.ir Img.place_fgets).blocks blk = some (body Img.place_fgets))
    (run : Running x l.tid (Fgets.block blk body v m (Guide.readFrames t.site mainCaller)))
    (exec : ExecWithin Img.image B (Fgets.block blk body v m []) out)
    (abi : g.c.Returns out) :
    Chunk .input l ds t.J t.visits (fun q y =>
      Cursor l ds t.J t.visits q y ∧
      Running y l.tid (Guide.LineCall.result t.site out.values y.machine.external mainCaller) ∧
      TimersExpired out.store y.machine.external) p x := by
  have hEnter : Thread.enter Img.image "fgets" blk v m [] = some (Fgets.block blk body v m []) := by
    rw [Thread.enter_of_func Fgets.lookup, hBody]; rfl
  have hStore : m = x.machine.external := (running_relation mark.agrees run).store
  have hApart : Basic.Space.FilesApart m := hStore ▸ mark.phys.kernel.filesApart
  have hSt := chatStack_readFrames t.site
  have hPop := Guide.LineCall.resume gw.gateway.args abi mainCaller
  obtain ⟨k, hSteps, hPath⟩ := fgetsExecPurePath (l := l) hEnter hApart hSt exec hPop
  exact Chunk.ofPure (pure mark.cursor run hSteps hPath)

/-- Initial `Fgets.ExitFrame` at `Fgets.pushed g.c`, directly from `GatewayFacts`. -/
theorem exitFrame0 {l entry t g} (gw : GatewayFacts l entry t g) :
    Fgets.ExitFrame g.c (Fgets.pushed g.c) := by
  have hNzP : ∀ x ∈ Fgets.spills g.c, x.1 ≠ 0 := by
    intro x hx
    simp only [Fgets.spills, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
  refine ⟨fun i _ => (Fgets.pushed_frame g.c).readable (gw.gateway.layout.room.read i),
    fun i hi => ?_, gw.gateway.args.canReturn.2⟩
  have h1 := StackWords.save_load g.c gw.gateway.layout.room i (Fgets.spills g.c) g.c.mem rfl hNzP
  have h2 : StackWords.readSaved i (Fgets.spills g.c) (memLoad g.c.mem (StackWords.slot g.c i) 64) =
      StackWords.readSaved i (Fgets.allSpills g.c) (memLoad g.c.mem (StackWords.slot g.c i) 64) := by
    have hiLt : i.val ≠ 10 := by omega
    have hNe : i ≠ (10 : Fgets.Slot) := fun he => hiLt (congrArg Fin.val he)
    simp [Fgets.allSpills, Fgets.spills, StackWords.readSaved, hNe]
  exact h1.trans h2

/-! ### 4. Bundled entry invariants (`GatewayRoot`) and `ReadBackOf` builder -/

/-- Persistent entry invariants fixed at `GatewayOf` and shared across every loop iteration. -/
structure GatewayRoot (l : Launch) (ds : List Decision) (t : Turn) (g : Gate) : Prop where
  gw : GatewayFacts l (atPrefix l ds) t g
  p0 : ChatPersistent l (atPrefix l ds) (Fgets.pushed g.c)
  inv0 : HeapInv (heapEnv l) (Fgets.pushed g.c) t.J
  sorted0 : t.visits = 0 ↔ memLoad (Fgets.pushed g.c) (mainBase (atPrefix l ds) + 384) 64 = 0

theorem GatewayRoot.ofGatewayOf {l ds t g p x} (h : GatewayOf l ds t g p x) :
    GatewayRoot l ds t g := by
  obtain ⟨gw, mark, run⟩ := h
  have hExt : Fgets.pushed g.c = x.machine.external := (running_relation mark.agrees run).store
  have hInv : HeapInv (heapEnv l) x.machine.external t.J := by
    have := mark.paid.selected.1.inv
    rwa [mark.machine] at this
  exact ⟨gw, hExt ▸ mark.persistent, hExt ▸ hInv, hExt ▸ mark.sorted⟩

theorem GatewayRoot.mark {l ds t g q y} (root : GatewayRoot l ds t g)
    (cur : Cursor l ds t.J t.visits q y)
    (per : ChatPersistent l (atPrefix l ds) y.machine.external)
    (fbk : FgetsBytesKept (atPrefix l ds) (g.c.rsp - 48) (Fgets.dest g.c) (Fgets.pushed g.c) y.machine.external)
    (hSp : y.machine.external.currentSpace? = (Fgets.pushed g.c).currentSpace?)
    (hFs : y.machine.external.fileSystem = (Fgets.pushed g.c).fileSystem) :
    Mark l ds t.J t.visits q y :=
  markAfterFgets root.gw root.p0 root.inv0 root.sorted0 cur per fbk hSp hFs

theorem GatewayRoot.df0 {l ds t g} (root : GatewayRoot l ds t g) :
    g.regs[22].get 1 = 0 := by
  rw [root.gw.flag]
  exact root.gw.origin.df

theorem GatewayRoot.readBackOf {l ds t g q y} (root : GatewayRoot l ds t g)
    {outF : CFG.Output Value KernelData Reg.count} {endPhase : ChatInputPhase}
    (cur : Cursor l ds t.J t.visits q y)
    (run : Running y l.tid (Guide.LineCall.result t.site outF.values y.machine.external mainCaller))
    (el : TimersExpired outF.store y.machine.external)
    (abi : g.c.Returns outF)
    (df : outF.values[22] = g.regs[22])
    (res : Guide.PipeReadResult l { l.initial with external := g.c.mem } { l.initial with external := outF.store }
      (Fgets.dest g.c) (word outF.values 0) (t.phase.remaining l) endPhase)
    (per : ChatPersistent l (atPrefix l ds) outF.store)
    (stdio : PipeStdioInv l (FileHeap.owns t.J) [] { l.initial with external := outF.store })
    (task : CallsTaskEntry outF.store l.tid)
    (sent : Prompt.Sentinel outF.store (Fgets.dest g.c))
    (fbk : FgetsBytesKept (atPrefix l ds) (g.c.rsp - 48) (Fgets.dest g.c) (Fgets.pushed g.c) outF.store)
    (hSp : outF.store.currentSpace? = (Fgets.pushed g.c).currentSpace?)
    (hFs : outF.store.fileSystem = (Fgets.pushed g.c).fileSystem)
    (hSpent : Loop.pipeSpent l outF.store = Loop.pipeSpent l (Fgets.pushed g.c)) :
    ReadBackOf l ds t g q y := by
  let o : CFG.Output Value KernelData Reg.count := { outF with store := y.machine.external }
  have hFbk' := timers_fgetsBytesKept el fbk
  have hSp' := (timers_space el).trans hSp
  have hFs' := (timers_fs el).trans hFs
  exact ⟨o, endPhase, root.gw, abi, df, timers_pipeReadResult el res, timers_sentinel el sent,
    hFbk', hSp', hFs', Loop.stdioAfterTimers stdio el, timers_taskEntry el task,
    (Guide.spentAfterTimers l el).trans hSpent,
    root.mark cur (per.afterTimers el) hFbk' hSp' hFs', run⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.FgetsLoop
