import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenCall
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenGuardSpan
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeaderRead
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableMalloc
import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerPublic

/-! B2: from `TablesBack` at block 2 (0x40421b) through blocks 2–6 (scores
store, `sorted = 0`, 32 vector byte-table copies, and `fopen` call), `fopen`
via `fileCallToCut` with `Fopen.timerSpec` / `Fopen.timerContract`, and block 7
(`test rax, rax; je`) to `HeaderEntry` at block 8 (0x40440b) on non-NULL or
`FailedOpenExitTail` at block 24 on NULL. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.Calls
open Build.BytePieces

set_option maxRecDepth 16000

/-- The FILE-domain and scoped stdio-interior interfaces the builder's `fopen` takes.
    `C` is the open-side closure (e.g. `fileClosure` paired with its certificate),
    and `budget` is the expiry-continuation reserve passed to `ScopedStdioInterior`. -/
structure OpenInterfaces (C : Musl.Stdio.Interior.Closure) (budget : Nat)
    (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop where
  fopenMem : "fopen" ∈ C.names.names
  stdio : Musl.Stdio.Interior.ScopedStdioInterior C (AllocatorReplies.PhysicalFacts l) False
    l entry H₀ .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) budget (tokFrameAt l)
  ready : OpenReady l entry H₀
  post : OpenPost l entry H₀
  failed : FailedOpenExitTail l entry H₀

/-- The public `fopen` timer contract, instantiated with the verified malloc
    implementation under `FileHeap.rule tid`. -/
theorem fopenTimerContract (tid : Tid) : SatisfiesCalls image "fopen" (Fopen.timerSpec tid) :=
  Fopen.timerContract (public_malloc_of_impl (Malloc.Public.malloc_satisfies (FileHeap.rule tid)))

/-- B2's launch-uniform cost parameterized by the failed-open diagnostic exit
    budget `failedBudget`. -/
noncomputable def openCostWith (l : Launch) (failedBudget budget : Nat) : Nat :=
  ((failedBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external) + budget) + 1 +
    callsBudget image "fopen" (Fopen.timerSpec l.tid) 0 + (69 + armedCount l.initial.external)

/-- B2's launch-uniform cost: blocks 2–6 (69 instructions), `fopen`, block 7
    (2 instructions), the failed-open diagnostic arm's tail reserve, and the scoped
    expiry-continuation reserve `budget`. -/
noncomputable def openCostTail (l : Launch) (budget : Nat) : Nat :=
  openCostWith l 165 budget

/-- B2's launch-uniform cost with the direct `tokFopenToCut` handoff, which
    covers the entire `fopen` call within `fopenBudget`. -/
noncomputable def openCostDirect (l : Launch) (failedBudget fopenBudget : Nat) : Nat :=
  ((failedBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external) +
    fopenBudget) + (69 + armedCount l.initial.external)

private noncomputable def failedOpenBytes :=
  chunkedRead Img.load1Section.bytes (failedOpenPc.toNat - 0x401000) 4

private theorem failedOpenInside : ∀ x ∈ codeRange failedOpenPc failedOpenBytes, x ∈ Img.code :=
  codeRange_sub_section (s := Img.load1Section) (.head _) (failedOpenPc.toNat - 0x401000) 4
    rfl (by decide +kernel) (by decide +kernel) rfl

/-- The failed-open diagnostic block (block 24) resumes from the physical state. -/
theorem failedOpenReentry {x : State Img.image} {tid u}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) (pc : x.machine.RIP = failedOpenPc) :
    Reentry x.machine := by
  obtain ⟨task, found, user⟩ := run.user
  obtain ⟨_, cpl, ready, _⟩ := (ag.tasks tid _ run.position).user found user
  obtain ⟨⟨sid, resident, all_⟩, processor, syscall⟩ := ag.machine ⟨tid, _, run.position⟩
  obtain ⟨t, found', space⟩ := all_ tid _ run.position
  cases Option.some.inj (found'.symm.trans found)
  have code := codeIn_of_space run.current found space resident
  have clear : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    apply Bool.eq_false_iff.mpr
    intro repeats
    apply (ready.rep repeats).not_of_codeIn code (ib := failedOpenBytes)
    · decide +kernel
    · rw [pc]; exact failedOpenInside
    · decide +kernel
    · decide +kernel
  refine ⟨cpl, ready.threadReady clear, processor, syscall, ?_⟩
  intro img linked task' cur
  have taskAt : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?, run.current, found]
  cases Option.some.inj (taskAt.symm.trans cur)
  rw [space]
  unfold CodeInSpace at resident ⊢
  rwa [linked]

private theorem liveB7 :
    ∀ i ∈ ([0, 4, 5, 22, 53] : List Nat), (i, i) ∈ entryMap (Fn.build_tokenizer.live 7) := by
  decide +kernel

private theorem liveB8 :
    ∀ i ∈ ([0, 4, 5, 22, 53] : List Nat), (i, i) ∈ entryMap (Fn.build_tokenizer.live 8) := by
  decide +kernel

private theorem liveB24 :
    ∀ i ∈ ([4, 5, 22, 53] : List Nat), (i, i) ∈ entryMap (Fn.build_tokenizer.live 24) := by
  decide +kernel

private theorem openBlockVal {label : Nat} {body} {y : State image} {tid v m}
    (active : AtThread tid y (Build.block label body v m entryStack)) (i : Nat) (hi : i < Reg.count)
    (live : (i, i) ∈ instrs.knows (Build.block label body v m entryStack)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = v[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i live).2.symm

/-- Pop `fopen`'s return frame to block 7 without requiring `FopenCaller`. -/
private theorem fopenPop {l : Launch} {dest stop ds entry I suffix} {a : Fopen.Context}
    (pc : a.caller.ret = 0x404402)
    (next : ∀ q i y (out : Fopen.Out) rs, I (q ++ [.run i]) y →
      Agrees instrs.lifting y → Running y l.tid (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack) →
      OnlyTask y.machine l.tid → (Fopen.timerSpec l.tid).post a out rs → NativeReplies l entry (ds ++ q) rs →
      let finish := (ds ++ q) ++ [.run i]
      (Ladder.trace P l.initial finish).ending = .exhausted → atPrefix l finish = y.machine → out.store = y.machine.external →
      IndexedToCut l dest stop finish y.machine suffix) :
    IndexedResume l instrs dest stop ds entry I (Fopen.timerSpec l.tid) a (Build.frames 7 0x404402 entryStack) suffix := by
  intro q z u out rs inv ex atZ agree run only ret post history
  have pop : Thread.ret image (Build.frames 7 0x404402 entryStack) out =
      .next (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack) := by
    unfold Build.frames
    rw [Thread.ret_call, post.1.1, pc, ite_eq_left (by decide), Thread.enter_of_func Build.lookup]; rfl
  refine ⟨_, pop, ?_⟩
  intro i y before go inv' ag' returned alone live atY store
  exact next q i y out rs inv' ag' returned alone post history live atY
    (store.trans (congrArg (fun s : KernelState => s.external) atY))

/-- Table ownership is preserved as the heap grows. -/
theorem TableOwnership.mono {H₀ J J' t} (h : TableOwnership H₀ J t)
    (sub : ∀ r ∈ J.allocs, r ∈ J'.allocs) : TableOwnership H₀ J' t :=
  ⟨h.vocab.imp_right fun ⟨m, f⟩ => ⟨sub _ m, f⟩,
   h.scores.imp_right fun ⟨m, f⟩ => ⟨sub _ m, f⟩, h.distinct⟩

/-- `AtScores` survives blocks 2–6 (`OpenArgs`), `fopen` (`Returns` + clear DF),
    and block 7 (`RegistersKeptBut [19]`). -/
private theorem atScoresAfterOpen {caller outer v w outVals w2 tp}
    (regs : Build.AtScores caller outer v tp) (args : OpenArgs v w)
    (retSp : Llama2c.word outVals 4 = Llama2c.word w 4 + 8)
    (cs : CalleeSavedKept w outVals) (df0 : outVals[22].get 1 = 0)
    (kept : RegistersKeptBut [19] outVals w2) :
    Build.AtScores caller outer w2 tp := by
  have kw (i : Nat) (hi : i < Reg.count) (h19 : i ≠ 19) :
      Llama2c.word w2 i hi = Llama2c.word outVals i hi :=
    congrArg (Value.get 64) (kept.get i hi (by simpa using h19))
  have aw (i : Nat) (hi : i < Reg.count) (ho : i ∉ ([4, 6, 7, 23] : List Nat)) :
      Llama2c.word w i hi = Llama2c.word v i hi :=
    congrArg (Value.get 64) (args.saved.get i hi ho)
  refine ⟨(kw 5 (by decide) (by decide)).trans (cs.2.1.trans ((aw 5 (by decide) (by decide)).trans regs.object)),
    (kw 3 (by decide) (by decide)).trans (cs.1.trans ((aw 3 (by decide) (by decide)).trans regs.path)),
    ?_,
    (kw 13 (by decide) (by decide)).trans (cs.2.2.2.1.trans ((aw 13 (by decide) (by decide)).trans regs.bytes)),
    (kw 15 (by decide) (by decide)).trans (cs.2.2.2.2.2.1.trans ((aw 15 (by decide) (by decide)).trans regs.count)),
    (kw 53 (by decide) (by decide)).trans ((congrArg Prod.fst cs.2.2.2.2.2.2).trans
      ((aw 53 (by decide) (by decide)).trans regs.fs)),
    (congrArg (Value.get 1) (kept.get 22 (by decide) (by decide))).trans df0⟩
  rw [kw 4 (by decide) (by decide), retSp, args.stack]
  change Llama2c.word v 4 - 8 + 8 = _
  rw [regs.stack]; bv_omega

private theorem rangeDisjFromField {m : KernelData} {S : BitVec 64} {v : Regs}
    (w : Window m (S + 8 + 968) 32712 56)
    (v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72) (v5 : Llama2c.word v 5 = S + 8 + 368)
    {off len : Nat} (fit : off + len ≤ 544)
    {x : Range} (hx : x ∈ openRanges v)
    (apartObj : ∀ o n, o + n ≤ 544 → x = (Llama2c.word v 5 + BitVec.ofNat 64 o, n) →
      off + len ≤ o ∨ o + n ≤ off) :
    Apart m (Llama2c.word v 5 + BitVec.ofNat 64 off) len x.1 x.2 := by
  have low := w.low
  have high := w.high
  have objEq : Llama2c.word v 5 = (S + 8 + 968) - BitVec.ofNat 64 600 := by rw [v5]; bv_omega
  have slotEq : Build.slot v = (S + 8 + 968) - BitVec.ofNat 64 1056 := by
    change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega
  have atOff (o : Nat) (ho : o ≤ 600) :
      (Llama2c.word v 5 + BitVec.ofNat 64 o).toNat = (S + 8 + 968).toNat - 600 + o := by
    have eq : (600 - o) + o = 600 := by omega
    have val := congrArg (BitVec.ofNat 64) eq
    rw [BitVec.ofNat_add] at val
    have addr : Llama2c.word v 5 + BitVec.ofNat 64 o = (S + 8 + 968) - BitVec.ofNat 64 (600 - o) := by
      rw [objEq]; bv_omega
    rw [addr, w.at_ (k := 600 - o) (by omega)]; omega
  have aNat := atOff off (by omega)
  rcases Build.mainOpenRanges hx with ⟨o, n, ofit, rfl⟩ | rfl
  · have oNat := atOff o (by omega)
    have disj := apartObj o n ofit rfl
    exact w.injective.apart (by rw [aNat]; omega) (by dsimp only; rw [oNat]; omega)
      (by unfold NumDisjoint; dsimp only; rw [aNat, oNat]; omega)
  · have sNat := w.at_ (k := 1056) (by decide)
    rw [←slotEq] at sNat
    exact w.injective.apart (by rw [aNat]; omega) (by dsimp only; rw [sNat]; omega)
      (by unfold NumDisjoint; dsimp only; rw [aNat, sNat]; omega)

private theorem openRangesGe8 {v : Regs} {x : Range} (hx : x ∈ openRanges v) :
    (∃ o n, o + n ≤ 544 ∧ 8 ≤ o ∧ x = (Llama2c.word v 5 + BitVec.ofNat 64 o, n)) ∨ x = (Build.slot v, 8) := by
  let p := Llama2c.word v 5
  have copies (i n : Nat) (bound : i + n ≤ 32) {y : Range} (h : y ∈ ranges p i n) :
      ∃ o m, o + m ≤ 544 ∧ 32 ≤ o ∧ y = (p + BitVec.ofNat 64 o, m) := by
    induction n generalizing i with
    | zero => contradiction
    | succ n ih =>
      rcases List.mem_cons.mp h with rfl | more
      · exact ⟨32 + 16 * i, 16, by omega, by omega, rfl⟩
      · exact ih (i + 1) (by omega) more
  change x ∈ initialRanges p ++ ranges p 5 7 ++ ranges p 12 7 ++ ranges p 19 7 ++ ranges p 26 6 ++ [(Build.slot v, 8)] at hx
  simp only [initialRanges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((((a | b) | d) | e) | f) | last
  · rcases a with (rfl | rfl | rfl | rfl) | more
    · exact .inl ⟨8, 8, by decide, by decide, rfl⟩
    · exact .inl ⟨32, 16, by decide, by decide, rfl⟩
    · exact .inl ⟨16, 8, by decide, by decide, rfl⟩
    · exact .inl ⟨48, 16, by decide, by decide, rfl⟩
    · obtain ⟨o, m, h1, h2, h3⟩ := copies 2 3 (by decide) more
      exact .inl ⟨o, m, h1, by omega, h3⟩
  · obtain ⟨o, m, h1, h2, h3⟩ := copies 5 7 (by decide) b; exact .inl ⟨o, m, h1, by omega, h3⟩
  · obtain ⟨o, m, h1, h2, h3⟩ := copies 12 7 (by decide) d; exact .inl ⟨o, m, h1, by omega, h3⟩
  · obtain ⟨o, m, h1, h2, h3⟩ := copies 19 7 (by decide) e; exact .inl ⟨o, m, h1, by omega, h3⟩
  · obtain ⟨o, m, h1, h2, h3⟩ := copies 26 6 (by decide) f; exact .inl ⟨o, m, h1, by omega, h3⟩
  · exact .inr last

private theorem openRangesOff24 {v : Regs} {x : Range} (hx : x ∈ openRanges v) :
    (∃ o n, o + n ≤ 544 ∧ (o + n ≤ 24 ∨ 28 ≤ o) ∧ x = (Llama2c.word v 5 + BitVec.ofNat 64 o, n)) ∨
      x = (Build.slot v, 8) := by
  let p := Llama2c.word v 5
  have copies (i n : Nat) (bound : i + n ≤ 32) {y : Range} (h : y ∈ ranges p i n) :
      ∃ o m, o + m ≤ 544 ∧ (o + m ≤ 24 ∨ 28 ≤ o) ∧ y = (p + BitVec.ofNat 64 o, m) := by
    induction n generalizing i with
    | zero => contradiction
    | succ n ih =>
      rcases List.mem_cons.mp h with rfl | more
      · exact ⟨32 + 16 * i, 16, by omega, .inr (by omega), rfl⟩
      · exact ih (i + 1) (by omega) more
  change x ∈ initialRanges p ++ ranges p 5 7 ++ ranges p 12 7 ++ ranges p 19 7 ++ ranges p 26 6 ++ [(Build.slot v, 8)] at hx
  simp only [initialRanges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((((a | b) | d) | e) | f) | last
  · rcases a with (rfl | rfl | rfl | rfl) | more
    · exact .inl ⟨8, 8, by decide, .inl (by decide), rfl⟩
    · exact .inl ⟨32, 16, by decide, .inr (by decide), rfl⟩
    · exact .inl ⟨16, 8, by decide, .inl (by decide), rfl⟩
    · exact .inl ⟨48, 16, by decide, .inr (by decide), rfl⟩
    · exact .inl (copies 2 3 (by decide) more)
  · exact .inl (copies 5 7 (by decide) b)
  · exact .inl (copies 12 7 (by decide) d)
  · exact .inl (copies 19 7 (by decide) e)
  · exact .inl (copies 26 6 (by decide) f)
  · exact .inr last

/-- All five tokenizer-object facts hold on `openedMem v k` right before `fopen`. -/
private theorem openedObjectFacts {l entry H₀ start J x tables v k}
    (h : TablesBack l entry H₀ start J x tables)
    (regs : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078)
    (v0 : Llama2c.word v 0 = tables.scores)
    (v4 : Llama2c.word v 4 = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 72)
    (v5 : Llama2c.word v 5 = reg (atPrefix l entry) .rsp + 8 + 368)
    (times : TimersExpired x.machine.external k)
    (room : Room k (Llama2c.word v 5)) (ro : RodataAtLaunch k) :
    let p := reg (atPrefix l entry) .rsp + 8 + 368
    memLoad (openedMem v k) p 64 = tables.vocab ∧
    memLoad (openedMem v k) (p + 8) 64 = tables.scores ∧
    memLoad (openedMem v k) (p + 16) 64 = 0 ∧
    memLoad (openedMem v k) (p + 24) 32 = 32000 ∧
    ∀ u : UInt8, let q := p + BitVec.ofNat 64 (2 * u.toNat) + 32
      memLoad (openedMem v k) q 8 = u.toBitVec ∧ memLoad (openedMem v k) (q + 1) 8 = 0 := by
  let S := reg (atPrefix l entry) .rsp
  let p := S + 8 + 368
  have moved := (h.frame.timers h.physical.safe times).1
  have wK := moved.heap.window
  have low : 32712 ≤ (S + 8 + 968).toNat := wK.low
  have high : (S + 8 + 968).toNat + 56 ≤ Memory.userLimit := wK.high
  have objEq : p = (S + 8 + 968) - BitVec.ofNat 64 600 := by dsimp [p]; bv_omega
  have slotEq : Build.slot v = (S + 8 + 968) - BitVec.ofNat 64 1056 := by
    change Llama2c.word v 4 - 8 = _; dsimp [S]; rw [v4]; bv_omega
  have atOff (o : Nat) (ho : o ≤ 600) :
      (p + BitVec.ofNat 64 o).toNat = (S + 8 + 968).toNat - 600 + o := by
    have eq : (600 - o) + o = 600 := by omega
    have val := congrArg (BitVec.ofNat 64) eq
    rw [BitVec.ofNat_add] at val
    have addr : p + BitVec.ofNat 64 o = (S + 8 + 968) - BitVec.ofNat 64 (600 - o) := by
      rw [objEq]; bv_omega
    have atK : ((S + 8 + 968) - BitVec.ofNat 64 (600 - o)).toNat = (S + 8 + 968).toNat - (600 - o) :=
      wK.at_ (k := 600 - o) (by omega)
    rw [addr, atK]; omega
  have atSlot : (Build.slot v).toNat = (S + 8 + 968).toNat - 1056 := by
    rw [slotEq]
    exact wK.at_ (k := 1056) (by decide)
  have apartRange (off len : Nat) (fit : off + len ≤ 544) {q : Range}
      (hq : (∃ o n, o + n ≤ 544 ∧ (off + len ≤ o ∨ o + n ≤ off) ∧ q = (p + BitVec.ofNat 64 o, n)) ∨
        q = (Build.slot v, 8)) :
      Apart k (p + BitVec.ofNat 64 off) len q.1 q.2 := by
    have aNat := atOff off (by omega)
    rcases hq with ⟨o, n, ofit, disj, rfl⟩ | rfl
    · have oNat := atOff o (by omega)
      exact wK.injective.apart (by rw [aNat]; omega) (by dsimp only; rw [oNat]; omega)
        (by unfold NumDisjoint; dsimp only; rw [aNat, oNat]; omega)
    · exact wK.injective.apart (by rw [aNat]; omega) (by dsimp only; rw [atSlot]; omega)
        (by unfold NumDisjoint; dsimp only; rw [aNat, atSlot]; omega)
  have copiesInfo (i n : Nat) (bound : i + n ≤ 32) {y : Range} (hy : y ∈ ranges p i n) :
      ∃ o m, o + m ≤ 544 ∧ 32 ≤ o ∧ y = (p + BitVec.ofNat 64 o, m) := by
    induction n generalizing i with
    | zero => contradiction
    | succ n ih =>
      rcases List.mem_cons.mp hy with rfl | more
      · exact ⟨32 + 16 * i, 16, by omega, by omega, rfl⟩
      · exact ih (i + 1) (by omega) more
  have hVocab : memLoad (openedMem v k) p 64 = tables.vocab := by
    have p0 : p = p + BitVec.ofNat 64 0 := by bv_omega
    rw [p0]
    have load := (openFrame v k).load (a := p + BitVec.ofNat 64 0) (n := 64)
      (by rw [atOff 0 (by decide)]; omega) (fun r hr => by
        rcases openRangesGe8 hr with ⟨o, n, h1, h2, rfl⟩ | rfl
        · rw [v5]; exact apartRange 0 8 (by decide) (.inl ⟨o, n, h1, .inl (by omega), rfl⟩)
        · exact apartRange 0 8 (by decide) (.inr rfl))
    rw [load, ←p0, loadTimers times]
    dsimp only [p, S]
    rw [←h.frame.rbp]
    exact h.vocab
  have hCount : memLoad (openedMem v k) (p + 24) 32 = 32000 := by
    have load := (openFrame v k).load (a := p + BitVec.ofNat 64 24) (n := 32)
      (by rw [atOff 24 (by decide)]; omega) (fun r hr => by
        rcases openRangesOff24 hr with ⟨o, n, h1, h2, rfl⟩ | rfl
        · rw [v5]; exact apartRange 24 4 (by decide) (.inl ⟨o, n, h1, by omega, rfl⟩)
        · exact apartRange 24 4 (by decide) (.inr rfl))
    change memLoad (openedMem v k) (p + BitVec.ofNat 64 24) 32 = 32000
    rw [load, loadTimers times]
    dsimp only [p, S]
    change memLoad x.machine.external (reg (atPrefix l entry) .rsp + 8 + 368 + 24) 32 = 32000
    rw [←h.frame.rbp]
    exact h.count
  -- Intermediate stores after `a := memStore k (p+8) (word v 0)` and `c := memStore b (p+16) 0`
  let a := memStore k (p + 8) (Llama2c.word v 0)
  let b := memStore a (dest p 0) (memLoad k (rom 0) 128)
  let c := memStore b (p + 16) (0 : BitVec 64)
  let d := memStore c (dest p 1) (memLoad b (rom 1) 128)
  have frAfterC : KeptBytes c (openedMem v k)
      ((dest p 1, 16) :: ranges p 2 3 ++ ranges p 5 7 ++ ranges p 12 7 ++ ranges p 19 7 ++ ranges p 26 6 ++ [(Build.slot v, 8)]) := by
    have eqInit : initial v k = copy p 2 3 d := by unfold initial; rw [v5]
    have eqOpen : openedMem v k =
        Build.pushed v (copy p 26 6 (copy p 19 7 (copy p 12 7 (copy p 5 7 (copy p 2 3 d))))) 0x404402 := by
      unfold openedMem; rw [eqInit, v5]
    rw [eqOpen]
    have step1 := KeptBytes.store c (dest p 1) (memLoad b (rom 1) 128)
    have step2 := ((((step1.trans (copyFrame p 2 3 d)).trans (copyFrame p 5 7 _)).trans
      (copyFrame p 12 7 _)).trans (copyFrame p 19 7 _)).trans (copyFrame p 26 6 _)
    exact step2.trans (KeptBytes.store _ (Build.slot v) (0x404402 : BitVec 64))
  have frAfterA : KeptBytes a (openedMem v k)
      ([(dest p 0, 16), (p + 16, 8)] ++
        ((dest p 1, 16) :: ranges p 2 3 ++ ranges p 5 7 ++ ranges p 12 7 ++ ranges p 19 7 ++ ranges p 26 6 ++ [(Build.slot v, 8)])) := by
    exact ((KeptBytes.store a (dest p 0) (memLoad k (rom 0) 128)).trans
      (KeptBytes.store b (p + 16) (0 : BitVec 64))).trans frAfterC
  have spA : Memory.space a = Memory.space k := space_memStore ..
  have spC : Memory.space c = Memory.space k := by
    change Memory.space (memStore (memStore (memStore k _ _) _ _) _ _) = _
    rw [space_memStore, space_memStore, space_memStore]
  have tailGe32 {r : Range}
      (hr : r ∈ ((dest p 1, 16) :: ranges p 2 3 ++ ranges p 5 7 ++ ranges p 12 7 ++ ranges p 19 7 ++ ranges p 26 6 ++ [(Build.slot v, 8)])) :
      (∃ o m, o + m ≤ 544 ∧ 32 ≤ o ∧ r = (p + BitVec.ofNat 64 o, m)) ∨ r = (Build.slot v, 8) := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (((((rfl | h2) | h5) | h12) | h19) | h26) | rfl
    · exact .inl ⟨48, 16, by decide, by decide, rfl⟩
    · exact .inl (copiesInfo 2 3 (by decide) h2)
    · exact .inl (copiesInfo 5 7 (by decide) h5)
    · exact .inl (copiesInfo 12 7 (by decide) h12)
    · exact .inl (copiesInfo 19 7 (by decide) h19)
    · exact .inl (copiesInfo 26 6 (by decide) h26)
    · exact .inr rfl
  have hScores : memLoad (openedMem v k) (p + 8) 64 = tables.scores := by
    have load := frAfterA.load (a := p + BitVec.ofNat 64 8) (n := 64)
      (by rw [atOff 8 (by decide)]; omega) (fun r hr => by
        apply Apart.of_space' spA
        rcases List.mem_append.mp hr with front | tail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at front
          rcases front with rfl | rfl
          · exact apartRange 8 8 (by decide) (.inl ⟨32, 16, by decide, .inl (by decide), rfl⟩)
          · exact apartRange 8 8 (by decide) (.inl ⟨16, 8, by decide, .inl (by decide), rfl⟩)
        · rcases tailGe32 tail with ⟨o, m, h1, h2, rfl⟩ | rfl
          · exact apartRange 8 8 (by decide) (.inl ⟨o, m, h1, .inl (by omega), rfl⟩)
          · exact apartRange 8 8 (by decide) (.inr rfl))
    erw [load]
    have wr : Writable Img.code k (p + 8) 8 := by dsimp only [p, S]; rw [←v5]; exact room.scores
    exact (memLoad_memStore_kernel Img.code k (p + 8) (by decide) (by decide) (Llama2c.word v 0) wr).trans v0
  have hSorted : memLoad (openedMem v k) (p + 16) 64 = 0 := by
    have load := frAfterC.load (a := p + BitVec.ofNat 64 16) (n := 64)
      (by rw [atOff 16 (by decide)]; omega) (fun r hr => by
        apply Apart.of_space' spC
        rcases tailGe32 hr with ⟨o, m, h1, h2, rfl⟩ | rfl
        · exact apartRange 16 8 (by decide) (.inl ⟨o, m, h1, .inl (by omega), rfl⟩)
        · exact apartRange 16 8 (by decide) (.inr rfl))
    erw [load]
    have wr : Writable Img.code b (p + 16) 8 := by
      have wrK : Writable Img.code k (p + 16) 8 := by dsimp only [p, S]; rw [←v5]; exact room.sorted
      exact ((KeptBytes.store k (p + 8) (Llama2c.word v 0)).trans
        (KeptBytes.store a (dest p 0) (memLoad k (rom 0) 128))).writable wrK
    exact memLoad_memStore_kernel Img.code b (p + 16) (by decide) (by decide) (0 : BitVec 64) wr
  have hBytes : ∀ u : UInt8, let q := p + BitVec.ofNat 64 (2 * u.toNat) + 32
      memLoad (openedMem v k) q 8 = u.toBitVec ∧ memLoad (openedMem v k) (q + 1) 8 = 0 := by
    have area := Build.mainByteLayout (mainCaller_rsp (atPrefix l entry) ▸ moved.layout)
      (mainCaller_rsp (atPrefix l entry) ▸ moved.heap) regs (by decide)
    have pref := openedPrefix v k area (sources ro)
    intro u
    simpa only [v5] using pref.byte u
  exact ⟨hVocab, hScores, hSorted, hCount, hBytes⟩

/-- The full 544-byte tokenizer object lies inside the caller-frame window
    retained across `fopen`. -/
theorem objectKeepOpen (l : Launch) (entry : List Decision) :
    ∀ r ∈ [(reg (atPrefix l entry) .rsp + 8 + 368, 544)],
      Llama2c.Calls.InWindow (reg (atPrefix l entry) .rsp + 8 + 968) 1048 56 r := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨600, by decide, by change 544 ≤ 600 + 56; decide, by bv_omega⟩

set_option maxHeartbeats 2000000 in
/-- **After `fopen`'s RET (generalized over the null-return payload and failed-open
    diagnostic budget).** -/
theorem openAfterFopenGuard {l entry H₀ start J x tables b v p k w} {y y1 : State image} {a : Fopen.Context}
    {p' i out rs}
    {NullPost : HeapState → Prop} {failedBudget : Nat}
    (onNull : ∀ {dsZ J'} {z : State image} {w2},
      TokFrame l entry H₀ dsZ J' z.machine 72 → HeapAt l dsZ J' →
      AllocatorReplies.PhysicalFacts l z.machine →
      NullPost J' →
      Llama2c.word w2 3 = reg (atPrefix l entry) .rsi →
      TimersExpired out.store z.machine.external →
      (Ladder.trace P l.initial dsZ).ending = .exhausted → atPrefix l dsZ = z.machine →
      Agrees instrs.lifting z →
      Running z l.tid (Build.block 24 Fn.build_tokenizer.b24 w2 z.machine.external entryStack) →
      OnlyTask z.machine l.tid →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) dsZ z.machine
        (failedBudget + armedCount z.machine.external))
    (cut : CutState l .tokenizer entry H₀)
    (h : TablesBack l entry H₀ start J x tables)
    (run₀ : Running x l.tid (openThread v x.machine.external))
    (regs : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078)
    (room : Room k (Llama2c.word v 5))
    (times : TimersExpired x.machine.external k) (args : OpenArgs v w)
    (facts : OpenEntryFacts l entry H₀ (start ++ p) J y v w k tables)
    (aCall : a.caller = ⟨w, y.machine.external⟩)
    (phys1 : AllocatorReplies.PhysicalFacts l y1.machine) (kernel1 : KernelFacts l y1.machine)
    (walk1 : CallLegs.WalkReceipts l ((start ++ p) ++ (p' ++ [.run i])) (start ++ p) ((start ++ p) ++ (p' ++ [.run i])))
    (ag1 : Agrees instrs.lifting y1)
    (run1 : Running y1 l.tid (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack))
    (only1 : OnlyTask y1.machine l.tid)
    (ex1 : (Ladder.trace P l.initial (((start ++ p) ++ p') ++ [.run i])).ending = .exhausted)
    (at1 : atPrefix l (((start ++ p) ++ p') ++ [.run i]) = y1.machine)
    (store1 : out.store = y1.machine.external)
    (postC : (Fopen.timerSpec l.tid).post a out rs)
    (postResult :
      ∃ J', HeapAt l (((start ++ p) ++ p') ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
        BytesKept y.machine.external out.store [(reg (atPrefix l entry) .rsp + 8 + 368, 544)] ∧
        (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
        (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
          ProvableZdr.Llama2c.Main.Cleanup.transformerField (atPrefix l entry).external
            (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
        J'.ctx.initDone ≠ 0 ∧
        (Llama2c.word out.values 0 ≠ 0 →
          FrontAccount l J' 3 ∧ FrontBound l (((start ++ p) ++ p') ++ [.run i]) 3 ∧
          FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
        (Llama2c.word out.values 0 = 0 → NullPost J'))
    (next : ∀ {ds' J' x'}, HeaderEntry l entry H₀ ds' J' x' tables (Llama2c.word out.values 0) →
      (∀ r ∈ J.allocs, r ∈ J'.allocs) →
      TimersExpired out.store x'.machine.external →
      (savedControls (argsOf (Machine.ThreadContext.capture x'.machine))).2 =
        (savedControls (argsOf (Machine.ThreadContext.capture x.machine))).2 →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) (((start ++ p) ++ p') ++ [.run i]) y1.machine
      ((b + (failedBudget + armedCount l.initial.external)) + (2 + armedCount l.initial.external)) := by
  let S := reg (atPrefix l entry) .rsp
  have act0 : AtThread l.tid x (openThread v x.machine.external) := ⟨h.agrees, run₀⟩
  have v0 : Llama2c.word v 0 = tables.scores :=
    ((argsOf_get64 _ 0 (by decide)).symm.trans (congrArg (Value.get 64) (openVal act0 0 (by decide) (by decide)))).symm.trans
      h.scores
  have v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72 :=
    ((argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (openVal act0 4 (by decide) (by decide)))).symm.trans
      h.frame.rsp
  have v5 : Llama2c.word v 5 = S + 8 + 368 :=
    ((argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (openVal act0 5 (by decide) (by decide)))).symm.trans
      h.frame.rbp
  have v53 : Llama2c.word v 53 = 0x418078 :=
    (congrArg (Value.get 64) (openVal act0 53 (by decide) (by decide))).symm.trans h.frame.fs
  obtain ⟨J', heap1, mem1, keptObj, subAllocs, fresh1, init1, nonnullPost, nullPost⟩ := postResult
  obtain ⟨ret, df0, _⟩ := postC
  rw [aCall] at ret
  obtain ⟨_, retSp, cs⟩ := ret
  have act1 : AtThread l.tid y1 (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack) := ⟨ag1, run1⟩
  have r1 (j : Nat) (hj : j < Reg.count) (m : j ∈ ([0, 4, 5, 22, 53] : List Nat)) :
      (argsOf (Machine.ThreadContext.capture y1.machine))[j] = out.values[j] :=
    openBlockVal act1 j hj (liveB7 j m)
  have rsp1 : reg y1.machine .rsp = S - BitVec.ofNat 64 72 := by
    have e := (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (r1 4 (by decide) (by decide)))
    change _ = Llama2c.word out.values 4 at e
    refine e.trans ?_
    rw [retSp]; change Llama2c.word w 4 + 8 = _
    rw [args.stack]; change Llama2c.word v 4 - 8 + 8 = _; rw [v4]; bv_omega
  have rbp1 : reg y1.machine .rbp = S + 8 + 368 := by
    have e := (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (r1 5 (by decide) (by decide)))
    change _ = Llama2c.word out.values 5 at e
    refine e.trans ?_
    rw [cs.2.1]
    exact (congrArg (Value.get 64) (args.saved.get 5 (by decide) (by decide))).trans v5
  have fs1 : Llama2c.word (argsOf (Machine.ThreadContext.capture y1.machine)) 53 = 0x418078 := by
    change Value.get 64 _ = _
    rw [r1 53 (by decide) (by decide)]
    have c1 := congrArg Prod.fst cs.2.2.2.2.2.2
    simp only [savedControls] at c1
    exact c1.trans ((congrArg (Value.get 64) (args.saved.get 53 (by decide) (by decide))).trans v53)
  have df1 : (argsOf (Machine.ThreadContext.capture y1.machine))[22].get 1 = 0 := by
    rw [r1 22 (by decide) (by decide)]; exact df0
  have pc1 : Thread.pc image (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack) = some 0x404402 := by
    rw [builderPc rfl, show (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack).label = 7 from rfl,
      show (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack).index = 0 from rfl]
    decide +kernel
  have re1 := FrontPC.reentry .fopenBack ag1 run1 (ripOfPc ag1 run1 pc1)
  have pre : (start ++ p) ++ (p' ++ [.run i]) = ((start ++ p) ++ p') ++ [.run i] := by simp only [List.append_assoc]
  have mem1' : TokMem l entry J' y1.machine.external := store1 ▸ mem1
  have frame1 : TokFrame l entry H₀ (((start ++ p) ++ p') ++ [.run i]) J' y1.machine := by
    rw [←pre]
    exact ⟨rsp1, rbp1, fun save m => mem1'.saved save m y1.machine rfl, mem1'.ret y1.machine rfl,
      fs1, df1, mem1'.heap, facts.frame.layout, mem1'.kept, mem1'.built, fresh1,
      facts.frame.row.trans walk1.prefix,
      .append (facts.frame.walk.extendFinish walk1.prefix) walk1,
      kernel1, re1, mem1'.shutdown, mem1'.tid, fun z => absurd z init1, mem1'.beforeChat⟩
  have src1 : GuardSource l y1 := ⟨kernel1, phys1⟩
  have run1' : Running y1 l.tid (openGuardThread out.values y1.machine.external) := by
    rw [←store1]; exact run1
  have objY := openedObjectFacts h regs v0 v4 v5 times room facts.files.streams.rodata
  have walked := openGuardWalk (entry := entry) src1 ex1 at1 ag1 run1' only1
    (b := b + (failedBudget + armedCount l.initial.external))
    (fun {now z th} gpos ag2 run2 only2 pc2 => by
      obtain ⟨q, k2, w2, rfl, outside2, state2, times2, kept2, storeZ, rfl, active2, onlyZ⟩ :=
        gpos.atTarget src1 run2 pc2
      obtain ⟨frameG, _⟩ := frame1.timers phys1.safe times2
      have physZ := physicalSameStore (PhysicalFacts.timers phys1 times2) (s' := z.machine) storeZ
      have keptR (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat))
          (zv : (argsOf (Machine.ThreadContext.capture z.machine))[j] = w2[j]) :
          (argsOf (Machine.ThreadContext.capture z.machine))[j] =
            (argsOf (Machine.ThreadContext.capture y1.machine))[j] := by
        rw [zv, kept2.get j hj (by intro h19; simp at m h19; omega), r1 j hj (by simp at m ⊢; omega)]
      have closedR := frame1.outside cut.closed
      have gapZ := OrdinaryTravel.noReturn outside2.noEntry closedR.noCrossing
      have assemble (zv : ∀ j (hj : j < Reg.count), j ∈ ([4, 5, 22, 53] : List Nat) →
          (argsOf (Machine.ThreadContext.capture z.machine))[j] = w2[j]) (reZ : Reentry z.machine) :
          TokFrame l entry H₀ ((((start ++ p) ++ p') ++ [.run i]) ++ q) J' z.machine ∧
            HeapAt l ((((start ++ p) ++ p') ++ [.run i]) ++ q) J' := by
        have k4 := keptR 4 (by decide) (by decide) (zv 4 (by decide) (by decide))
        have k5 := keptR 5 (by decide) (by decide) (zv 5 (by decide) (by decide))
        have k22 := keptR 22 (by decide) (by decide) (zv 22 (by decide) (by decide))
        have k53 := keptR 53 (by decide) (by decide) (zv 53 (by decide) (by decide))
        have frameZ := (frameG.reframe (s' := z.machine) storeZ
          ((argsOf_get64 _ 4 (by decide)).symm.trans ((congrArg (Value.get 64) k4).trans (argsOf_get64 _ 4 (by decide))))
          ((argsOf_get64 _ 5 (by decide)).symm.trans ((congrArg (Value.get 64) k5).trans (argsOf_get64 _ 5 (by decide))))
          (congrArg (Value.get 64) k53) (congrArg (Value.get 1) k22) reZ).travel (outsideGap outside2)
        exact ⟨frameZ, heapOnMain heap1 gapZ (by rw [state2]; exact frameZ.heap.inv)⟩
      by_cases nz : Llama2c.word out.values 0 ≠ 0
      · have thread : openGuardNextThread out.values w2 k2 = Build.block 8 Fn.build_tokenizer.b8 w2 k2 entryStack := by
          unfold openGuardNextThread; exact ite_eq_left nz
        rw [thread] at active2
        have zv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([0, 4, 5, 22, 53] : List Nat)) :=
          openBlockVal active2 j hj (liveB8 j m)
        have pc8 : Thread.pc image (Build.block 8 Fn.build_tokenizer.b8 w2 k2 entryStack) = some 0x40440b := by
          rw [builderPc rfl, show (Build.block 8 Fn.build_tokenizer.b8 w2 k2 entryStack).label = 8 from rfl,
            show (Build.block 8 Fn.build_tokenizer.b8 w2 k2 entryStack).index = 0 from rfl]
          decide +kernel
        have reZ := FrontPC.reentry .headerEntry ag2 active2.running (ripOfPc ag2 active2.running pc8)
        obtain ⟨frameZ, heapZ⟩ := assemble (fun j hj m => zv j hj (by simp at m ⊢; omega)) reZ
        obtain ⟨acct3, census1, file1⟩ := nonnullPost nz
        have censusZ : FrontBound l ((((start ++ p) ++ p') ++ [.run i]) ++ q) 3 :=
          Llama2c.MapWeights.PageAllowance.travel census1 gapZ
        have fileZ : FileStateAt l J' z.machine (Llama2c.word out.values 0) 0 :=
          (file1.timers (store1 ▸ times2)).reframe (s' := z.machine) storeZ
        have fpZ : reg z.machine .rax = Llama2c.word out.values 0 := by
          have e := (argsOf_get64 _ 0 (by decide)).symm.trans (congrArg (Value.get 64) (zv 0 (by decide) (by decide)))
          exact e.trans (congrArg (Value.get 64) (kept2.get 0 (by decide) (by decide)))
        have scoresZ : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) w2 0x418078 :=
          atScoresAfterOpen regs args retSp cs df0 kept2
        have readZ : Readable z.machine.external (reg z.machine .rbp) 544 := by
          rw [frameZ.rbp, show S + 8 + 368 = (S + 8 + 968) - BitVec.ofNat 64 600 by bv_omega]
          exact frameZ.heap.window.readAt (by decide) (by decide)
        have objKept (off bits : Nat) (fit : off + bits / 8 ≤ 544) :
            memLoad z.machine.external (S + 8 + 368 + BitVec.ofNat 64 off) bits =
              memLoad (openedMem v k) (S + 8 + 368 + BitVec.ofNat 64 off) bits := by
          rw [storeZ, loadTimers times2, ←store1]
          have kmem := Musl.Stdio.FileHeap.fieldKept (p := S + 8 + 368) (n := 544) (off := off) (bits := bits)
            keptObj List.mem_cons_self fit
          simpa only [Musl.Stdio.field, facts.store] using kmem
        have vocabZ : memLoad z.machine.external (reg z.machine .rbp) 64 = tables.vocab := by
          rw [frameZ.rbp]
          have := objKept 0 64 (by decide)
          simpa using this.trans (by simpa using objY.1)
        have scoresMemZ : memLoad z.machine.external (reg z.machine .rbp + 8) 64 = tables.scores := by
          rw [frameZ.rbp]; exact (objKept 8 64 (by decide)).trans objY.2.1
        have sortedZ : memLoad z.machine.external (reg z.machine .rbp + 16) 64 = 0 := by
          rw [frameZ.rbp]; exact (objKept 16 64 (by decide)).trans objY.2.2.1
        have countZ : memLoad z.machine.external (reg z.machine .rbp + 24) 32 = 32000 := by
          rw [frameZ.rbp]; exact (objKept 24 32 (by decide)).trans objY.2.2.2.1
        have bytesZ : ∀ u : UInt8, let q' := reg z.machine .rbp + BitVec.ofNat 64 (2 * u.toNat) + 32
            memLoad z.machine.external q' 8 = u.toBitVec ∧ memLoad z.machine.external (q' + 1) 8 = 0 := by
          intro u
          have hu := u.toNat_lt
          have a0 : S + 8 + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32 =
              S + 8 + 368 + BitVec.ofNat 64 (32 + 2 * u.toNat) := by
            rw [BitVec.ofNat_add]; bv_omega
          have a1 : S + 8 + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32 + 1 =
              S + 8 + 368 + BitVec.ofNat 64 (32 + 2 * u.toNat + 1) := by
            rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
          obtain ⟨b0, b1⟩ := objY.2.2.2.2 u
          change memLoad z.machine.external (reg z.machine .rbp + BitVec.ofNat 64 (2 * u.toNat) + 32) 8 = u.toBitVec ∧
            memLoad z.machine.external (reg z.machine .rbp + BitVec.ofNat 64 (2 * u.toNat) + 32 + 1) 8 = 0
          dsimp only [S] at a0 a1
          rw [frameZ.rbp, a1, a0]
          rw [a0] at b0; rw [a1] at b1
          exact ⟨(objKept (32 + 2 * u.toNat) 8 (by change _ ≤ 544; omega)).trans b0,
                 (objKept (32 + 2 * u.toNat + 1) 8 (by change _ ≤ 544; omega)).trans b1⟩
        have hdr : HeaderEntry l entry H₀ ((((start ++ p) ++ p') ++ [.run i]) ++ q) J' z tables (Llama2c.word out.values 0) :=
          ⟨⟨outside2.exhausted, state2, ag2, onlyZ, physZ, heapZ, frameZ, acct3, censusZ⟩,
           ⟨w2, by rw [storeZ]; exact active2.running, scoresZ⟩,
           h.ownership.mono subAllocs, fileZ, nz, fpZ, readZ, vocabZ, scoresMemZ, sortedZ, countZ, bytesZ⟩
        have mx : (savedControls (argsOf (Machine.ThreadContext.capture z.machine))).2 =
            (savedControls (argsOf (Machine.ThreadContext.capture x.machine))).2 := by
          have begin39 := openBlockVal act0 39 (by decide)
            (by change (39, 39) ∈ entryMap (Fn.build_tokenizer.live 2); decide)
          have end39 := openBlockVal active2 39 (by decide)
            (by change (39, 39) ∈ entryMap (Fn.build_tokenizer.live 8); decide)
          simp only [savedControls]
          rw [end39, kept2.get 39 (by decide) (by decide), begin39]
          exact (congrArg Prod.snd cs.2.2.2.2.2.2).trans
            (congrArg (fun val : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (val.get 32))
              (args.saved.get 39 (by decide) (by decide)))
        exact indexedToCutWeaken (next hdr subAllocs (by rw [storeZ, store1]; exact times2) mx) (by omega)
      · have zero : Llama2c.word out.values 0 = 0 := Classical.not_not.mp nz
        have thread : openGuardNextThread out.values w2 k2 = Build.block 24 Fn.build_tokenizer.b24 w2 k2 entryStack := by
          unfold openGuardNextThread; exact ite_eq_right nz
        rw [thread] at active2
        have zv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat)) :=
          openBlockVal active2 j hj (liveB24 j m)
        have pc24 : Thread.pc image (Build.block 24 Fn.build_tokenizer.b24 w2 k2 entryStack) = some failedOpenPc := by
          rw [builderPc rfl]
        have reZ := failedOpenReentry ag2 active2.running (ripOfPc ag2 active2.running pc24)
        obtain ⟨frameZ, heapZ⟩ := assemble zv reZ
        have null1 := nullPost zero
        have w2_3 : Llama2c.word w2 3 = reg (atPrefix l entry) .rsi :=
          (congrArg (Value.get 64) (kept2.get 3 (by decide) (by decide))).trans
            (cs.1.trans ((congrArg (Value.get 64) (args.saved.get 3 (by decide) (by decide))).trans
              (regs.path.trans (by simp only [entryCall, Llama2c.word, argsOf_get]; rfl))))
        have timesOutZ : TimersExpired out.store z.machine.external := storeZ ▸ (store1 ▸ times2)
        have run24 : Running z l.tid (Build.block 24 Fn.build_tokenizer.b24 w2 z.machine.external entryStack) := by
          rw [storeZ]; exact active2.running
        have fin := onNull frameZ heapZ physZ null1 w2_3 timesOutZ outside2.exhausted state2 ag2 run24 onlyZ
        exact indexedToCutWeaken fin (by have := frameZ.kernel.armedBound; omega))
  exact indexedToCutWeaken walked (by have := kernel1.armedBound; omega)

/-- The guard continuation consuming the block-8 state alone. -/
theorem openAfterFopenGen {l entry H₀ start J x tables b v p k w} {y y1 : State image} {a : Fopen.Context}
    {p' i out rs}
    {NullPost : HeapState → Prop} {failedBudget : Nat}
    (onNull : ∀ {dsZ J'} {z : State image} {w2},
      TokFrame l entry H₀ dsZ J' z.machine 72 → HeapAt l dsZ J' →
      AllocatorReplies.PhysicalFacts l z.machine →
      NullPost J' →
      Llama2c.word w2 3 = reg (atPrefix l entry) .rsi →
      TimersExpired out.store z.machine.external →
      (Ladder.trace P l.initial dsZ).ending = .exhausted → atPrefix l dsZ = z.machine →
      Agrees instrs.lifting z →
      Running z l.tid (Build.block 24 Fn.build_tokenizer.b24 w2 z.machine.external entryStack) →
      OnlyTask z.machine l.tid →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) dsZ z.machine
        (failedBudget + armedCount z.machine.external))
    (cut : CutState l .tokenizer entry H₀)
    (h : TablesBack l entry H₀ start J x tables)
    (run₀ : Running x l.tid (openThread v x.machine.external))
    (regs : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078)
    (room : Room k (Llama2c.word v 5))
    (times : TimersExpired x.machine.external k) (args : OpenArgs v w)
    (facts : OpenEntryFacts l entry H₀ (start ++ p) J y v w k tables)
    (aCall : a.caller = ⟨w, y.machine.external⟩)
    (phys1 : AllocatorReplies.PhysicalFacts l y1.machine) (kernel1 : KernelFacts l y1.machine)
    (walk1 : CallLegs.WalkReceipts l ((start ++ p) ++ (p' ++ [.run i])) (start ++ p) ((start ++ p) ++ (p' ++ [.run i])))
    (ag1 : Agrees instrs.lifting y1)
    (run1 : Running y1 l.tid (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack))
    (only1 : OnlyTask y1.machine l.tid)
    (ex1 : (Ladder.trace P l.initial (((start ++ p) ++ p') ++ [.run i])).ending = .exhausted)
    (at1 : atPrefix l (((start ++ p) ++ p') ++ [.run i]) = y1.machine)
    (store1 : out.store = y1.machine.external)
    (postC : (Fopen.timerSpec l.tid).post a out rs)
    (postResult :
      ∃ J', HeapAt l (((start ++ p) ++ p') ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
        BytesKept y.machine.external out.store [(reg (atPrefix l entry) .rsp + 8 + 368, 544)] ∧
        (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
        (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
          ProvableZdr.Llama2c.Main.Cleanup.transformerField (atPrefix l entry).external
            (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
        J'.ctx.initDone ≠ 0 ∧
        (Llama2c.word out.values 0 ≠ 0 →
          FrontAccount l J' 3 ∧ FrontBound l (((start ++ p) ++ p') ++ [.run i]) 3 ∧
          FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
        (Llama2c.word out.values 0 = 0 → NullPost J'))
    (next : ∀ {ds' J' x' fp}, HeaderEntry l entry H₀ ds' J' x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) (((start ++ p) ++ p') ++ [.run i]) y1.machine
      ((b + (failedBudget + armedCount l.initial.external)) + (2 + armedCount l.initial.external)) :=
  openAfterFopenGuard onNull cut h run₀ regs room times args facts aCall phys1 kernel1 walk1
    ag1 run1 only1 ex1 at1 store1 postC postResult (fun hdr _ _ _ => next hdr)

/-- **After `fopen`'s RET (core).** Takes the existential postcondition of `fopen`
    directly so both `OpenInterfaces` and `openPostOf` share one proof. -/
theorem openAfterFopenCore {l entry H₀ start J x tables b v p k w} {y y1 : State image}
    {a : Fopen.Context} {p' i out rs}
    (failed : FailedOpenExitTail l entry H₀) (cut : CutState l .tokenizer entry H₀)
    (h : TablesBack l entry H₀ start J x tables)
    (run₀ : Running x l.tid (openThread v x.machine.external))
    (regs : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078)
    (room : Room k (Llama2c.word v 5))
    (times : TimersExpired x.machine.external k) (args : OpenArgs v w)
    (facts : OpenEntryFacts l entry H₀ (start ++ p) J y v w k tables)
    (aCall : a.caller = ⟨w, y.machine.external⟩)
    (phys1 : AllocatorReplies.PhysicalFacts l y1.machine) (kernel1 : KernelFacts l y1.machine)
    (walk1 : CallLegs.WalkReceipts l ((start ++ p) ++ (p' ++ [.run i])) (start ++ p) ((start ++ p) ++ (p' ++ [.run i])))
    (ag1 : Agrees instrs.lifting y1)
    (run1 : Running y1 l.tid (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack))
    (only1 : OnlyTask y1.machine l.tid)
    (ex1 : (Ladder.trace P l.initial (((start ++ p) ++ p') ++ [.run i])).ending = .exhausted)
    (at1 : atPrefix l (((start ++ p) ++ p') ++ [.run i]) = y1.machine)
    (store1 : out.store = y1.machine.external)
    (postC : (Fopen.timerSpec l.tid).post a out rs)
    (postResult :
      ∃ J', HeapAt l (((start ++ p) ++ p') ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
        BytesKept y.machine.external out.store [(reg (atPrefix l entry) .rsp + 8 + 368, 544)] ∧
        (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
        (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
          ProvableZdr.Llama2c.Main.Cleanup.transformerField (atPrefix l entry).external
            (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
        J'.ctx.initDone ≠ 0 ∧
        (Llama2c.word out.values 0 ≠ 0 →
          FrontAccount l J' 3 ∧ FrontBound l (((start ++ p) ++ p') ++ [.run i]) 3 ∧
          FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
        (Llama2c.word out.values 0 = 0 → Concrete.StdioInv l {y1.machine with external := out.store} J'))
    (next : ∀ {ds' J' x' fp}, HeaderEntry l entry H₀ ds' J' x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) (((start ++ p) ++ p') ++ [.run i]) y1.machine
      ((b + (165 + armedCount l.initial.external)) + (2 + armedCount l.initial.external)) :=
  openAfterFopenGen
    (NullPost := fun J' => Concrete.StdioInv l {y1.machine with external := out.store} J')
    (failedBudget := 165)
    (fun frameZ heapZ physZ stdio1 _ timesOutZ exZ stateZ agZ run24 onlyZ =>
      (failed frameZ heapZ physZ (concreteStdioSameStore (concreteStdioTimers stdio1 timesOutZ) rfl)
        exZ stateZ agZ run24 onlyZ).1)
    cut h run₀ regs room times args facts aCall phys1 kernel1 walk1 ag1 run1 only1 ex1 at1 store1
    postC postResult next

/-- **After `fopen`'s RET.** Backwards-compatible wrapper over `openAfterFopenCore`
    taking `OpenInterfaces`. -/
theorem openAfterFopen {C budget l entry H₀ start J x tables b v p k w} {y y1 : State image} {a : Fopen.Context}
    {p' i out rs}
    (iface : OpenInterfaces C budget l entry H₀) (cut : CutState l .tokenizer entry H₀)
    (h : TablesBack l entry H₀ start J x tables)
    (run₀ : Running x l.tid (openThread v x.machine.external))
    (regs : Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078)
    (room : Room k (Llama2c.word v 5))
    (times : TimersExpired x.machine.external k) (args : OpenArgs v w)
    (facts : OpenEntryFacts l entry H₀ (start ++ p) J y v w k tables)
    (aCall : a.caller = ⟨w, y.machine.external⟩) (aH : a.H = J) (aTok : a.token = true)
    (phys1 : AllocatorReplies.PhysicalFacts l y1.machine) (kernel1 : KernelFacts l y1.machine)
    (walk1 : CallLegs.WalkReceipts l ((start ++ p) ++ (p' ++ [.run i])) (start ++ p) ((start ++ p) ++ (p' ++ [.run i])))
    (hist : NativeReplies l (start ++ p) ((start ++ p) ++ p') rs)
    (ag1 : Agrees instrs.lifting y1)
    (run1 : Running y1 l.tid (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack))
    (only1 : OnlyTask y1.machine l.tid)
    (ex1 : (Ladder.trace P l.initial (((start ++ p) ++ p') ++ [.run i])).ending = .exhausted)
    (at1 : atPrefix l (((start ++ p) ++ p') ++ [.run i]) = y1.machine)
    (store1 : out.store = y1.machine.external)
    (postC : (Fopen.timerSpec l.tid).post a out rs)
    (next : ∀ {ds' J' x' fp}, HeaderEntry l entry H₀ ds' J' x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) (((start ++ p) ++ p') ++ [.run i]) y1.machine
      ((b + (165 + armedCount l.initial.external)) + (2 + armedCount l.initial.external)) :=
  openAfterFopenCore iface.failed cut h run₀ regs room times args facts aCall
    phys1 kernel1 walk1 ag1 run1 only1 ex1 at1 store1 postC
    (iface.post [(reg (atPrefix l entry) .rsp + 8 + 368, 544)] facts aCall aH aTok
      (objectKeepOpen l entry) walk1 hist ex1 at1 store1 postC)
    next

/-- **B2 core (generalized over the null-return payload and failed-open budget).** -/
theorem openStepGen {budget failedBudget l entry H₀ ds J x tables b}
    (NullPost : State image → Fopen.Out → HeapState → Prop)
    (onNull : ∀ {y1 : State image} {out : Fopen.Out} {dsZ J'} {z : State image} {w2},
      TokFrame l entry H₀ dsZ J' z.machine 72 → HeapAt l dsZ J' →
      AllocatorReplies.PhysicalFacts l z.machine →
      NullPost y1 out J' →
      Llama2c.word w2 3 = reg (atPrefix l entry) .rsi →
      TimersExpired out.store z.machine.external →
      (Ladder.trace P l.initial dsZ).ending = .exhausted → atPrefix l dsZ = z.machine →
      Agrees instrs.lifting z →
      Running z l.tid (Build.block 24 Fn.build_tokenizer.b24 w2 z.machine.external entryStack) →
      OnlyTask z.machine l.tid →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) dsZ z.machine
        (failedBudget + armedCount z.machine.external))
    (cut : CutState l .tokenizer entry H₀) (h : TablesBack l entry H₀ ds J x tables)
    (callAt : ∀ {now y v w k},
      OpenEntryFacts l entry H₀ now J y v w k tables →
      Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078 →
      ∃ a : Fopen.Context,
        a.caller = ⟨w, y.machine.external⟩ ∧
        a.caller.ret = 0x404402 ∧
        Fopen.TimerReady a ∧
        (∀ {t},
          Thread.enterFn image "fopen" w y.machine.external (Build.frames 7 0x404402 entryStack) = some t →
          (Ladder.trace P l.initial now).ending = .exhausted →
          atPrefix l now = y.machine → Agrees instrs.lifting y →
          Running y l.tid t → OnlyTask y.machine l.tid →
          Musl.Stdio.Interior.ScopedFileCallHandoff (AllocatorReplies.PhysicalFacts l) False l .tokenizerBack
            (RowStop l .tokenizer (atPrefix l entry)) budget (Fopen.timerSpec l.tid) a now y
            (Build.frames 7 0x404402 entryStack)) ∧
        (∀ {p' i} {y1 : State image} {out rs},
          CallLegs.WalkReceipts l (now ++ (p' ++ [.run i])) now (now ++ (p' ++ [.run i])) →
          NativeReplies l now (now ++ p') rs →
          (Ladder.trace P l.initial ((now ++ p') ++ [.run i])).ending = .exhausted →
          atPrefix l ((now ++ p') ++ [.run i]) = y1.machine →
          out.store = y1.machine.external →
          (Fopen.timerSpec l.tid).post a out rs →
          ∃ J', HeapAt l ((now ++ p') ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
            BytesKept y.machine.external out.store [(reg (atPrefix l entry) .rsp + 8 + 368, 544)] ∧
            (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
            (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
              ProvableZdr.Llama2c.Main.Cleanup.transformerField (atPrefix l entry).external
                (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
            J'.ctx.initDone ≠ 0 ∧
            (Llama2c.word out.values 0 ≠ 0 →
              FrontAccount l J' 3 ∧ FrontBound l ((now ++ p') ++ [.run i]) 3 ∧
              FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
            (Llama2c.word out.values 0 = 0 → NullPost y1 out J')))
    (next : ∀ {ds' J' x' fp}, HeaderEntry l entry H₀ ds' J' x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (b + openCostWith l failedBudget budget) := by
  obtain ⟨v, run₀, regs⟩ := h.running
  have armed0 : armedCount x.machine.external ≤ armedCount l.initial.external := h.frame.kernel.armedBound
  have window := h.frame.heap.window
  have act0 : AtThread l.tid x (openThread v x.machine.external) := ⟨h.agrees, run₀⟩
  have v4 : Llama2c.word v 4 = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 72 :=
    ((argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (openVal act0 4 (by decide) (by decide)))).symm.trans
      h.frame.rsp
  have slotEq : Build.slot v = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by
    change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega
  have pushW : Writable image.code x.machine.external (Build.slot v) 8 := by
    rw [slotEq]; exact window.writeAt (by decide) (by decide)
  have room0 : Room x.machine.external (Llama2c.word v 5) :=
    Build.mainOpenRoom (mainCaller_rsp (atPrefix l entry) ▸ h.frame.heap) regs (by decide) h.files.streams.rodata
  have src : OpenSource l entry H₀ x v := ⟨⟨ds, J, h.frame⟩, h.physical.safe, room0, pushW⟩
  let B := ((b + (failedBudget + armedCount l.initial.external)) + (2 + armedCount l.initial.external) + budget) + 1 +
    callsBudget image "fopen" (Fopen.timerSpec l.tid) 0
  have walked := openWalk (entry := entry) src h.exhausted h.state h.agrees run₀ h.only (b := B)
    (fun {now y th} opos ag run only pc => by
      obtain ⟨p, k, w, rfl, outside, state, times, args, stored, rfl, entered, active, only'⟩ :=
        opos.atEntry src run pc
      have ⟨_, _, roomK, pushK⟩ := src.retimed times
      have facts := openCallState cut h run₀ regs roomK pushK times args outside state stored active
      obtain ⟨a, aCall, aRet, aReady, callHandoff, callPost⟩ := callAt facts regs
      have entered' : Thread.enterFn image "fopen" w y.machine.external (Build.frames 7 0x404402 entryStack) =
          some (fopenTarget w (openedMem v k)) := by
        rw [stored]; exact entered
      have preF : (Fopen.timerSpec l.tid).pre a w y.machine.external :=
        ⟨⟨congrArg (fun c : Call => c.args) aCall.symm, congrArg (fun c : Call => c.mem) aCall.symm⟩,
         (congrArg (fun c : Call => c.mem.current) aCall).trans run.current, aReady⟩
      obtain ⟨I, handoff, startInv, hbudget, invFacts⟩ :=
        callHandoff entered' outside.exhausted state ag run only'
      obtain ⟨t', en, game⟩ :=
        (fopenTimerContract l.tid).budget 0 a w y.machine.external (Nat.le_refl _) preF
          (Build.frames 7 0x404402 entryStack)
      cases Option.some.inj (en.symm.trans entered')
      have body := game _ instrs.lifting l.tid run.current only' _ ReplyHistory []
      exact Musl.Stdio.Interior.scopedToCutAndSites handoff body outside.exhausted state startInv ag run only'
        (Nat.le_trans hbudget (by omega)) (fun _ _ h => h.elim)
        (fopenPop aRet (fun p' i y1 out rs inv ag1 run1 only1 postC hist ex1 at1 store1 => by
          obtain ⟨phys1, kernel1, _, walk1, _⟩ := invFacts inv
          exact indexedToCutWeaken
            (openAfterFopenGen (NullPost := NullPost y1 out) (failedBudget := failedBudget)
              onNull cut h run₀ regs roomK times args facts aCall
              phys1 kernel1 walk1 ag1 run1 only1 ex1 at1 store1 postC
              (callPost walk1 hist ex1 at1 store1 postC) next)
            (by omega))))
  exact indexedToCutWeaken walked (by unfold openCostWith; dsimp only [B]; omega)

/-- The direct fopen call and its return receipts, carrying context evidence for the caller. -/
def DirectOpenCall (l : Launch) (entry : List Decision) (H₀ J : HeapState) (tables : Tables)
    (fopenBudget : Nat) (ContextOK : State image → Regs → Regs → Fopen.Context → Prop)
    (NullPost : State image → Fopen.Out → HeapState → Prop) : Prop :=
  ∀ {now y v w k},
      OpenEntryFacts l entry H₀ now J y v w k tables →
      Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078 →
      ∃ a : Fopen.Context,
        a.caller = ⟨w, y.machine.external⟩ ∧
        a.caller.ret = 0x404402 ∧
        ContextOK y v w a ∧
        (∀ {t} (b' : Nat),
          Thread.enterFn image "fopen" w y.machine.external (Build.frames 7 0x404402 entryStack) = some t →
          (Ladder.trace P l.initial now).ending = .exhausted →
          atPrefix l now = y.machine → Agrees instrs.lifting y →
          Running y l.tid t → OnlyTask y.machine l.tid →
          (∀ {p' z acc u out},
            let q := now ++ p'
            AllocatorInterior l instrs now y (Build.frames 7 0x404402 entryStack) q z →
            NativeReplies l now q acc →
            Agrees instrs.lifting z →
            Running z l.tid u →
            ReturnThread image (Build.frames 7 0x404402 entryStack) out u →
            (Fopen.timerSpec l.tid).post a out acc →
            ∃ vRet, Thread.ret image (Build.frames 7 0x404402 entryStack) out = .next vRet ∧
              ∀ i y1,
                (linuxUserVM image instrs.knows).step z (.run i) = .next y1 [] →
                Agrees instrs.lifting y1 →
                Running y1 l.tid vRet →
                OnlyTask y1.machine l.tid →
                (Ladder.trace P l.initial (q ++ [.run i])).ending = .exhausted →
                atPrefix l (q ++ [.run i]) = y1.machine →
                out.store = y1.machine.external →
                AllocatorReplies.PhysicalFacts l y1.machine →
                KernelFacts l y1.machine →
                IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry))
                  (q ++ [.run i]) y1.machine b') →
          IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry))
            now y.machine (b' + fopenBudget)) ∧
        (∀ {t p' z acc u out i y1},
          Thread.enterFn image "fopen" w y.machine.external (Build.frames 7 0x404402 entryStack) = some t →
          Agrees instrs.lifting y → Running y l.tid t → OnlyTask y.machine l.tid →
          AllocatorInterior l instrs now y (Build.frames 7 0x404402 entryStack) (now ++ p') z →
          NativeReplies l now (now ++ p') acc →
          Running z l.tid u →
          ReturnThread image (Build.frames 7 0x404402 entryStack) out u →
          (linuxUserVM image instrs.knows).step z (.run i) = .next y1 [] →
          atPrefix l ((now ++ p') ++ [.run i]) = y1.machine →
          out.store = y1.machine.external →
          CallLegs.WalkReceipts l ((now ++ p') ++ [.run i]) now ((now ++ p') ++ [.run i]) ∧
          ∃ J', HeapAt l ((now ++ p') ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
            BytesKept y.machine.external out.store [(reg (atPrefix l entry) .rsp + 8 + 368, 544)] ∧
            (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
            (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
              ProvableZdr.Llama2c.Main.Cleanup.transformerField (atPrefix l entry).external
                (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
            J'.ctx.initDone ≠ 0 ∧
            (Llama2c.word out.values 0 ≠ 0 →
              FrontAccount l J' 3 ∧ FrontBound l ((now ++ p') ++ [.run i]) 3 ∧
              FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
            (Llama2c.word out.values 0 = 0 → NullPost y1 out J'))

/-- **B2 core (direct `tokFopenToCut` handoff):** runs `fopen` directly
    via `runFopen` (matching `FopenCall.tokFopenToCut`), passing the physical
    RET-step witnesses (`AllocatorInterior`, `NativeReplies`, `Running`,
    `ReturnThread`, `go`) straight into `onReturn` (`OpenPostProof.openPostFailed`)
    and `openAfterFopenGen`. -/
theorem openStepDirectWith {fopenBudget failedBudget l entry H₀ ds J x tables b}
    (ContextOK : State image → Regs → Regs → Fopen.Context → Prop)
    (Landing : HeapState → State image → Ptr → Prop)
    (NullPost : State image → Fopen.Out → HeapState → Prop)
    (onNull : ∀ {y1 : State image} {out : Fopen.Out} {dsZ J'} {z : State image} {w2},
      TokFrame l entry H₀ dsZ J' z.machine 72 → HeapAt l dsZ J' →
      AllocatorReplies.PhysicalFacts l z.machine →
      NullPost y1 out J' →
      Llama2c.word w2 3 = reg (atPrefix l entry) .rsi →
      TimersExpired out.store z.machine.external →
      (Ladder.trace P l.initial dsZ).ending = .exhausted → atPrefix l dsZ = z.machine →
      Agrees instrs.lifting z →
      Running z l.tid (Build.block 24 Fn.build_tokenizer.b24 w2 z.machine.external entryStack) →
      OnlyTask z.machine l.tid →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) dsZ z.machine
        (failedBudget + armedCount z.machine.external))
    (cut : CutState l .tokenizer entry H₀) (h : TablesBack l entry H₀ ds J x tables)
    (callAt : DirectOpenCall l entry H₀ J tables fopenBudget ContextOK NullPost)
    (land : ∀ {p y v w k a out rs ds' J' x'},
      OpenEntryFacts l entry H₀ (ds ++ p) J y v w k tables →
      ContextOK y v w a → (Fopen.timerSpec l.tid).post a out rs →
      HeaderEntry l entry H₀ ds' J' x' tables (Llama2c.word out.values 0) →
      (∀ r ∈ J.allocs, r ∈ J'.allocs) → TimersExpired out.store x'.machine.external →
      (savedControls (argsOf (Machine.ThreadContext.capture x'.machine))).2 =
        (savedControls (argsOf (Machine.ThreadContext.capture x.machine))).2 →
      Landing J' x' (Llama2c.word out.values 0))
    (next : ∀ {ds' J' x' fp}, HeaderEntry l entry H₀ ds' J' x' tables fp →
      Landing J' x' fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (b + openCostDirect l failedBudget fopenBudget) := by
  obtain ⟨v, run₀, regs⟩ := h.running
  have armed0 : armedCount x.machine.external ≤ armedCount l.initial.external := h.frame.kernel.armedBound
  have window := h.frame.heap.window
  have act0 : AtThread l.tid x (openThread v x.machine.external) := ⟨h.agrees, run₀⟩
  have v4 : Llama2c.word v 4 = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 72 :=
    ((argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (openVal act0 4 (by decide) (by decide)))).symm.trans
      h.frame.rsp
  have slotEq : Build.slot v = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by
    change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega
  have pushW : Writable image.code x.machine.external (Build.slot v) 8 := by
    rw [slotEq]; exact window.writeAt (by decide) (by decide)
  have room0 : Room x.machine.external (Llama2c.word v 5) :=
    Build.mainOpenRoom (mainCaller_rsp (atPrefix l entry) ▸ h.frame.heap) regs (by decide) h.files.streams.rodata
  have src : OpenSource l entry H₀ x v := ⟨⟨ds, J, h.frame⟩, h.physical.safe, room0, pushW⟩
  let B := ((b + (failedBudget + armedCount l.initial.external)) + (2 + armedCount l.initial.external)) + fopenBudget
  have walked := openWalk (entry := entry) src h.exhausted h.state h.agrees run₀ h.only (b := B)
    (fun {now y th} opos ag run only pc => by
      obtain ⟨p, k, w, rfl, outside, state, times, args, stored, rfl, entered, active, only'⟩ :=
        opos.atEntry src run pc
      have ⟨_, _, roomK, pushK⟩ := src.retimed times
      have facts := openCallState cut h run₀ regs roomK pushK times args outside state stored active
      obtain ⟨a, aCall, aRet, ctx, runFopen, onReturn⟩ := callAt facts regs
      have entered' : Thread.enterFn image "fopen" w y.machine.external (Build.frames 7 0x404402 entryStack) =
          some (fopenTarget w (openedMem v k)) := by
        rw [stored]; exact entered
      refine runFopen ((b + (failedBudget + armedCount l.initial.external)) + (2 + armedCount l.initial.external))
        entered' outside.exhausted state ag run only' ?_
      intro p' z acc u out q inside log _agZ runZ retZ postC
      have pop : Thread.ret image (Build.frames 7 0x404402 entryStack) out =
          .next (Build.block 7 Fn.build_tokenizer.b7 out.values out.store entryStack) := by
        unfold Build.frames
        rw [Thread.ret_call, postC.1.1, aRet, ite_eq_left (by decide), Thread.enter_of_func Build.lookup]; rfl
      refine ⟨_, pop, fun i y1 go ag1 run1 only1 ex1 at1 store1 phys1 kernel1 => ?_⟩
      obtain ⟨walk1, postExist⟩ := onReturn entered' ag run only' inside log runZ retZ go at1 store1
      have walk1' : CallLegs.WalkReceipts l ((ds ++ p) ++ (p' ++ [.run i])) (ds ++ p)
          ((ds ++ p) ++ (p' ++ [.run i])) := by
        simpa only [List.append_assoc] using walk1
      exact openAfterFopenGuard (NullPost := NullPost y1 out) (failedBudget := failedBudget)
        onNull cut h run₀ regs roomK times args facts aCall
        phys1 kernel1 walk1' ag1 run1 only1 ex1 at1 store1 postC postExist (fun hdr sub tailTimes mx =>
          next hdr (land facts ctx postC hdr sub tailTimes mx)))
  exact indexedToCutWeaken walked (by unfold openCostDirect; dsimp only [B]; omega)

/-- Direct open with the original readiness witness and the block-8 continuation. -/
theorem openStepDirect {fopenBudget failedBudget l entry H₀ ds J x tables b}
    (NullPost : State image → Fopen.Out → HeapState → Prop)
    (onNull : ∀ {y1 : State image} {out : Fopen.Out} {dsZ J'} {z : State image} {w2},
      TokFrame l entry H₀ dsZ J' z.machine 72 → HeapAt l dsZ J' →
      AllocatorReplies.PhysicalFacts l z.machine →
      NullPost y1 out J' →
      Llama2c.word w2 3 = reg (atPrefix l entry) .rsi →
      TimersExpired out.store z.machine.external →
      (Ladder.trace P l.initial dsZ).ending = .exhausted → atPrefix l dsZ = z.machine →
      Agrees instrs.lifting z →
      Running z l.tid (Build.block 24 Fn.build_tokenizer.b24 w2 z.machine.external entryStack) →
      OnlyTask z.machine l.tid →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) dsZ z.machine
        (failedBudget + armedCount z.machine.external))
    (cut : CutState l .tokenizer entry H₀) (h : TablesBack l entry H₀ ds J x tables)
    (callAt : DirectOpenCall l entry H₀ J tables fopenBudget (fun _ _ _ a => Fopen.TimerReady a) NullPost)
    (next : ∀ {ds' J' x' fp}, HeaderEntry l entry H₀ ds' J' x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (b + openCostDirect l failedBudget fopenBudget) :=
  openStepDirectWith (fun _ _ _ a => Fopen.TimerReady a) (fun _ _ _ => True)
    NullPost onNull cut h (fun e regs => callAt e regs)
    (fun _ _ _ _ _ _ _ => trivial) (fun he _ => next he)

/-- **B2 core.** Parameterized by a single call-site bundle supplying the
    `Fopen.Context`, its concrete `ScopedFileCallHandoff`, and its postcondition,
    so both `OpenInterfaces` and `openReady`/`openPostOf` share the
    exact same B2 walk and guard proofs. -/
theorem openStepCore {budget l entry H₀ ds J x tables b}
    (failed : FailedOpenExitTail l entry H₀)
    (cut : CutState l .tokenizer entry H₀) (h : TablesBack l entry H₀ ds J x tables)
    (callAt : ∀ {now y v w k},
      OpenEntryFacts l entry H₀ now J y v w k tables →
      Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078 →
      ∃ a : Fopen.Context,
        a.caller = ⟨w, y.machine.external⟩ ∧
        a.caller.ret = 0x404402 ∧
        Fopen.TimerReady a ∧
        (∀ {t},
          Thread.enterFn image "fopen" w y.machine.external (Build.frames 7 0x404402 entryStack) = some t →
          (Ladder.trace P l.initial now).ending = .exhausted →
          atPrefix l now = y.machine → Agrees instrs.lifting y →
          Running y l.tid t → OnlyTask y.machine l.tid →
          Musl.Stdio.Interior.ScopedFileCallHandoff (AllocatorReplies.PhysicalFacts l) False l .tokenizerBack
            (RowStop l .tokenizer (atPrefix l entry)) budget (Fopen.timerSpec l.tid) a now y
            (Build.frames 7 0x404402 entryStack)) ∧
        (∀ {p' i} {y1 : State image} {out rs},
          CallLegs.WalkReceipts l (now ++ (p' ++ [.run i])) now (now ++ (p' ++ [.run i])) →
          NativeReplies l now (now ++ p') rs →
          (Ladder.trace P l.initial ((now ++ p') ++ [.run i])).ending = .exhausted →
          atPrefix l ((now ++ p') ++ [.run i]) = y1.machine →
          out.store = y1.machine.external →
          (Fopen.timerSpec l.tid).post a out rs →
          ∃ J', HeapAt l ((now ++ p') ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
            BytesKept y.machine.external out.store [(reg (atPrefix l entry) .rsp + 8 + 368, 544)] ∧
            (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
            (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
              ProvableZdr.Llama2c.Main.Cleanup.transformerField (atPrefix l entry).external
                (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ r.1) ∧
            J'.ctx.initDone ≠ 0 ∧
            (Llama2c.word out.values 0 ≠ 0 →
              FrontAccount l J' 3 ∧ FrontBound l ((now ++ p') ++ [.run i]) 3 ∧
              FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
            (Llama2c.word out.values 0 = 0 → Concrete.StdioInv l {y1.machine with external := out.store} J')))
    (next : ∀ {ds' J' x' fp}, HeaderEntry l entry H₀ ds' J' x' tables fp →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds' x'.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine (b + openCostTail l budget) :=
  openStepGen (budget := budget) (failedBudget := 165)
    (fun y1 out J' => Concrete.StdioInv l {y1.machine with external := out.store} J')
    (fun frameZ heapZ physZ stdio1 _ timesOutZ exZ stateZ agZ run24 onlyZ =>
      (failed frameZ heapZ physZ (concreteStdioSameStore (concreteStdioTimers stdio1 timesOutZ) rfl)
        exZ stateZ agZ run24 onlyZ).1)
    cut h callAt next

end ProvableZdr.Llama2c.BuildTokenizer.Machine
