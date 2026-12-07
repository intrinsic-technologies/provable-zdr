import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Assembly
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Musl.Stdio Llama2c.Main.BuildTokenizerSampler Mallocng.ScratchDepth.Interior

namespace AssistantCount
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem callStack (label : Nat) (pc : Ptr) :
    ChatStack (.call "chat" label (some ⟨64,pc⟩) :: mainCaller) := by
  refine ⟨[.call "chat" label (some ⟨64,pc⟩)], rfl, ?_⟩
  intro fr member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨_, _, _, rfl, .inl (by decide +kernel), trivial⟩

/-- Before the block transfer, each instruction retains the chat caller and its
    block label. Its memory effect is checked against the writable file-page frame. -/
theorem blockPath {l : Launch} {t : Thread KernelData} {n : Nat}
    (fn : t.fn = "chat") (st : t.stack = mainCaller)
    (bound : t.index + n ≤ (Img.Fn.chat.counts t.label).length)
    (pc : ∀ i < (Img.Fn.chat.counts t.label).length,
      MallocReach.ordinaryPC (Img.place_chat.pc Img.Fn.chat.code
        (Img.Fn.chat.code.firsts.get t.label + i)) = true)
    (keeps : BodyKeeps t.cursor.body) (apart : Basic.Space.FilesApart t.cursor.store) :
    PurePath l t n := by
  intro i u v short steps go
  induction steps generalizing n with
  | zero =>
    refine ⟨fn ▸ .inl (by decide +kernel), fn ▸ trivial, st ▸ ⟨[], rfl, by simp [ChatFrames]⟩,
      fn ▸ (by decide), ?_, ?_⟩
    · intro base s atPC
      obtain ⟨e, found, rip⟩ := atPC.rip
      rw [fn] at found
      cases Option.some.inj ((show Img.image.entry "chat" = some ⟨Img.Fn.chat.fn,Img.place_chat⟩ from rfl).symm.trans found)
      rw [rip]
      exact pc _ (by omega)
    · have kept := keeps.next ⟨apart, rfl, fun _ _ _ _ => rfl⟩ go
      exact ⟨kept.2.1, kept.2.2⟩
  | @succ j a b u first rest ih =>
    have found : Img.image.func a.fn = some (Img.Fn.chat.ir Img.place_chat) := fn ▸ ForwardSite.lookup
    have inside : a.index+1 < (Img.Fn.chat.counts a.label).length := by omega
    rw [Thread.step_inside found inside] at first
    split at first
    · rename_i cursor moved
      cases first
      have files : Files a.cursor.store a.cursor.store := ⟨apart, rfl, fun _ _ _ _ => rfl⟩
      have kept := keeps.advance moved files
      exact ih (n := n-1) fn st (by change a.index+1+(n-1) ≤ (Img.Fn.chat.counts a.label).length; omega) pc kept.1 kept.2.1 (by omega) go
    · cases first

theorem slotEq (entry : KernelState) :
    Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - 3360 := by
  rw [chatCaller_sp_eq]; bv_omega

/-- Caller memory retained by the return-address store and subsequent timer
    decisions. The frame starts at the caller SP, just above the stored word. -/
structure Pushed (l : Launch) (entry : KernelState) (J : HeapState) (phase : ChatInputPhase)
    (m k : KernelData) : Prop where
  alive : ChatPersistent l entry k
  stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := k}
  input : ChatInputAt l {l.initial with external := k} phase
  task : CallsTaskEntry k l.tid
  spent : Loop.pipeSpent l k = Loop.pipeSpent l m
  kept : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m k
  space : k.currentSpace? = m.currentSpace?
  fs : k.fileSystem = m.fileSystem

theorem pushed {l entry J phase m k} {pc : Ptr}
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := m})
    (input : ChatInputAt l {l.initial with external := m} phase)
    (task : CallsTaskEntry m l.tid)
    (el : TimersExpired (memStore m (Alloc.sp (chatCaller entry)-8) pc) k) :
    Pushed l entry J phase m k := by
  let sp := Alloc.sp (chatCaller entry)
  let base := (mainBase entry + 968).toNat
  have ⟨main, spN, low, high, lim⟩ := p.frameNat
  have slotN : (sp-8).toNat = base - 3360 := by
    rw [show sp-8 = _ from slotEq entry]
    exact p.window.at_ (by decide : 3360 ≤ 32712)
  change sp.toNat = base - 3352 at spN
  change 32712 ≤ base at low
  change 0x419000 ≤ base - 32712 at high
  change (mainBase entry).toNat = base - 968 at main
  have plus (i : Nat) (h : i < 2384) : (sp + BitVec.ofNat 64 i).toNat = sp.toNat + i :=
    toNat_add_ofNat (n := 2384) (by change sp.toNat + 2384 ≤ Memory.userLimit; omega) h
  let fr := KeptBytes.store m (sp-8) pc
  have ranges : ∀ w ∈ [(sp-8,8)], 0x419000 ≤ w.1.toNat ∧ w.1.toNat+w.2 ≤ Memory.userLimit := by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega
  have step : Pushed l entry J phase m (memStore m (sp-8) pc) := by
    obtain ⟨_, eqn⟩ := fr.eq
    refine ⟨p.afterLocalWrites fr ?_ ?_ ?_, ?_, ?_, task.of_tasks (by rw [eqn]) (by rw [eqn]),
      Output.pipeSpentAfterWrites l fr ?_, ?_, by rw [eqn]; rfl, by rw [eqn]⟩
    · intro w hw; obtain rfl := List.mem_singleton.mp hw
      have token : (sp+8).toNat = sp.toNat+8 := plus 8 (by decide)
      exact .inl ⟨3360,3352,by decide,by decide,by change base-3360 ≤ (sp-8).toNat; omega,by change (sp-8).toNat + 8 ≤ base - 3352; omega,
        .inl (by change (sp-8).toNat+8 ≤ (sp+8).toNat; omega)⟩
    · intro w hw; exact .inl (Nat.le_trans (by decide) (ranges w hw).1)
    · intro w hw; obtain rfl := List.mem_singleton.mp hw
      have sent : (sp+1167).toNat = sp.toNat+1167 := plus 1167 (by decide)
      exact .inr (by change (sp-8).toNat+8 ≤ (sp+1167).toNat; omega)
    · exact Prompt.stackWindow (s := {l.initial with external := m}) stdio fr (p.stackApart ranges)
        (fun i hi w hw => p.apartFromStatic (ChatPersistent.stdinLiveByteBound stdio.staticIn hi) (ranges w hw))
    · exact Prompt.inputAfterStack (s := {l.initial with external := m}) input stdio.staticIn fr (p.stackApart ranges)
        (fun i hi w hw => p.apartFromStatic (ChatPersistent.stdinLiveByteBound stdio.staticIn hi) (ranges w hw))
    · intro f hf w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact p.apartFromStatic (by decide) (ranges w hw)
    · apply StdoutBytesKept.of_bytes p fr.bytes _ (by change sp.toNat ≤ Memory.userLimit; omega)
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact .inl (by change base-32712 ≤ (sp-8).toNat ∧ (sp-8).toNat+8 ≤ sp.toNat; omega)
  change TimersExpired (memStore m (sp-8) pc) k at el
  generalize hx : memStore m (sp-8) pc = src at step el
  clear hx
  induction el with
  | refl => exact step
  | expire tm found tag armed _ ih =>
    have elapsed := TimersExpired.expire tm found tag armed (.refl _)
    exact ih ⟨step.alive.afterTimers elapsed, Loop.stdioAfterTimers step.stdio elapsed,
      Guide.windowAfterTimers elapsed step.input, step.task.of_tasks rfl rfl,
      step.spent, step.kept, step.space, step.fs⟩

theorem fsFrom {v w : Regs} (controls : savedControls v = savedControls w)
    (fs : word w 53 = 0x418078) : word v 53 = 0x418078 :=
  (congrArg Prod.fst controls).trans fs

theorem returnWord {c : Call} {k} (elapsed : TimersExpired c.mem k) :
    (Call.mk c.args k).ret = c.ret := by
  obtain ⟨args, m⟩ := c
  change TimersExpired m k at elapsed
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem keptAtCaller {l entry J phase m k n}
    (p : ChatPersistent l entry m) (push : Pushed l entry J phase m k)
    (frame : StdoutBytesKept entry (Alloc.sp (chatCaller entry)-8) k n) :
    StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m n := by
  apply push.kept.trans (frame.mono ?_)
  have spN := p.frameNat.2.1
  have addr : ((mainBase entry + 968) - 3360 : Ptr).toNat = (mainBase entry+968).toNat - 3360 := p.window.at_ (by decide : 3360 ≤ 32712)
  rw [slotEq,addr,spN]
  omega

end AssistantCount
end ProvableZdr.Llama2c.Parts.ChatLoop
