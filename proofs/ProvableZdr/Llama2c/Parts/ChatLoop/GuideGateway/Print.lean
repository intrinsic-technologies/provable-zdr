import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Guides

namespace ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Llama2c.ChatLoop Musl.Stdio Mallocng Parts.Chat.NativePrompt

theorem pipeSpent_eq_of_highWrites {l m n W}
    (inj : AllInjective m) (frame : KeptBytes m n W)
    (hHigh : ∀ w ∈ W, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) :
    Loop.pipeSpent l n = Loop.pipeSpent l m := by
  have loadLo (a : Ptr) (bits : Nat) (hLo : a.toNat + bits / 8 ≤ 0x419000) :
      memLoad n a bits = memLoad m a bits := by
    apply frame.load (Nat.le_trans hLo (by decide))
    intro w hw
    have hb := hHigh w hw
    exact inj.apart (Nat.le_trans hLo (by decide)) hb.2 (.inl (by dsimp only; omega))
  obtain ⟨_, hEq⟩ := frame.eq
  have pipesEq : n.pipes = m.pipes := by rw [hEq]
  have o40 : field n stdout 40 64 = field m stdout 40 64 := loadLo _ _ (by decide)
  have o56 : field n stdout 56 64 = field m stdout 56 64 := loadLo _ _ (by decide)
  have e40 : field n stderr 40 64 = field m stderr 40 64 := loadLo _ _ (by decide)
  have e56 : field n stderr 56 64 = field m stderr 56 64 := loadLo _ _ (by decide)
  have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := n } l.ports.sink =
      Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink := by
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
  change (Spec.Llama2c.pipeBytes { l.initial with external := n } l.ports.sink).length +
    Musl.Stdio.pending n stdout + Musl.Stdio.pending n stderr =
    (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
    Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
  unfold Musl.Stdio.pending; rw [pbEq, o40, o56, e40, e56]

theorem taskEntry_of_kept {m n W tid} (frame : KeptBytes m n W) (t : CallsTaskEntry m tid) :
    CallsTaskEntry n tid := by
  obtain ⟨_, hEq⟩ := frame.eq
  refine ⟨by rw [hEq]; exact t.current, fun t' tk h' => t.alone t' tk (by rw [hEq] at h'; exact h')⟩


theorem guideBudget {l entry t} (h : Prepared l entry t) :
    Loop.pipeSpent l t.m + t.site.bytes.length ≤ Spec.Llama2c.outMax := by
  apply Nat.le_trans (Nat.le_add_right _ (stillDue t))
  apply Nat.le_trans h.spent
  have small := h.pos
  unfold turnBudget Output.guideBytes
  cases eq : t.pos with
  | zero => decide +kernel
  | succ n =>
    simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.zero_add]
    rw [show userGuide.length + assistantGuide.length = 17 by decide +kernel]
    change 50 + 27*n + 17 ≤ 13848
    omega

/-- Admission for the concrete guide call, including its pushed return word. -/
theorem admitGuideCall {l entry t c} (h : Prepared l entry t)
    (p : ChatPersistent l entry t.m) (args : Guide.PrintArgs t.site t.v t.m c) :
    PrintEntry l entry t.J c (.piece t.site.literal t.site.bytes) t.phase := by
  have slot : word t.v 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [h.sp, chatCaller_sp_eq]; bv_omega
  have region : word t.v 4 - 232 = (mainBase entry + 968) - BitVec.ofNat 64 3584 := by
    rw [h.sp, chatCaller_sp_eq]; bv_omega
  have footprint : KeptBytes t.m c.mem [(word t.v 4 - 8, 8)] := by
    rw [args.mem]; exact KeptBytes.store ..
  have facts := p.belowChatSp_facts (w := (word t.v 4 - 8,8)) (k := 3360)
    (by decide) (by decide) (by change 8 ≤ 3360-3352; decide) slot
  have high : ∀ w ∈ [(word t.v 4 - 8,8)], 0x419000 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact facts.2.2.2
  have persistent := p.afterLocalWrites footprint
    (fun _ hw => by obtain rfl := List.mem_singleton.mp hw; exact facts.1)
    (fun _ hw => by obtain rfl := List.mem_singleton.mp hw; exact facts.2.1)
    (fun _ hw => by obtain rfl := List.mem_singleton.mp hw; exact facts.2.2.1)
  have apart := p.stackApart high
  have buffer := fun i hi w hw =>
    p.apartFromStatic (ChatPersistent.stdinLiveByteBound h.memory.stdio.staticIn (i := i) hi) (high w hw)
  refine ⟨Guide.printReady args (by rw [region]; exact p.regionAt (off := 3584) (len := 232) (by decide) (by decide)),
    args.format, ?_, ?_, by rw [args.df]; exact h.df, args.rsp.trans slot, persistent,
    Prompt.stackWindow (s := {l.initial with external := t.m}) h.memory.stdio footprint apart buffer,
    Prompt.inputAfterStack (s := {l.initial with external := t.m}) h.memory.input h.memory.stdio.staticIn footprint apart buffer,
    taskEntry_of_kept footprint h.memory.task, ?_⟩
  · intro ptr bs eq
    cases eq
    exact ⟨args.text, by cases t.site <;> decide, guideSiteCString persistent.rodata _,
      PieceSrcAway.of_rodata persistent (by cases t.site <;> decide +kernel),
      by cases t.site <;> decide +kernel⟩
  · exact (congrArg Prod.fst args.saved.2.2.2.2.2.2).trans h.fs
  · rw [pipeSpent_eq_of_highWrites p.window.injective footprint high]
    exact guideBudget h

end ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
