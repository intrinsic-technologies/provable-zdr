import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxRows
import ProvableZdr.Gate.Proof.Machine.Extra.CallWriteBounds

/-! # Kernel write bounds at the saved RBX word

Every live span of the saved word includes the phase CALL in its caller chain.
Consequently a kernel-write bound that protects the word while the phase
frame is live applies to pending calls and blocked waits on these spans.
-/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept

private theorem rbxSpansHavePhase :
    phaseRbxSlot.live.all (fun p => p.chain.contains 0x400020) = true := by decide +kernel

theorem rbxSlot_phaseLive {h ctx p} (mem : p ∈ phaseRbxSlot.live) (on : onSpan h ctx p) :
    Extra.PhaseFrameLive h := by
  have inSpan : 0x400020 ∈ p.chain := List.contains_iff_mem.mp
    (List.all_eq_true.mp rbxSpansHavePhase _ mem)
  obtain ⟨f, live, pc⟩ := List.mem_map.mp (on.2.2.subset inSpan)
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin live
  change f.edge.before.RIP.toNat = 0x400020 at pc
  rw [pc, show gateCallLength 0x400020 = some 5 from by decide +kernel] at len
  have rip : f.edge.before.RIP = 0x400020 := BitVec.eq_of_toNat_eq pc
  exact ⟨f, live, by rw [CallFrame.continuation, rip, Option.some.inj len.symm]; rfl⟩

private theorem narrowRange {P Q : Nat → Prop} (sub : ∀ a, Q a → P a) {base n : Nat}
    (bound : ∀ i < n, ¬ P (base + i)) : ∀ i < n, ¬ Q (base + i) :=
  fun i lt hit => bound i lt (sub _ hit)

private theorem narrowNsm {P Q : Nat → Prop} (sub : ∀ a, Q a → P a) {k ptr}
    (bound : PrefixTransfers.NsmWriteDisjoint P k ptr) : PrefixTransfers.NsmWriteDisjoint Q k ptr :=
  ⟨fun i lt => ⟨(bound.1 i lt).1, fun hit => (bound.1 i lt).2 (sub _ hit)⟩,
   fun sp found => narrowRange sub (bound.2 sp found)⟩

private theorem narrowCall {P Q : Nat → Prop} (sub : ∀ a, Q a → P a) {k nr args}
    (bound : AvoidRel.SyscallWriteDisjoint P k nr args) : AvoidRel.SyscallWriteDisjoint Q k nr args := by
  unfold AvoidRel.SyscallWriteDisjoint at bound ⊢
  revert bound
  split <;> intro old
  all_goals first
    | exact old
    | exact narrowNsm sub old
    | exact narrowRange sub old
    | exact ⟨old.1, narrowRange sub old.2⟩
    | exact fun allQ => old (fun a => sub a (allQ a))
    | exact ⟨old.1.imp_right (narrowRange sub), old.2.imp_right (narrowRange sub)⟩
    | exact old.imp_right (Or.imp_right (narrowRange sub))

private theorem narrowBuffers {P Q : Nat → Prop} (sub : ∀ a, Q a → P a) {bs}
    (bound : PrefixTransfers.BuffersAvoid P bs) : PrefixTransfers.BuffersAvoid Q bs :=
  fun b mem k lt => narrowRange sub (bound b mem k lt)

private theorem narrowWait {P Q : Nat → Prop} (sub : ∀ a, Q a → P a) {tid wait}
    (bound : PrefixResume.WaitWriteDisjoint P tid wait) : PrefixResume.WaitWriteDisjoint Q tid wait := by
  rcases bound with peer | old
  · exact .inl peer
  right
  cases wait with
  | pipeRead _ _ _ => exact ⟨old.1, narrowRange sub old.2⟩
  | pipeReadv _ _ _ => exact narrowBuffers sub old
  | child _ _ _ => exact ⟨old.1.imp_right (narrowRange sub), old.2.imp_right (narrowRange sub)⟩
  | sleep st =>
    cases rem : st.remainder <;> simp only [rem] at old ⊢
    exact old.imp_right (narrowRange sub)
  | socket sock =>
    cases sock with
    | vsock op => cases op <;> first | exact old | exact narrowBuffers sub old
  | _ => exact old

/-- A bound for all protected bytes restricts to the row once the phase CALL
is on its stack. The source of each bound may use the actual pending or blocked entry. -/
theorem rbxSlot_kernel_of_cover {h} {s : KernelState} {P : Nat → Prop}
    (cover : Extra.PhaseFrameLive h → ∀ a, phaseRbxSlot.Q a → P a)
    (pending : ∀ call : KernelData.PendingSyscall s.external pid1,
      AvoidRel.SyscallWriteDisjoint P s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context))
    (blocked : ∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      PrefixResume.WaitWriteDisjoint P pid1 wait)
    {p} (mem : p ∈ phaseRbxSlot.live) :
    (∀ call : KernelData.PendingSyscall s.external pid1, onSpan h (Pid1Prov.savedIssueContext call.entry) p →
      AvoidRel.SyscallWriteDisjoint phaseRbxSlot.Q s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context)) ∧
    (∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      onSpan h (Pid1Prov.savedIssueContext entry) p → PrefixResume.WaitWriteDisjoint phaseRbxSlot.Q pid1 wait) :=
  ⟨fun call on => narrowCall (cover (rbxSlot_phaseLive mem on)) (pending call),
   fun task entry wait found phase on =>
     narrowWait (cover (rbxSlot_phaseLive mem on)) (blocked task entry wait found phase)⟩

end ProvableZdr.Gate.Proof.Sub.MTruncate
