import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import LinuxUserProofs.Instructions.Syscall

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- At a measured 0F 05, the joint machine records the original stack
pointer and the two-byte fallthrough PC in the pending task. Entering the
kernel preserves every previously observed PID-1 return slot. -/
theorem syscall_saves_stack_rax {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (range : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000)
    (single : s.RIP.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange s.RIP [0x0f,0x05], x ∈ Img.code)
    (run : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.current = some pid1 ∧ u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      entry.context.get .rsp = stackPtr s ∧ entry.context.get .rax = s.regValue .rax ∧
      entry.returnPoint.rip = BitVec.add s.RIP 2 ∧
      (∀ f, SlotSaved s f → SlotSaved u f) := by
  obtain ⟨ref,_,_⟩ := m.user active
  have task := TaskAt.lookup ref.toTaskAt
  have user (phase : Task.Phase) (yes : phase.isUser = true) : phase = .user := by
    cases phase <;> first | rfl | contradiction
  have ⟨bytes,bound⟩ := codeAt_of_codeIn (m.fetch active text) (by decide) (by decide)
  have setup := m.syscall active
  have ran := Syscall.engineStep_syscall s pid1 ref.task i active.1 task (user _ ref.user) ref.spacePresent
    ((m.gateAt active range.1 range.2).ready single i) setup.lstar setup.sce bytes bound
  obtain ⟨rfl,_⟩ := Step.Result.next.inj (run.symm.trans ran)
  let entry := Syscall.entryOf (attemptState s i.bits)
  have after : (Syscall.pending s pid1 ref.task i.bits).external.task? pid1 =
      some {ref.task with phase := .syscall entry} := by
    simp [Syscall.pending,entry,Syscall.entryOf,task?_setTask]
  refine ⟨_,entry,active.1,after,rfl,?_,Syscall.afterSyscall_rax (attemptState s i.bits),?_,?_⟩
  · change (Syscall.afterSyscall (attemptState s i.bits)).GPR[_] = s.GPR[_]
    rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_ne _ _ (by decide)]
    rfl
  · change (Syscall.entryOf (attemptState s i.bits)).returnPoint.rip = _
    rw [Syscall.entryOf_returnPoint]
    rfl
  · intro f old j hj
    have value := old j hj
    unfold Control.gateByte at value ⊢
    simp only [task,after,bind,Option.bind] at value ⊢
    exact value

end ProvableZdr.Gate.Proof.CallSetup
