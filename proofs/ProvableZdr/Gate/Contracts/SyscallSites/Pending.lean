import ProvableZdr.Gate.Contracts.SyscallSites.Registers
import X86Proofs.Lift.Generated.Footprints.Mov
import LinuxUserProofs.Instructions.Syscall

namespace ProvableZdr.Gate.Proof.SyscallSites
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs

private theorem syscall_code (site : Site) :
    ∀ x ∈ codeRange (BitVec.ofNat 64 site.row.syscall) [0x0f,0x05], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
    (by simp [Img.sections]) (site.row.syscall - 0x400000) 2
  all_goals cases site <;> decide +kernel

/-- At a measured SYSCALL, the actual entry on PID 1 saves the observed
32-bit syscall number and the six full-width Linux argument registers. -/
theorem pending_entry (site : Site) {h s} (machine : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = BitVec.ofNat 64 site.row.syscall) (i : StepInputs) :
    ∃ u, ∃ (t : Task) (entry : SyscallEntry), Engine.step P s (.run i) = .next u [] ∧
      u.external.current = some pid1 ∧ u.external.task? pid1 = some t ∧ t.phase = .syscall entry ∧
      Engine.syscallNumber entry.context = Engine.syscallNumber (Machine.ThreadContext.capture s) ∧
      Engine.syscallArguments entry.context = Engine.syscallArguments (Machine.ThreadContext.capture s) := by
  obtain ⟨caller,_,_⟩ := machine.user active
  have user := caller.user
  have phase : caller.task.phase = .user := by
    change caller.task.phase.isUser = true at user
    cases phase : caller.task.phase <;> simp [phase, Task.Phase.isUser] at user ⊢
  have setup := machine.syscall active
  have ready := (machine.gateAt active (pc ▸ by cases site <;> decide)
    (pc ▸ by cases site <;> decide)).ready (pc ▸ by cases site <;> decide)
  have code := (machine.code active).mono (syscall_code site)
  rw [← pc] at code
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have run := Syscall.engineStep_syscall s pid1 caller.task i caller.selected (Option.some_get caller.present).symm
    phase caller.spacePresent (ready i) setup.lstar setup.sce bytes low
  let entry := Syscall.entryOf (attemptState s i.bits)
  let saved := {caller.task with phase := Task.Phase.syscall entry}
  refine ⟨_,saved,entry,run,caller.selected,?_,rfl,?_,?_⟩
  · change (s.external.setTask pid1 saved).task? pid1 = some saved
    simp [task?_setTask]
  · change (((Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))).get .rax).setWidth 32).setWidth 64 = _
    rw [Syscall.afterSyscall_rax]
    rfl
  · have gpr (n : Fin 16) (rcx : n.val ≠ 1) (r11 : n.val ≠ 11) :
        (Syscall.afterSyscall (attemptState s i.bits)).GPR[n.val] = s.GPR[n.val] := by
      rw [Syscall.afterSyscall_gpr,Vector.getElem_set_ne _ _ (by omega),Vector.getElem_set_ne _ _ (by omega)]
    change LinuxUser.Syscalls.RawArguments.mk _ _ _ _ _ _ = LinuxUser.Syscalls.RawArguments.mk _ _ _ _ _ _
    congr 1
    all_goals first
      | exact gpr 7 (by decide) (by decide)
      | exact gpr 6 (by decide) (by decide)
      | exact gpr 2 (by decide) (by decide)
      | exact gpr 10 (by decide) (by decide)
      | exact gpr 8 (by decide) (by decide)
      | exact gpr 9 (by decide) (by decide)

end ProvableZdr.Gate.Proof.SyscallSites
