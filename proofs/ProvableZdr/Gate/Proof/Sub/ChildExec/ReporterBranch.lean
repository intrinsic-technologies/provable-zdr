import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterRunFrame

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86.Helpers X86Proofs
open Extra.ChildTrack Census

/-- The child compares the full write return to one before choosing between
the exit and pause loops. -/
theorem reporterCompare {s u : KernelState} {tid p i es}
    (frame : ReporterStep.Frame s tid p) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP = 0x405dd2) (step : Engine.step P s (.run i) = .next u es) :
    u.RIP = 0x405dd6 ∧ (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax == 1) := by
  obtain ⟨_,run,_,holds,_⟩ := census_run F4011a0P19.row405dd2 ref (user_execution_lookup ref)
    (frame.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (frame.cpu.ready ref i) pc (by exact pc)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  refine ⟨holds.rip.trans rfl,?_⟩
  have flags := holds.flags.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - 1 == 0) at flags
  rw [flags]
  by_cases one : s.regValue .rax = 1
  · simp [one]
  · have nonzero : s.regValue .rax - 1 ≠ 0 := fun z => one (by bv_omega)
    rw [beq_eq_false_iff_ne.mpr nonzero,beq_eq_false_iff_ne.mpr one]

theorem reporterBranch {s u : KernelState} {tid p i es}
    (frame : ReporterStep.Frame s tid p) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP = 0x405dd6) (step : Engine.step P s (.run i) = .next u es) :
    u.RIP = if (StatusFlags.ofRFLAGS s.RFLAGS).ZF then 0x405dd8 else 0x405df0 := by
  obtain ⟨_,run,_,_,_,rip⟩ := region_jump (.jcc8 5 0x18) ref (user_execution_lookup ref)
    (frame.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (frame.cpu.ready ref i) pc (by decide +kernel)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  rw [rip]
  change (if !(StatusFlags.ofRFLAGS s.RFLAGS).ZF then _ else _) = _
  cases (StatusFlags.ofRFLAGS s.RFLAGS).ZF <;> rfl

end ProvableZdr.Gate.Proof.Sub.ChildExec
