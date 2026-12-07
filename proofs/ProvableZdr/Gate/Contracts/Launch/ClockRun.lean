import ProvableZdr.Gate.ClockBranch
import ProvableZdr.Gate.Proof.Invariant
import LinuxUserProofs.Step.Effect

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86.Helpers X86Proofs

private theorem branch_bytes (i : Fin 9) : ∀ x ∈ codeRange (clockJump i) (clockBytes i), x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
    ((clockJump i).toNat - 0x400000) 6
  · revert i; decide +kernel
  · decide +kernel
  · revert i; decide +kernel
  · revert i; decide +kernel

/-- At each of the nine pre-fork error branches the actual LinuxUser run
decision either takes the failure edge or falls through by six bytes according
to the live flags. Neither successor emits a kernel event. -/
theorem clock_jump_registers {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (j : Fin 9) (pc : s.RIP = clockJump j) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.external = s.external ∧
      u.RIP = (if condHolds (clockCC j) (StatusFlags.ofRFLAGS s.RFLAGS)
        then 0x40398d else clockJump j + 6) ∧
      (u.regValue .rbx).toNat = 0x44e040 ∧ (u.regValue .rsp).toNat = Control.phaseSP ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ VM.SyscallSetup u := by
  have range : ∀ j : Fin 9, 0x400000 ≤ (clockJump j).toNat ∧ (clockJump j).toNat < 0x407000 ∧
      (clockJump j).toNat ∉ ReleasePC.repeatString := by decide +kernel
  have facts := range j
  rw [← pc] at facts
  let m := inv.endpoint.refined.machine
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active facts.1 facts.2.1).ready facts.2.2 i
  have code := m.fetch active (branch_bytes j)
  obtain ⟨bytes, target⟩ := clock_jump_encodings j
  have free : ∀ j : Fin 9, refusalFree (clockBytes j) = true := by decide +kernel
  have low : ∀ j : Fin 9, (clockJump j).toNat + (clockBytes j).length ≤ LinuxUserProofs.Memory.userLimit := by decide +kernel
  have notRefused := refusal_of_codeAt s (clockBytes j) (free j) (by rw [pc]; exact fun k hk => (code _ (mem_codeRange _ _ k hk)).2) (by rw [pc]; exact low j)
  rw [bytes] at code
  letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  have targetBound : (branchTarget (clockJump j) 6 ((clockDisp j).signExtend 64)).toNat < memoryLimit KernelData := by
    rw [target]
    decide +kernel
  obtain ⟨u, ran, readyAfter, holds, kernel⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (jcc_rel32_effect_step (σ := KernelData) (clockJump j) (clockCC j) (clockDisp j))
    (jcc_rel32_effect_exact (σ := KernelData) (clockJump j) (clockCC j) (clockDisp j))
    code ⟨pc, fun _ => targetBound⟩ notRefused
  have region : ∀ i : Fin 9, 0x4036d3 ≤ (clockJump i).toNat ∧ (clockJump i).toNat ≤ 0x403761 := by
    decide +kernel
  have atClock := region j
  rw [← pc] at atClock
  obtain ⟨base, stack⟩ := m.dispatcher.clockRegisters
    (Control.activeContext active.1 active.2) (.inl atClock)
  have baseKept : u.regValue .rbx = s.regValue .rbx :=
    holds.agrees.agree (.reg 3) (by simp [jccEffect]) rfl
  have stackKept : u.regValue .rsp = s.regValue .rsp :=
    holds.agrees.agree (.reg 4) (by simp [jccEffect]) rfl
  exact ⟨u, ran, kernel, by simpa [jccEffect, branchEffect, target, attemptState] using holds.rip,
    (congrArg BitVec.toNat baseKept).trans base, (congrArg BitVec.toNat stackKept).trans stack, readyAfter,
    (congrArg (·.IA32_LSTAR) holds.agrees.rest).trans (m.syscall active).lstar,
    (congrArg (·.IA32_EFER.SCE) holds.agrees.rest).trans (m.syscall active).sce⟩

theorem clock_jump_frame {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (j : Fin 9) (pc : s.RIP = clockJump j) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.external = s.external ∧
      u.RIP = (if condHolds (clockCC j) (StatusFlags.ofRFLAGS s.RFLAGS)
        then 0x40398d else clockJump j + 6) := by
  obtain ⟨u, run, kernel, rip, _⟩ := clock_jump_registers inv active j pc i
  exact ⟨u, run, kernel, rip⟩

end ProvableZdr.Gate.Proof
