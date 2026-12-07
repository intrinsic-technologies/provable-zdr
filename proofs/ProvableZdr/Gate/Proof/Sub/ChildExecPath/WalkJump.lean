import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionJump
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Extra Extra.ChildTrack CallSetup

private theorem jump_control {s u : KernelState} {tid i es} {addr : BitVec 64} (f : JumpForm)
    (ref : KernelData.UserExecution s.external tid) (image : CodeIn Img.code s)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = addr) (checked : f.check addr = true) :
    VM.SyscallSetup u := by
  obtain ⟨bytes,chunk,bounds,place,_,free,short,target,_,_⟩ := of_decide_eq_true (show decide _ = true from checked)
  have text := Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
    _ _ bytes chunk bounds place
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have finish {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect}
      (model : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange addr f.bytes) eff)
      (guard : pre (attemptState s i.bits)) :=
    ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildForkControl ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_effect)
      ref image ready setup step pc text free short model guard).1
  cases f with
  | jmp8 d => exact finish (jmp_rel8_effect_step_data addr d target) pc
  | jmp32 d => exact finish (jmp_rel32_effect_step_data addr d target) pc
  | jcc8 cc d => exact finish (jcc_rel8_effect_step addr cc d) ⟨pc,fun _ => target⟩
  | jcc32 cc d => exact finish (jcc_rel32_effect_step addr cc d) ⟨pc,fun _ => target⟩

def outerNonload (pc : Nat) : Prop := 0x401000 ≤ pc ∧ pc ∉ configUses ∧ pc ∉ pathUses ∧ limitInactive pc ∧ argsInactive pc

theorem jump {s u : KernelState} {tid i es} {addr : BitVec 64} (f : JumpForm) (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr) (checked : f.check addr = true)
    (outer : 0x401000 ≤ addr.toNat)
    (sites : ∀ taken : Bool, outerNonload ((if taken then f.target addr else BitVec.add addr (BitVec.ofNat 64 f.length)) : BitVec 64).toNat)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  have hit := TaskAt.lookup ref.toTaskAt
  have image := (old.storage.memory _ hit).1
  have ready := old.cpu.ready ref i
  obtain ⟨v,run,next,same,keep,rip⟩ := region_jump f ref (user_execution_lookup ref) image i ready pc checked
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have target : outerNonload u.RIP.toNat := by rw [rip]; exact sites (jumpTaken s f)
  have code := VM.codeIn_of_space ref.selected hit rfl image
  have control := jump_control f ref code ready (old.cpu.cpu _ hit).2 step pc checked
  have nextRef : KernelData.UserExecution u.external tid := same ▸ ref
  refine ⟨old.storage.same same,ChildProcessor.ordinary ref (back := s.external.backing) same (i := i) next control,
    ?_,ResumeRegs.of_live ⟨fun h => (target.2.1 h).elim,fun h => (target.2.2.1 h).elim⟩ nextRef,
    LimitRegs.of_live (.inactive rfl target.2.2.2.1) nextRef,ArgRows.of_live (.inactive target.2.2.2.2) nextRef⟩
  intro r shown
  cases Option.some.inj ((resume_live nextRef).symm.trans shown)
  have sp := old.stack_at ref
  rw [pc,setupSp,ite_eq_right (Nat.not_lt.mpr outer)] at sp
  exact ⟨by change stackPtr u = setupSp u.RIP.toNat; rw [setupSp,ite_eq_right (Nat.not_lt.mpr target.1)]; exact (keep 4).trans sp,
    fun h => (Nat.not_lt.mpr target.1 h).elim⟩

theorem post_jump {s u : KernelState} {tid i es addr site} (found : postJump? addr = some site)
    (old : PathState s tid) (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  apply jump site.form old ref pc site.checked _ _ step
  · unfold postJump? at found
    split at found <;> cases found <;> decide +kernel
  · intro taken
    unfold postJump? at found
    split at found <;> cases found <;> cases taken <;> unfold outerNonload <;> decide +kernel

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
