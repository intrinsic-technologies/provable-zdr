import ProvableZdr.Gate.Proof.Machine.Extra.ChildServiceRun

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

def credentialService : Syscalls.Setresid.Kind → ChildService
  | .user => .uid
  | .group => .gid

/-- The measured C3 reads the supplied physical return word and advances
RSP. Every recorded post-dup continuation is a valid user address. -/
theorem post_ret_exact {s : KernelState} {tid ret} (svc : ChildService) (member : ret ∈ postPcs)
    (word : taskBytes s tid (stackPtr s).toNat (leBytes 8 ret))
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP.toNat = svc.wrapper.sys + 2) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP.toNat = ret ∧ stackPtr u = stackPtr s + 8 := by
  let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
  let dst := BitVec.ofNat 64 (ret)
  have small : ∀ a ∈ postPcs, a < LinuxUserProofs.Memory.userLimit := by decide +kernel
  have low := small _ member
  have repr : dst.toNat = ret := Nat.mod_eq_of_lt (by unfold LinuxUserProofs.Memory.userLimit at low; omega)
  have exactAddr : addr.toNat = svc.wrapper.sys + 2 := by cases svc <;> rfl
  have hit := BitVec.toNat_inj.mp (pc.trans exactAddr.symm)
  obtain ⟨read,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) dst (by decide) ref.selected
    (by rw [repr]; exact word)
  have img := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have text : ∀ x ∈ codeRange addr [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) (addr.toNat - 0x400000) 1
    all_goals cases svc <;> decide +kernel
  obtain ⟨u,run,rip,_,_,sp,_⟩ := gate_ret_frame ref i user ready hit (fun x hx => img x (text x hx))
    (by cases svc <;> decide +kernel) read saved (repr ▸ low)
  exact ⟨u,run,(congrArg BitVec.toNat rip).trans repr,sp⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
