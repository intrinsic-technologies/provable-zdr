import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkCall
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkJump
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkIssue
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkReturn
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkWrapper

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs Extra Extra.ChildTrack

private theorem service_ret_text (svc : ChildService) :
    ∀ x ∈ codeRange (BitVec.ofNat 64 (svc.wrapper.sys + 2)) [0xc3], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) (svc.wrapper.sys + 2 - 0x400000) 1
  all_goals cases svc <;> decide +kernel

/-- One child run edge anywhere in the post-dup body or one of its
wrappers, including the CONFIG reads and the SYSCALL that saves RDI. -/
theorem post_run {s u : KernelState} {tid p i es} (old : PathState s tid) (mi : MachineInv s)
    (row : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (region : InRegion s tid postPcs postWrappers (live s))
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  have repr : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (Nat.mod_eq_of_lt s.RIP.isLt)
  rcases region with ⟨_,atBody⟩ | ⟨w,wm,ret,member,word,⟨_,pos⟩ | ⟨bad,_⟩⟩
  · have cover := post_body_coverage _ atBody
    change (postBody? s.RIP.toNat).isSome = true ∨ (postCall? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true ∨
      (postJump? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true at cover
    rw [repr] at cover
    rcases cover with plain | call | branch
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp plain
      exact body found old mi row ref rfl step
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp call
      exact post_call found old mi ref rfl step
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp branch
      exact post_jump found old ref rfl step
  · obtain ⟨svc,kind,atW⟩ := wrapper_service .post wm
    rw [← atW] at pos
    change s.RIP.toNat ∈ svc.wrapper.pcs at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with atIssue | atRet | line
    · have listed : svc.wrapper.sys ∈ setupSysPcs := by cases svc <;> first | decide +kernel | contradiction
      exact issue old ref (atIssue ▸ listed) step
    · let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
      have pc : s.RIP = addr := BitVec.toNat_inj.mp (atRet.trans (by cases svc <;> rfl))
      exact wrapper_ret old ref pc (by cases svc <;> decide +kernel) (service_ret_text svc) step
    · obtain ⟨site,found,_⟩ := Option.map_eq_some_iff.mp line
      exact wrapper_line found old ref rfl step
  · cases bad

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
