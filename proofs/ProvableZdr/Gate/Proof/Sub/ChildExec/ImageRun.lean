import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageWrapper

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath

private theorem post_position {s u tid p i es xs} (path : PathState s tid) (facts : PreExecRunFacts s tid p)
    (ref : KernelData.UserExecution s.external tid) (held : Holds rules tid p (.setup 3) s)
    (region : InRegion s tid postPcs postWrappers (live s)) (old : Positions s tid xs)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  rcases region with ⟨_,body⟩ | ⟨w,member,_,_,_,⟨_,pos⟩ | ⟨bad,_⟩⟩
  · have table := post_body_coverage _ body
    change (postBody? s.RIP.toNat).isSome = true ∨ (postCall? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true ∨
      (postJump? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true at table
    rw [show BitVec.ofNat 64 s.RIP.toNat = s.RIP by simp] at table
    rcases table with body | call | jump
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp body
      exact body_position path held ref old rfl found step
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp call
      exact call_position path ref facts old found step
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp jump
      exact jump_position path ref old found step
  · obtain ⟨svc,post,eq⟩ := wrapper_service .post member
    rw [←eq] at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with sys | ret | line
    · exact issue_position svc post held path ref facts old sys step
    · exact ret_position svc post path ref old ret step
    · obtain ⟨site,found,which⟩ := Option.map_eq_some_iff.mp line
      exact wrapper_position path ref old rfl found (which ▸ post) step
  · cases bad

/-- Every accepted child CPU step preserves the reply history required at its next instruction. -/
theorem self_run_position {s u tid p j i es xs} (frame : SetupFrame s tid p)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (old : Positions s tid xs)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  obtain ⟨base,word⟩ := frame.session _ (resume_live ref)
  have facts := frame.path.setup_run_facts held ref base word frame.saved.dupNumber frame.saved.serviceNumbers
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,mem,pc,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
  · exact arm_position frame.path ref held facts old ⟨row,mem,pc⟩ step
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    exact post_position frame.path facts ref held region old step

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
