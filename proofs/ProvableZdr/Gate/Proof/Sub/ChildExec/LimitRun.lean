import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWrapper

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath

private theorem post_rows {s u tid p i es} (path : PathState s tid) (facts : PreExecRunFacts s tid p)
    (ref : KernelData.UserExecution s.external tid) (held : Holds rules tid p (.setup 3) s)
    (region : InRegion s tid postPcs postWrappers (live s)) (old : Rows s tid)
    (step : Engine.step P s (.run i) = .next u es) : Rows u tid := by
  rcases region with ⟨_,body⟩ | ⟨w,member,_,_,_,⟨_,pos⟩ | ⟨bad,_⟩⟩
  · have table := post_body_coverage _ body
    change (postBody? s.RIP.toNat).isSome = true ∨ (postCall? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true ∨
      (postJump? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true at table
    rw [show BitVec.ofNat 64 s.RIP.toNat = s.RIP by simp] at table
    rcases table with body | call | jump
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp body
      exact body_rows path held ref old rfl found step
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp call
      exact call_rows path ref step facts old found
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp jump
      exact jump_rows path ref step found
  · obtain ⟨svc,post,eq⟩ := wrapper_service .post member
    rw [←eq] at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with sys | ret | line
    · exact issue_rows (j := 3) svc (by rw [post]; exact held) path ref facts old sys step
    · exact ret_rows path ref step svc ret
    · obtain ⟨site,found,_⟩ := Option.map_eq_some_iff.mp line
      exact wrapper_rows path ref old rfl found step
  · cases bad

/-- From the fork arm to exec, each accepted child CPU step carries the prepared limit arguments and memory. -/
theorem self_run_rows {s u tid p j i es} (frame : SetupFrame s tid p)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (old : Rows s tid)
    (step : Engine.step P s (.run i) = .next u es) : Rows u tid := by
  obtain ⟨base,word⟩ := frame.session _ (resume_live ref)
  have facts := frame.path.setup_run_facts held ref base word frame.saved.dupNumber frame.saved.serviceNumbers
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,mem,pc,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
  · exact arm_rows frame.path ref step held facts ⟨row,mem,pc⟩
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    exact post_rows frame.path facts ref held region old step

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
