import ProvableZdr.Gate.Proof.Sub.SealSite.ChildGateRun

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack

/-- The same list as the public gate-child claim, expressed below the machine induction. -/
def sites : List SyscallSites.Site :=
  [.dup2, .setresgid, .setresuid, .prlimit64, .execve, .write, .pause, .exitGroup, .stopPause]

theorem armIssue {s : KernelState} {tid p j i mid} (held : Holds rules tid p (.setup j) s)
    (owner : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some owner)
    (image : VM.CodeInSpace Img.image s.external owner.task.space)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (facts : PreExecRunFacts s tid p)
    (row : ∃ r ∈ armRows, r.1 = s.RIP.toNat) (issued : Attempt.run P s owner i = .syscall mid) :
    AtSite s i .dup2 := by
  have setup (pc : s.RIP = 0x400190) := facts.syscallSetup _ List.mem_cons_self (congrArg BitVec.toNat pc)
  by_cases pc : s.RIP = 0x400190
  · exact dupSite owner image ready (setup pc) (facts.dupNumber pc) (congrArg BitVec.toNat pc)
  · obtain ⟨u,ph,step,_,_,_,_,live⟩ := fork_dup_run_position_live held owner user image i ready
      (fun atIssue => ⟨setup atIssue, facts.dupNumber atIssue⟩)
      facts.flagWrite facts.dupPush facts.dupFailure row
    exact (issue_not_live owner user issued step (live pc)).elim

/-- A syscall issued inside a wrapper occurs at its SYSCALL, including when the wrapper's
ordinary register loads and RET use the same saved child continuation. -/
theorem wrapperIssue {s : KernelState} {tid p j i mid} (svc : ChildService)
    (held : Holds rules tid p (svc.region.phase j) s)
    (owner : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some owner)
    (image : VM.CodeInSpace Img.image s.external owner.task.space)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (facts : PreExecRunFacts s tid p)
    (inside : s.RIP.toNat ∈ svc.wrapper.pcs) (issued : Attempt.run P s owner i = .syscall mid) :
    AtSite s i (serviceSite svc) := by
  rcases wrapper_line_coverage svc svc.listed _ inside with issue | ret | ordinary
  · exact serviceAt svc owner image ready
      (facts.syscallSetup _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨svc,svc.listed,rfl⟩)) issue)
      (facts.serviceNumbers svc) issue
  · obtain ⟨u,step,after,_⟩ := service_ret_step svc held (fun _ => facts.reporterReturn)
      owner user image i ready ret
    exact (issue_not_ready owner user issued step after).elim
  · cases found : wrapperLine? s.RIP.toNat with
    | none => rw [found] at ordinary; cases ordinary
    | some site =>
      have same : site.svc = svc := Option.some.inj (by simpa only [found,Option.map_some] using ordinary)
      subst svc
      obtain ⟨u,step,after,_⟩ := wrapper_line_step site held owner user image i ready rfl (fun _ => facts.reporterFd)
      exact (issue_not_ready owner user issued step after).elim

theorem issueAt {s : KernelState} {tid p ph i mid} (phase : PreExecPhase ph) (held : Holds rules tid p ph s)
    (owner : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some owner)
    (image : VM.CodeInSpace Img.image s.external owner.task.space)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (facts : PreExecRunFacts s tid p)
    (small : p.statusFd < 8) (issued : Attempt.run P s owner i = .syscall mid) :
    ∃ site ∈ sites, AtSite s i site := by
  have member (svc : ChildService) : serviceSite svc ∈ sites := by cases svc <;> decide
  cases phase with
  | setup j =>
    rcases held.1.1 _ (resume_live owner) with ⟨_,row,mem,hit,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
    · exact ⟨.dup2, by decide, armIssue held owner user image ready facts ⟨row,mem,hit⟩ issued⟩
    · cases bad
    · have eq : j = 3 := Fin.ext stage
      subst j
      rcases region with ⟨_,body⟩ | ⟨w,mem,_,_,_,⟨_,atPc⟩ | ⟨bad,_⟩⟩
      · obtain ⟨u,ph,step,after,_⟩ := post_body_run_position held owner user image i ready body facts.post
        exact (issue_not_ready owner user issued step after).elim
      · obtain ⟨svc,side,rfl⟩ := wrapper_service .post mem
        have old : Holds rules tid p (svc.region.phase (3 : Fin 4)) s := by rw [side]; exact held
        exact ⟨_,member svc,wrapperIssue svc old owner user image ready facts atPc issued⟩
      · cases bad
  | reporter j =>
    rcases held.1.1.1 _ (resume_live owner) with ⟨_,body⟩ | ⟨w,mem,_,_,_,⟨_,atPc⟩ | ⟨bad,_⟩⟩
    · obtain ⟨u,step,after,_⟩ := reporter_body_run held facts.reporterFd facts.markerArgs facts.markerByte
        small owner user image i ready body facts.reporter
      exact (issue_not_ready owner user issued step after).elim
    · obtain ⟨svc,side,rfl⟩ := wrapper_service .reporter mem
      have old : Holds rules tid p (svc.region.phase j) s := by rw [side]; exact held
      exact ⟨_,member svc,wrapperIssue svc old owner user image ready facts atPc issued⟩
    · cases bad

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
