import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionIssue

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

theorem reporter_return_of_body {s u : KernelState} {tid} (ref : KernelData.UserExecution s.external tid)
    (same : u.external = s.external) (family : WrapperRegion) (body : u.RIP.toNat ∈ family.body) :
    ReporterReturn u tid := by
  intro r hr w wm atWrapper
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  rcases atWrapper with mem | ⟨bad,_⟩
  · have outside : ∀ a ∈ family.body, ∀ w ∈ failWrappers, a ∉ w.pcs := by cases family <;> decide +kernel
    exact (outside _ body w wm mem).elim
  · cases bad

/-- Every live instruction in the four setup wrappers and the three reporter
wrappers. The pending branch uses the kernel's real entry and the RET branch
reads the continuation through the executing child's address space. -/
theorem service_run {s : KernelState} {tid p j} (svc : ChildService)
    (held : Holds rules tid p (svc.region.phase j) s) (numbers : ServiceNumbers s tid)
    (fd : ReporterFd s tid p) (caller : ReporterReturn s tid)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (inside : s.RIP.toNat ∈ svc.wrapper.pcs)
    (setup : s.RIP.toNat = svc.wrapper.sys → VM.SyscallSetup s) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ Changes tid (svc.region.phase j) ⟨s,.run i,u,[]⟩ (svc.region.phase j) ∧
      Holds rules tid p (svc.region.phase j) u ∧ ServiceNumbers u tid ∧ ReporterFd u tid p ∧ ReporterReturn u tid ∧
      (svc = .write → ReporterWriteFrame s u tid) ∧ (s.RIP.toNat = svc.wrapper.sys + 2 → svc.region = .reporter →
        u.RIP.toNat = reporterContinuation svc.wrapper) := by
  have stays (u : KernelState) : Changes tid (svc.region.phase j) ⟨s,.run i,u,[]⟩ (svc.region.phase j) := by
    cases side : svc.region
    · exact Or.inl rfl
    · rfl
  rcases wrapper_line_coverage svc svc.listed _ inside with issue | ret | ordinary
  · obtain ⟨run,target,nr,fd,word,args,_⟩ := service_issue svc held numbers fd caller ref image i ready (setup issue) issue
    exact ⟨_,run,stays _,target,nr,fd,word,fun _ => args,fun bad => by omega⟩
  · obtain ⟨u,run,_,same,_,member,target,nr,fd,saved,args⟩ := service_ret_step svc held (fun _ => caller) ref user image i ready ret
    exact ⟨u,run,stays _,target,nr,fd,reporter_return_of_body ref same svc.region member,fun _ => args,fun _ => saved⟩
  · cases found : wrapperLine? s.RIP.toNat with
    | none => rw [found] at ordinary; cases ordinary
    | some site =>
      have same : site.svc = svc := Option.some.inj (by simpa only [found,Option.map_some] using ordinary)
      subst svc
      obtain ⟨u,run,_,next,frame,eff,keep,target,nr,fd⟩ := wrapper_line_step site held ref user image i ready rfl (fun _ => fd)
      refine ⟨u,run,stays _,target,nr,fd,reporter_return_at_wrapper_line site ref caller rfl next frame i eff,?_,?_⟩
      · intro write r hr
        cases Option.some.inj ((live_frame ref frame).symm.trans hr)
        exact ⟨keep write 7 (by decide),keep write 6 (by decide),keep write 2 (by decide)⟩
      · intro atRet
        have noRet : ∀ k ∈ childServices, (wrapperLine? (k.wrapper.sys + 2)).isNone = true := by decide +kernel
        have absent := noRet _ site.svc.listed
        rw [← atRet,found] at absent
        cases absent

end ProvableZdr.Gate.Proof.Extra.ChildTrack
