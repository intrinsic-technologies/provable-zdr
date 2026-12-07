import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.LimitPid
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs Census
open Extra Extra.ChildTrack Sub.ChildExecPath CallSetup

private abbrev pcs := privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
  ProvableZdr.Gate.Proof.Extra.ChildTrack.pidZeroPcs

def HoldsPid (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r → r.pc ∈ pcs → r.ctx.get .rdi = 0

private theorem service {s u : KernelState} {tid p j es} (svc : ChildService)
    (held : Holds rules tid p (svc.region.phase j) s) (old : HoldsPid s tid)
    (ref : KernelData.UserExecution s.external tid) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (inside : s.RIP.toNat ∈ svc.wrapper.pcs)
    (facts : PreExecRunFacts s tid p) (step : Engine.step P s (.run i) = .next u es) : HoldsPid u tid := by
  rcases wrapper_line_coverage svc svc.listed _ inside with issue | ret | line
  · have setup := facts.syscallSetup _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨svc,svc.listed,rfl⟩)) issue
    obtain ⟨run,_,_,_,_,_,registers⟩ := service_issue svc held facts.serviceNumbers
      facts.reporterFd facts.reporterReturn ref image i ready setup issue
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    let en := Syscall.entryOf (attemptState s i.bits)
    let next := Syscall.pending s tid ref.task i.bits
    have row : next.external.task? tid = some {ref.task with phase := .syscall en} := by
      simp [next,en,Syscall.pending,Syscall.entryOf,task?_setTask]
    have saved : taskResume? next tid = some ⟨true,en.returnPoint.rip.toNat,en.context⟩ := by simp [taskResume?,row]
    have ip : en.returnPoint.rip.toNat = svc.wrapper.sys + 2 := by
      unfold en
      rw [Syscall.entryOf_returnPoint]
      change (s.RIP + 2).toNat = _
      rw [BitVec.toNat_inj.mp (issue.trans (show svc.wrapper.sys = (BitVec.ofNat 64 svc.wrapper.sys).toNat by cases svc <;> rfl))]
      cases svc <;> rfl
    intro r shown active
    cases Option.some.inj (saved.symm.trans shown)
    change en.returnPoint.rip.toNat ∈ pcs at active
    have source := (by decide +kernel : ∀ svc ∈ childServices, svc.wrapper.sys + 2 ∈ pcs →
      svc.wrapper.sys ∈ pcs) svc svc.listed (ip ▸ active)
    exact (registers .rdi (by decide) (by decide)).trans (old _ (resume_live ref) (by change s.RIP.toNat ∈ pcs; rwa [issue]))
  · obtain ⟨_,run,_,same,_,member,_⟩ := service_ret_step svc held (fun _ => facts.reporterReturn)
      ref (user_execution_lookup ref) image i ready ret
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    intro r shown active
    cases Option.some.inj ((live_frame ref same).symm.trans shown)
    have off : ∀ a ∈ svc.region.body, a ∉ pcs := by cases svc <;> decide +kernel
    exact (off _ member active).elim
  · obtain ⟨site,found,kind⟩ := Option.map_eq_some_iff.mp line
    subst svc
    obtain ⟨_,run,_,rip,same,eff,_⟩ := wrapper_line_step site held ref (user_execution_lookup ref) image i ready rfl
      (fun _ => facts.reporterFd)
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    intro r shown active
    cases Option.some.inj ((live_frame ref same).symm.trans shown)
    exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
      ProvableZdr.Gate.Proof.Extra.ChildTrack.pid_at_line) found i eff (old _ (resume_live ref))
      (congrArg BitVec.toNat rip ▸ active)

/-- The wrapper clears EDI at 0x400126. Its ordinary instructions and
SYSCALL keep the zero through 0x400138. All other setup instructions end
outside these PCs. -/
theorem run {s u : KernelState} {tid p j i es} (held : Holds rules tid p (.setup j) s)
    (frame : SetupFrame s tid p) (old : HoldsPid s tid) (ref : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) : HoldsPid u tid := by
  obtain ⟨base,word⟩ := frame.session _ (resume_live ref)
  have facts := PathState.setup_run_facts frame.path held ref base word frame.saved.dupNumber frame.saved.serviceNumbers
  have image := (frame.path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  have ready := frame.path.cpu.ready ref i
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,member,hit,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
  · obtain ⟨_,_,ran,_,_,_,dest⟩ := fork_dup_run_position held ref (user_execution_lookup ref) image i ready
      (fun pc => ⟨facts.syscallSetup _ List.mem_cons_self (congrArg BitVec.toNat pc),facts.dupNumber pc⟩)
      facts.flagWrite facts.dupPush facts.dupFailure ⟨row,member,hit⟩
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    exact fun r hr active => ((by decide +kernel : ∀ a ∈ forkDestinations, a ∉ pcs) _ (dest r hr) active).elim
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    rcases region with ⟨_,member⟩ | ⟨wrap,listed,_,_,_,⟨_,atPc⟩ | ⟨bad,_⟩⟩
    · obtain ⟨_,_,ran,_,_,_,_,dest⟩ := post_body_run_position held ref (user_execution_lookup ref) image i ready member facts.post
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
      exact fun r hr active => ((by decide +kernel : ∀ a ∈ postDestinations, a ∉ pcs) _ (dest r hr) active).elim
    · obtain ⟨svc,side,rfl⟩ := wrapper_service .post listed
      exact service svc (j := 3) (by rw [side]; exact held) old ref image i ready atPc facts step
    · cases bad

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.LimitPid
