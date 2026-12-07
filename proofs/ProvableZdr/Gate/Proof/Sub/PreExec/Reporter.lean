import ProvableZdr.Gate.Proof.Sub.PreExec.ReporterBody

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs Census
open Extra Extra.ChildTrack ChildExecPath CallSetup

/-- SYSCALL enters the kernel before the syscall number or fd is interpreted. -/
theorem service_issue_runs {s : KernelState} {tid} (svc : ChildService)
    (owner : KernelData.UserExecution s.external tid) (image : VM.CodeInSpace Img.image s.external owner.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (pc : s.RIP.toNat = svc.wrapper.sys) : PathState.Runs s i := by
  let addr := BitVec.ofNat 64 svc.wrapper.sys
  have hit : s.RIP = addr := BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))
  have img := VM.codeIn_of_space owner.selected (TaskAt.lookup owner.toTaskAt) rfl image
  have text : ∀ x ∈ codeRange addr [0x0f,0x05], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) (addr.toNat - 0x400000) 2
    all_goals cases svc <;> decide +kernel
  have fetch : CodeIn (codeRange s.RIP [0x0f,0x05]) s := by rw [hit]; exact fun x hx => img x (text x hx)
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  exact ⟨_, _, Syscall.engineStep_syscall s tid owner.task i owner.selected (TaskAt.lookup owner.toTaskAt)
    (Procs.user_of_isUser owner.user) owner.spacePresent ready setup.lstar setup.sce code low⟩

/-- The region row supplies an actual return word. Any measured reporter continuation
suffices for RET to execute, even without identifying the wrapper's unique caller. -/
theorem service_ret_runs {s : KernelState} {tid ret} (svc : ChildService)
    (owner : KernelData.UserExecution s.external tid) (image : VM.CodeInSpace Img.image s.external owner.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP.toNat = svc.wrapper.sys + 2)
    (member : ret ∈ failPcs) (word : taskBytes s tid (stackPtr s).toNat (leBytes 8 ret)) : PathState.Runs s i := by
  let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
  have hit : s.RIP = addr := BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))
  let target := BitVec.ofNat 64 ret
  have low := (by decide +kernel : ∀ x ∈ failPcs, x < LinuxUserProofs.Memory.userLimit) ret member
  have repr : target.toNat = ret := Nat.mod_eq_of_lt (by unfold LinuxUserProofs.Memory.userLimit at low; omega)
  obtain ⟨read, saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) owner.selected
    (by rw [repr]; exact word)
  have img := VM.codeIn_of_space owner.selected (TaskAt.lookup owner.toTaskAt) rfl image
  have text : ∀ x ∈ codeRange addr [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) (addr.toNat - 0x400000) 1
    all_goals cases svc <;> decide +kernel
  obtain ⟨u, ran, _⟩ := gate_ret_frame owner i (user_execution_lookup owner) ready hit
    (fun x hx => img x (text x hx)) (by cases svc <;> decide +kernel) read saved (repr ▸ low)
  exact ⟨u, _, ran⟩

/-- Progress at every reporter body or wrapper PC needs only the child memory,
processor and body stack position in addition to the held walk row. -/
theorem reporter_runs {s : KernelState} {tid p j} (held : Holds rules tid p (.reporter j) s)
    (small : p.statusFd < 8) (owner : KernelData.UserExecution s.external tid) (mem : ForkMemory s tid)
    (cpu : ChildProcessor s tid) (sp : s.RIP.toNat ∈ failPcs → s.regValue .rsp = 0x4479d0)
    (i : StepInputs) : PathState.Runs s i := by
  have ready := cpu.ready owner i
  have found := TaskAt.lookup owner.toTaskAt
  have image := (mem _ found).1
  rcases held.1.1.1 _ (resume_live owner) with ⟨_, body⟩ | ⟨w, wm, ret, member, word, ⟨_, pos⟩ | ⟨bad, _⟩⟩
  · exact reporter_body_runs held small owner mem i ready body (sp body)
  · obtain ⟨svc, _, rfl⟩ := wrapper_service .reporter wm
    change s.RIP.toNat ∈ svc.wrapper.pcs at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with atIssue | atRet | line
    · exact service_issue_runs svc owner image i ready (cpu.cpu _ found).2 atIssue
    · exact service_ret_runs svc owner image i ready atRet member word
    · obtain ⟨site, _, _⟩ := Option.map_eq_some_iff.mp line
      have hit := BitVec.toNat_inj.mp site.pc.symm
      obtain ⟨u, ran, _⟩ := census_run site.row owner (user_execution_lookup owner) image i ready hit (site.guard _ hit)
      exact ⟨u, _, ran⟩
  · cases bad

end ProvableZdr.Gate.Proof.Sub.PreExec
