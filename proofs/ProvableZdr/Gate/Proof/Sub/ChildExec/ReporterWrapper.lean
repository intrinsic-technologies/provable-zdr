import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterOrdinary

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack X86 X86Proofs
open Census CallSetup Sub.ChildExecPath

private theorem wrapper_table {addr line} (found : wrapperLine? addr = some line)
    (reporter : line.svc.region = .reporter) : Plain addr line.next.toNat := by
  unfold wrapperLine? at found
  split at found <;> cases found
  all_goals first | exact .inl ⟨rfl,rfl⟩ | exact .inr (.inl ⟨rfl,rfl⟩) | exact .inr (.inr rfl) | cases reporter

theorem wrapper_rows {s u : KernelState} {tid p status xs i es line} (frame : ReporterStep.Frame s tid p)
    (ref : KernelData.UserExecution s.external tid) (old : Positions s tid status xs)
    (found : wrapperLine? s.RIP.toNat = some line) (reporter : line.svc.region = .reporter)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid status xs := by
  have pc := BitVec.toNat_inj.mp line.pc.symm
  obtain ⟨_,ran,_,eff,ext⟩ := census_run line.row ref (user_execution_lookup ref)
    (frame.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (frame.cpu.ready ref i) pc (line.guard _ pc)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact plain_rows ref old (live_frame ref (ext.trans (line.external _ _))) rfl
    (congrArg BitVec.toNat (eff.rip.trans (line.fall _))) (wrapper_table found reporter)

/-- Issuing the write parks the child at the return PC with its original history. -/
theorem issue_rows {s u : KernelState} {tid p j status xs i es} (svc : ChildService)
    (reporter : svc.region = .reporter) (held : Holds rules tid p (.reporter j) s)
    (frame : ReporterStep.Frame s tid p) (args : SavedOperands s tid p)
    (ref : KernelData.UserExecution s.external tid) (old : Positions s tid status xs)
    (pc : s.RIP.toNat = svc.wrapper.sys) (step : Engine.step P s (.run i) = .next u es) :
    Positions u tid status xs := by
  have hit := TaskAt.lookup ref.toTaskAt
  obtain ⟨ran,_,_,_,_,_,_⟩ := service_issue (j := j) svc (by rw [reporter]; exact held)
    args.serviceNumbers args.reporterFd args.reporterReturn ref (frame.memory _ hit).1 i (frame.cpu.ready ref i)
    (frame.cpu.cpu _ hit).2 pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  let en := Syscall.entryOf (attemptState s i.bits)
  let mid := Syscall.pending s tid ref.task i.bits
  have found : mid.external.task? tid = some {ref.task with phase := .syscall en} := by
    simp [mid,en,Syscall.pending,Syscall.entryOf,task?_setTask]
  have shown : taskResume? mid tid = some (ChildExecPath.entryView en) := by simp [taskResume?,found,ChildExecPath.entryView]
  have ip : (ChildExecPath.entryView en).pc = svc.wrapper.sys + 2 := by
    unfold ChildExecPath.entryView en
    rw [Syscall.entryOf_returnPoint]
    change (BitVec.add s.RIP 2).toNat = _
    rw [show s.RIP = BitVec.ofNat 64 svc.wrapper.sys from BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))]
    cases svc <;> rfl
  have prior := old _ (resume_live ref)
  change Row tid status xs (live s) (place s.RIP.toNat) at prior
  rw [pc] at prior
  intro r hr
  cases Option.some.inj (shown.symm.trans hr)
  rw [ip]
  cases svc <;> first | exact prior | cases reporter

/-- RET restores the release continuation. The write wrapper also preserves the
one-byte return tested at the next instruction. -/
theorem ret_rows {s u : KernelState} {tid p status xs i es} (svc : ChildService)
    (reporter : svc.region = .reporter) (member : svc.wrapper ∈ failWrappers)
    (frame : ReporterStep.Frame s tid p) (caller : ReporterReturn s tid)
    (ref : KernelData.UserExecution s.external tid) (old : Positions s tid status xs)
    (pc : s.RIP.toNat = svc.wrapper.sys + 2) (pos : s.RIP.toNat ∈ svc.wrapper.pcs)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid status xs := by
  let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
  let target := BitVec.ofNat 64 (reporterContinuation svc.wrapper)
  have rip : s.RIP = addr := BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))
  have repr : target.toNat = reporterContinuation svc.wrapper := by cases svc <;> rfl
  obtain ⟨read,word⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) ref.selected
    (by rw [repr]; exact caller _ (resume_live ref) svc.wrapper member (.inl pos))
  have hit := TaskAt.lookup ref.toTaskAt
  have code := VM.codeIn_of_space ref.selected hit rfl (frame.memory _ hit).1
  have text := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPost
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.service_ret_text) svc
  have low : target.toNat < LinuxUserProofs.Memory.userLimit := by cases svc <;> decide +kernel
  obtain ⟨_,ran,ip,same,_,_,keep⟩ := gate_ret_frame ref i (user_execution_lookup ref) (frame.cpu.ready ref i)
    rip (fun x hx => code x (text x hx)) (by cases svc <;> decide +kernel) read word low
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have before := old _ (resume_live ref)
  change Row tid status xs (live s) (place s.RIP.toNat) at before
  rw [pc] at before
  intro r hr
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  change Row tid status xs (live u) (place u.RIP.toNat)
  rw [ip,repr]
  have rax : u.regValue .rax = s.regValue .rax := keep 0 (by decide)
  cases svc <;> first | exact before | cases reporter
  exact fun one => before (rax.symm.trans one)

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
