import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Status
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Live
import ProvableZdr.Gate.Proof.Machine.BlockedWait4

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt Census.Prov

private theorem live_after_scan {c last : Context} {id : Tid} {addr usage} {t : Task}
    (caller : c.kernel.currentTask? = some t)
    (run : (Wait4.resume (.pid id) addr usage).run c = .ok (.blocked,last)) :
    ∃ p, c.kernel.process? id.toProcessId = some p ∧ c.kernel.parentProcess? p = some t.process ∧
      p.exitStatus = none := by
  unfold Wait4.resume at run
  rw [doWait_def] at run
  obtain ⟨actor,m,got,tail⟩ := run_bind_ok (a := getCurrentTask) run
  obtain ⟨same,actual⟩ := getCurrentTask_run got
  subst m
  cases Option.some.inj (caller.symm.trans actual)
  obtain ⟨_,_,state,scan⟩ := run_bind_ok tail
  cases state
  dsimp only at scan
  split at scan
  · rename_i empty
    cases group : c.kernel.process? id.toProcessId with
    | none => simp [group] at scan; cases scan
    | some p =>
      by_cases mine : c.kernel.parentProcess? p = some t.process
      · refine ⟨p,rfl,mine,?_⟩
        cases status : p.exitStatus with
        | none => rfl
        | some z => simp [group,mine,status] at empty
      · simp [group,mine] at scan; cases scan
  · obtain ⟨⟨_,_,_⟩,_,_,choice⟩ := run_bind_ok scan
    obtain ⟨_,_,_,usage⟩ := run_bind_ok choice
    split at usage
    · obtain ⟨_,_,bad,_⟩ := run_bind_ok usage
      cases bad
    · obtain ⟨_,_,_,stores⟩ := run_bind_ok usage
      apply BlockEntry.NeverBlocks.elim _ stores
      repeat' nonblocking_step

private theorem specific_scan {c last : Context} {raw : RawArguments}
    (opts : raw.arg3.setWidth 32 = 0) (selector : (raw.arg1.setWidth 32).toInt ≠ -1)
    (run : (Wait4.execute raw).run c = .ok (.blocked,last)) :
    (Wait4.resume (.pid ⟨(raw.arg1.setWidth 32).toNat⟩) raw.arg2 raw.arg4).run c = .ok (.blocked,last) := by
  unfold Wait4.execute at run
  simp only [opts, selector, beq_iff_eq, ↓reduceIte] at run
  repeat' first | exact run | (solve | cases run) | (simp only [pure_bind] at run; exact run) | split at run

/-- For a blocking wait4 reply the PID-specific scan itself supplies the live
child, its parent and its PID bounds. Only the exclusion of wait4(-1) uses the caller. -/
theorem blocked_wait4_reply_step {h s u w answers es r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (archive : FrameArchive h) (past : CallSetup.PriorTransfers h) (stop : KernelStop h s)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 61)
    (specific : ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toInt ≠ -1)
    (ran : Syscalls.execute s.external 61 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) (step : Engine.step P s (.reply answers) = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found phase
  obtain ⟨opts,usage⟩ := regs.1.wait (by rw [number]; rfl)
  obtain ⟨c,last,tables,run,_⟩ := blocked_catalog_body (op := Wait4.execute) rfl ran blocked
  have lookup : c.kernel.currentTask? = some call.task := by
    simpa only [KernelData.currentTask?,tables.current,selected,Option.bind_some,KernelData.task?,tables.tasks] using found
  obtain ⟨proc,grp,parent,live⟩ := live_after_scan lookup (specific_scan (by rw [opts]; rfl) specific run)
  change c.kernel.process? ⟨((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat⟩ = some proc at grp
  have original : s.external.process? ⟨((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat⟩ = some proc := by simpa only [KernelData.process?,tables.processes] using grp
  obtain ⟨_,procs⟩ := mi.procs
  have parentThread := procs.parents _ proc original (by
    intro init
    have root := procs.initParent proc (init ▸ original)
    simp [KernelData.parentProcess?,root] at parent)
  exact live_wait4_reply_step stop mi call number
    (saved_wait4_status_range inv mi archive past ⟨_,found,.inl phase⟩ number)
    original parentThread live step

/-- The issue-table projection discharges the final caller-dependent premise of a blocked wait4 reply. -/
theorem blocked_wait4_reply_of_issue (selector : Wait4NotAnyAtIssue) {h s u w answers es r}
    (inv : Invariant installed h s w) (mi : MachineInv s) (archive : FrameArchive h)
    (past : CallSetup.PriorTransfers h) (stop : KernelStop h s) (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 61)
    (ran : Syscalls.execute s.external 61 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) (step : Engine.step P s (.reply answers) = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u :=
  blocked_wait4_reply_step inv mi archive past stop call number
    (wait4_not_any_at_block selector inv mi archive past call number ran blocked) ran blocked step

end ProvableZdr.Gate.Proof.Extra.KernelStop
