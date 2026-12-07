import ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.Quiet.Exec

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A saved pre-exec caller inherits the cwd recorded at its own fork and
held by every setup or reporter row of that child's walk. -/
theorem rootCwd_of_pending {h s tid} (track : ChildTrack rules h s) (atChild : outstandingChild h = some tid)
    (call : KernelData.PendingSyscall s.external tid) (gate : childExecutable s tid ≠ some 4) : RootCwd s tid := by
  let r : Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨_,_,_,_,ph,_,_,_,walk⟩ := track.2 tid atChild
  have held := walk.last.2
  cases ph with
  | setup j => exact (held r saved).2.2.1
  | reporter j => exact (held.1 r saved).2.2.1
  | engine => exact (gate held).elim
  | retired => cases held.symm.trans (pendingSyscall_lookup call).2.1
  | engineExit | loaderDeath | killed | reporterExit => cases held.symm.trans saved

/-- A measured successful exec of this gate is a non-parent, pre-engine
pending execve. The alternate multi-threaded exec phase is unreachable. -/
theorem pending_at_exec {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) :
    ∃ call : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some call ∧
      Engine.syscallNumber call.entry.context = 59 ∧ tid ≠ pid1 ∧ childExecutable s tid ≠ some 4 := by
  cases selected : s.external.current with
  | none => simp [executed,selected] at hit
  | some t =>
    by_cases picked : t = tid
    · subst t
      cases found : s.external.task? tid with
      | none => simp [executed,selected,found] at hit
      | some task =>
        have notExec := KernelFrame.noExecPhase mi found
        cases pending : s.external.pendingSyscall? tid with
        | none => simp [executed,selected,found,notExec,pending] at hit
        | some call =>
          have nr : Engine.syscallNumber call.entry.context = 59 := by
            by_cases same : Engine.syscallNumber call.entry.context = 59
            · exact same
            · simp [executed,selected,found,notExec,pending] at hit
              split at hit
              · exact (same (by assumption)).elim
              · cases hit
          obtain ⟨_,row,issued⟩ := pendingSyscall_lookup call
          have child : tid ≠ pid1 := by
            rintro rfl
            obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending row issued
            have allowed := regs.1.allowed
            rw [nr] at allowed
            exact absurd allowed (by decide)
          refine ⟨call,rfl,nr,child,?_⟩
          intro engine
          have allowed := (mi.childCalls.engine.pending tid child call engine).1.allowed
          rw [nr] at allowed
          exact absurd allowed (by decide)
    · simp [executed,selected,picked] at hit

/-- The carried source cwd and the exec caller's kernel fs lookup give the
root cwd at the successful launch edge, including signal delivery. -/
theorem exec_rootCwd {h s w e tid} (inv : Invariant installed h s w) (mi : MachineInv s) (track : ChildTrack rules h s)
    (before : e.before = s)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (hit : executed e tid = true)
    (exec_caller_fs : ∀ {h s w answers u es tid t fs}, Invariant installed h s w → MachineInv s → tid ≠ pid1 →
      Engine.step P s (.reply answers) = .next u es → executed ⟨s,.reply answers,u,es⟩ tid = true →
      s.external.task? tid = some t → s.external.fsContext? t.fsContext = some fs →
      ∃ t', u.external.task? tid = some t' ∧ u.external.fsContext? t'.fsContext = some fs) : RootCwd e.after tid := by
  obtain ⟨answers,decision⟩ := Quiet.executed_reply hit
  obtain ⟨s',d,u,es⟩ := e
  cases before
  cases decision
  obtain ⟨call,_,_,child,gate⟩ := pending_at_exec mi hit
  have atChild := TaskBound.of_domain inv.endpoint.refined.lifetime.domain tid _ child (pendingSyscall_lookup call).2.1
  obtain ⟨t,fs,found,lookup,root⟩ := rootCwd_of_pending track atChild call gate
  obtain ⟨after,row,held⟩ := exec_caller_fs inv mi child step hit found lookup
  exact ⟨after,fs,row,held,root⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
