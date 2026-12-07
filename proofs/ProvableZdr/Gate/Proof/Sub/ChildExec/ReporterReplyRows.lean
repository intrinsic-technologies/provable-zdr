import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterReplyTarget
import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageReturn
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.Writer

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

theorem marker_allows {xs : List Edge} {edge : Edge} {tid status}
    (prior : firstPreExecOutcome tid status xs = none)
    (seen : preExecObservation tid status edge = some .markerWritten) : ExitAllowed tid status (xs ++ [edge]) := by
  apply Or.inr
  change xs.findSome? (preExecObservation tid status) = none at prior
  simp [firstPreExecOutcome,List.findSome?_append,prior,List.findSome?,seen]

private theorem no_resume_after_exit {u : KernelState} {tid r}
    (gone : u.external.task? tid = none ∨ ∃ t work, u.external.task? tid = some t ∧ t.phase = .exiting work)
    (shown : taskResume? u tid = some r) : False := by
  rcases gone with absent | ⟨t,work,hit,phase⟩
  · simp [taskResume?,absent] at shown
  · simp [taskResume?,hit,phase] at shown

/-- For the reporter's own reply, the only completion returning one at the
write wrapper is a recorded one-byte write to this fork's status pipe. -/
theorem own_reply {s u : KernelState} {tid p j xs answers es} (mi : MachineInv s) (other : tid ≠ pid1)
    (held : Holds rules tid p (.reporter j) s) (args : SavedOperands s tid p) (small : p.statusFd < 8)
    (old : Positions s tid p.status xs) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (step : Engine.step P s (.reply answers) = .next u es) :
    Positions u tid p.status (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  let edge : Edge := ⟨s,.reply answers,u,es⟩
  have saved : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
    ProvableZdr.Gate.Proof.Extra.ChildTrack.reporter_number) held call with write | pause | group
  · have pkt := markerWriteEntry held args saved write
    have allow : Engine.seccompVerdict s.external call = .allow := by
      simp [Engine.seccompVerdict,mi.seccomp tid call.task (Option.get_mem call.present)]
    have raw := step
    simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
      pending,Engine.replySyscall,allow] at raw
    cases ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
    | error stop => rw [ran] at raw; cases stop <;> contradiction
    | ok result =>
      rw [ran] at raw
      have listed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by rw [write]; decide
      have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      obtain ⟨handled,quiet⟩ := Handlers.closed ready mi.sockets (KernelFrame.callerTargets mi call)
        (KernelFrame.ioctlSite mi call) listed ran
      have none_ := old _ saved
      change Row tid p.status xs (entryView call.entry) (place call.entry.returnPoint.rip.toNat) at none_
      rw [pkt.rip] at none_
      change firstPreExecOutcome tid p.status xs = none at none_
      intro r hr
      cases out : result.outcome with
      | returns v =>
        obtain ⟨_,_,record⟩ := ImageHistory.surviving_return mi call pending ran out raw hr
        cases returning_context call handled.replied (handled.ready ready) mi.childCalls.rseq out raw hr
        apply completed_rows held old saved
        intro _ one
        subst v
        let c : Call := ⟨tid,1,Engine.syscallArguments call.entry.context,some 1⟩
        have called : edge.call = some c := by simpa [edge,c,write] using record
        have fd : (c.args.arg1.setWidth 32).toNat = p.statusFd := by
          change ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = _
          rw [BitVec.toNat_setWidth,pkt.fd,Nat.mod_eq_of_lt (by omega)]
        have file : edge.callFile c = some (Llama2c.pipeFile p.status 1) := by
          change descriptorFile? s tid (c.args.arg1.setWidth 32).toNat = _
          rw [fd]
          exact (held.2.1 _ saved).2.2.2.2.2.1
        exact marker_allows none_ (Sub.PhaseWindows.marker_record called rfl rfl pkt.count file rfl rfl)
      | blocked =>
        obtain ⟨t,wait,found,phase⟩ := blocked_entry mi call handled.replied out raw
        have after_ : taskResume? u tid = some (entryView call.entry) := by simp [taskResume?,found,phase,entryView]
        cases Option.some.inj (after_.symm.trans hr)
        change Row tid p.status _ _ (place call.entry.returnPoint.rip.toNat)
        rw [pkt.rip]
        change firstPreExecOutcome tid p.status (xs ++ [edge]) = none
        rw [← none_]
        apply quiet_snoc
        let c : Call := ⟨tid,1,Engine.syscallArguments call.entry.context,none⟩
        have called : edge.call = some c := by simp [edge,c,Edge.call,call.selected,pending,found,phase,write]
        have noExec := Sub.PhaseWindows.write_not_executed (tid := tid) called (by rfl)
        simp only [preExecObservation,noExec,Bool.false_eq_true,ite_false,called]
        cases cf : edge.callFile c with
        | none => simp [c,cf,pkt.count,guard,bind,Option.bind]
        | some f =>
          by_cases hit : (f.target == .pipe p.status) = true <;>
            simp [c,cf,pkt.count,guard,bind,Option.bind,hit] <;> split <;> rfl
      | exits => exact (no_resume_after_exit (exiting_target out raw) hr).elim
      | executes ip sp => exact (quiet.2 ip sp out).elim
      | restores ctx fp => exact (quiet.1 ctx fp out).elim
  · obtain ⟨_,same,_⟩ := pause_reply_row held mi pending pause step
    intro r hr
    cases Option.some.inj ((same.trans saved).symm.trans hr)
    change Row tid p.status _ _ (place call.entry.returnPoint.rip.toNat)
    rw [pause_entry held call pause]
    trivial
  · intro r hr
    exact (no_resume_after_exit (exitGroup_target mi other pending group step).2 hr).elim

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
