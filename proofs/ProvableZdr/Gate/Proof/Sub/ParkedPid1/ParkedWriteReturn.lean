import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedWriteResult
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentWriteReply
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Wire.WriteResumeIssue

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Wire Contracts.Reply

/-- A first reply to a session write cannot leave the writer parked on a completed value:
the return installs the live user context, and a credit block leaves the send wait. -/
private theorem first_write_not_parked {h s w answers u es c ch ctx}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (fd : SessionFd.call ch installed ⟨s,.reply answers,u,es⟩ c) (held : ParkedWith u ctx) : False := by
  obtain ⟨caller,ref,number,args⟩ := initial_write_call call pid nr
  have task : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
  obtain ⟨r,ran,done_⟩ := Contracts.Attempt.reply_exec ref (mi.seccomp pid1 caller.task task) step
  obtain ⟨handled,noExec⟩ := Pid1Phase.handler_kept inv mi ref ran
  obtain ⟨t,found,parked⟩ := held
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    -- A restart code stops at a gap (the environment's for a clone restart, otherwise a feature gap).
    all_goals try (exfalso; revert done_; (repeat' split) <;> simp; done)
    cases pending : r.kernel.pendingSyscall? pid1 with
    | none => simp [pending] at done_
    | some next =>
      simp only [pending] at done_
      have live := (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
        ProvableZdr.Gate.Proof.Coverage.resumed_ready) (s := s) handled.2.1 next (Engine.returnFromSyscall next.entry value)
      obtain ⟨old,before,kept⟩ := (Coverage.Kept.default_delivery live done_).saved t found
      change (r.kernel.setTask pid1 {next.task with phase := .user}).task? pid1 = some old at before
      rw [task?_setTask] at before
      simp only [ite_true,Option.some.injEq] at before
      subst old
      rw [parked] at kept
      rcases kept with impossible | ⟨en,val,carries,_⟩
      · cases impossible
      · rcases carries with eq | ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq
  | blocked =>
    obtain ⟨table,desc,file,_,_,_,tab,lookup,_,opened,_,target,_⟩ :=
      initial_session_socket fd pid caller.selected
    let d : LinuxUser.Syscalls.Files.DescriptorContext s.external table := ⟨_,desc,file,lookup,opened⟩
    have raw := ran
    rw [number,args] at raw
    obtain ⟨next,en,wait,row,phase,_⟩ := KfFields.ParentSession.completed_park out
      (KfFields.ParentSession.socket_write_park d rfl tab target mi.sockets raw out) done_
    cases Option.some.inj (found.symm.trans row)
    cases parked.symm.trans phase
  | exits =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    rename_i accepted
    cases done_
    simp [found,Task.exitWork,parked] at accepted
  | executes pc sp => exact noExec rfl pc sp out
  | restores context fp => exact handled.2.2 context fp out

/-- Recover the write that produced this parked RET. Its first reply was unable to produce
a parked return, so the finishing edge is PID 1's own retry of the archived syscall. -/
theorem parked_returnedSend {h s w d u es task entry value v} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (was : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) (measured : Coverage.MeasuredEntry entry)
    (step : Engine.step P s d = .next u es) (held : ParkedWith u (entry.complete value))
    (post : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (site : (siteAt h s).writes) (pc : entry.returnPoint.rip.toNat = ReleasePC.writeRet) :
    ∃ finish ret f next, ReturnedSend installed (h ++ [⟨s,d,u,es⟩]) ((entry.complete value).installUser u)
      v finish ret f next := by
  let c : Call := ⟨pid1,(Engine.syscallNumber entry.context).toNat,Engine.syscallArguments entry.context,some value.toInt⟩
  have call : (Edge.mk s d u es).call = some c := parked_return_call inv src was carries step held
  have pid : c.tid = pid1 := rfl
  have nr : c.nr = 1 := (wire_number_of_return measured).2 pc
  have result : c.result = some ((entry.complete value).get .rax).toInt := by rw [Contracts.Attempt.complete_rax]
  have hist := nonempty_at_wire_site inv (by intro boot; rw [boot] at site; simp [Site.writes] at site)
  obtain ⟨pre,issued,old,ch,f,next,b,j,p⟩ := (inv.endpoint.refined.wire hist).sending d u es c site call pid nr
  apply returnedSend_of_parkedWriteResult (pc := (congrArg BitVec.toNat (Census.syscallComplete_rip entry value)).trans pc)
  cases d with
  | reply answers => exact (first_write_not_parked inv src.machine step call pid nr p.fd held).elim
  | resume tid answers =>
    obtain ⟨who,_⟩ := Contracts.Attempt.call_resume rfl call
    cases who.symm.trans pid
    have issue := resumed_write_issue inv src.machine p call nr (fun {en sysPre first delay} span => by
      obtain ⟨prior,archive⟩ := inv.prefix sysPre.length first (by simp [span.split])
      exact span.issuedSaved (by simpa [span.split] using archive) (src.earlier span.split).machine)
    exact parkedWriteResult_of_resume inv post p step call pid nr result held
      (resumed_write_call_outcome inv src.machine p step call nr issue writeWaitDescriptorRetained_of_fds)
  | _ => cases call

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
