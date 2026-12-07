import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterContext
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialTrace

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack X86 X86Proofs Sub.ChildExecPath

/-- A surviving writer sees the context of the same pending entry, with the
return value installed by its handler. -/
theorem returning_context {s u : KernelState} {tid r val es q}
    (call : KernelData.PendingSyscall s.external tid) (rows : ChildReplied s.external r.kernel)
    (ready : Files.DeliveryReady r.kernel) (free : NoRseq s) (returns : r.outcome = .returns val)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (shown : taskResume? u tid = some q) :
    q = contextView (call.entry.complete val) := by
  obtain ⟨caller, delivery⟩ := returning_delivery returns done_
  let v := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry val)
  let t := {caller.task with phase := Task.Phase.user}
  have row : v.external.task? tid = some t := by simp [v, t, Engine.resumeSyscall, task?_setTask]
  obtain ⟨_, orig, issued⟩ := pendingSyscall_lookup call
  obtain ⟨_, found, calling⟩ := pendingSyscall_lookup caller
  obtain ⟨prior, source, _, _, calls, _⟩ := rows.tasks tid caller.task found
  cases Option.some.inj (orig.symm.trans source)
  have entry : caller.entry = call.entry := Task.Phase.syscall.inj ((calls _ calling).1.symm.trans issued)
  have safe : Files.DeliveryReady v.external :=
    (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk ProvableZdr.Gate.Proof.Coverage.resumed_ready)
      (s := s) ready caller _
  have noRseq (task : Task) (hit : v.external.task? tid = some task) : task.rseq = none := by
    cases Option.some.inj (row.symm.trans hit)
    exact (rows.tasks tid caller.task found).elim fun q ⟨hq, _, _, _, _, no⟩ => no (free tid q hq)
  have phases := (PhaseFrame.delivery safe noRseq delivery).1
  have overlay : u = {v with external := u.external} := (delivery_cpu safe delivery).resolve_right (by
    rintro ⟨_, _, bad, _⟩; cases bad)
  have machine : u = {(call.entry.complete val).installUser s with external := u.external} := by
    rw [← entry]
    exact overlay
  have ctx : Machine.ThreadContext.capture u = call.entry.complete val := by
    exact (congrArg Machine.ThreadContext.capture machine).trans (VM.capture_install (call.entry.complete val) s)
  obtain ⟨task,hit,alive⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialTrace
    ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig.live_of_resume) shown
  have noExit : task.exitWork = none := by
    cases ph : task.phase <;> simp [Task.exitWork,ph]; exact (alive _ ph).elim
  obtain ⟨before,hv,samePhase⟩ := phases tid task hit noExit
  cases Option.some.inj (row.symm.trans hv)
  have user : task.phase = .user := samePhase
  simp only [taskResume?,hit,Option.bind_eq_bind,Option.bind_some,user,ctx] at shown
  split at shown <;> cases shown
  rfl

/-- A newly blocked syscall keeps its entry and exposes no trace result. -/
theorem blocked_entry {s u : KernelState} {tid r es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (rows : ChildReplied s.external r.kernel)
    (blocked : r.outcome = .blocked) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    ∃ task wait, u.external.task? tid = some task ∧ task.phase = .blocked call.entry wait := by
  have empty := Std.TreeMap.contains_of_isEmpty (a := tid) (rows.files.execs mi.childCalls.gate.noExec)
  have shape : ∃ t e reason, r.kernel.task? tid = some t ∧ t.phase = .blocked e reason ∧
      u = {s with external := {Rseq.scheduleRefreshFor r.kernel tid with current := none}} := by
    simp only [Engine.completeSyscall, blocked, Rseq.guardTransition, empty, Bool.false_and,
      Bool.false_eq_true, ite_false] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    cases done_
    exact ⟨_, _, _, by assumption, rfl, rfl⟩
  obtain ⟨task, e, reason, found, waiting, eq⟩ := shape
  obtain ⟨_, orig, issued⟩ := pendingSyscall_lookup call
  obtain ⟨t, source, space, _, _, waits, _⟩ := rows.tasks tid task found
  cases Option.some.inj (orig.symm.trans source)
  have same : call.entry = e := by
    rcases waits e (.inl ⟨reason, waiting⟩) with before | ⟨was, _⟩
    · rcases before with ⟨_, bad⟩ | ⟨_, bad⟩ <;> rw [issued] at bad <;> contradiction
    · exact Task.Phase.syscall.inj (issued.symm.trans was)
  have visible : u.external.task? tid = some (Rseq.scheduleRefresh task) := by
    rw [eq]
    change (Rseq.scheduleRefreshFor r.kernel tid).task? tid = _
    simp [Rseq.scheduleRefreshFor, task?_modifyTask, found]
  exact ⟨_,reason,visible,same ▸ waiting⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
