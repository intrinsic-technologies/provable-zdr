import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteQueue
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Sub.ChildExecPath
open Contracts.Attempt

/-- A completed ordinary return can expose only the value supplied by the handler. -/
private theorem returned_value {s u : KernelState} {tid es r word value}
    (mi : MachineInv s) (rows : ChildReplied s.external r.kernel) (ready : Files.DeliveryReady r.kernel)
    (out : r.outcome = .returns value) (done_ : Engine.completeSyscall P s tid r = .next u es)
    (observed : callValue u tid = some word) : value = word := by
  obtain ⟨caller, delivery⟩ := Extra.ChildTrack.returning_delivery out done_
  let v := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry value)
  let t := {caller.task with phase := Task.Phase.user}
  have row : v.external.task? tid = some t := by simp [v, t, Engine.resumeSyscall, task?_setTask]
  have safe : Files.DeliveryReady v.external :=
    (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk ProvableZdr.Gate.Proof.Coverage.resumed_ready)
      (s := s) ready caller _
  have noRseq (task : Task) (present : v.external.task? tid = some task) : task.rseq = none := by
    cases Option.some.inj (row.symm.trans present)
    obtain ⟨old, found, _, _, _, _, keep⟩ := rows.tasks tid caller.task (Option.get_mem caller.present)
    exact keep (mi.childCalls.rseq _ _ found)
  have phases := (PhaseFrame.delivery safe noRseq delivery).1
  have overlay : u = {v with external := u.external} := (delivery_cpu safe delivery).resolve_right (by
    rintro ⟨_, _, bad, _⟩; cases bad)
  have ctx : Machine.ThreadContext.capture u = caller.entry.complete value :=
    (congrArg Machine.ThreadContext.capture overlay).trans (VM.capture_install (caller.entry.complete value) s)
  cases present : u.external.task? tid with
  | none => simp [callValue, present] at observed
  | some task =>
    cases ph : task.phase <;> simp only [callValue, present, Option.bind_eq_bind, Option.bind_some, ph] at observed <;> try contradiction
    case user =>
      simpa only [ctx, complete_rax, Option.pure_def, Option.some.injEq] using observed
    case parked saved =>
      obtain ⟨prior, found, same⟩ := phases tid task present (by simp [Task.exitWork, ph])
      cases Option.some.inj (row.symm.trans found)
      rw [ph] at same
      contradiction

/-- A blocked result leaves the issuing task in its wait, where the observation has no value. -/
private theorem blocked_hidden {s u : KernelState} {tid es r} (mi : MachineInv s)
    (rows : ChildReplied s.external r.kernel) (out : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : callValue u tid = none := by
  have empty := Std.TreeMap.contains_of_isEmpty (a := tid) (rows.files.execs mi.childCalls.gate.noExec)
  have shape : ∃ t e reason, r.kernel.task? tid = some t ∧ t.phase = .blocked e reason ∧
      u = {s with external := {Rseq.scheduleRefreshFor r.kernel tid with current := none}} := by
    simp only [Engine.completeSyscall, out, Rseq.guardTransition, empty, Bool.false_and,
      Bool.false_eq_true, ite_false] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    cases done_
    exact ⟨_, _, _, by assumption, rfl, rfl⟩
  obtain ⟨task, entry, wait, found, phase, state⟩ := shape
  have post : u.external.task? tid = some (Rseq.scheduleRefresh task) := by
    rw [state]
    change (Rseq.scheduleRefreshFor r.kernel tid).task? tid = _
    simp [Rseq.scheduleRefreshFor, task?_modifyTask, found]
  have waiting : (Rseq.scheduleRefresh task).phase = .blocked entry wait := phase
  simp [callValue, post, waiting]

/-- A write reply observed as a successful one-byte transfer really returned one in the raw handler. -/
theorem reply_fills {s u : KernelState} {answers es c opened id}
    (mi : MachineInv s) (valid : ReadTail.PipeBuffersValid s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (nr : c.nr = 1)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some opened) (target : opened.target = .pipe id)
    (result : c.result = some 1) : pbytes u.external id ≠ [] := by
  obtain ⟨ref, pending, number, args, observation⟩ := call_reply rfl seen
  have selected := Selects.reply ref file target
  have one : Engine.syscallNumber ref.entry.context = 1 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
  rw [result] at observation
  obtain ⟨word, measured, signed⟩ := Option.map_eq_some_iff.mp observation.symm
  have wordOne : word = 1 := BitVec.eq_of_toInt_eq signed
  subst word
  have allow : Engine.seccompVerdict s.external ref = .allow := by
    simp [Engine.seccompVerdict, mi.seccomp c.tid ref.task (Option.get_mem ref.present)]
  change s.external.pendingSyscall? c.tid = some ref at pending
  have cur : s.external.current = some c.tid := ref.selected
  simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    pending, Engine.replySyscall, allow] at step
  cases exec : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
      (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) with
  | error why => rw [exec] at step; cases why <;> contradiction
  | ok r =>
    rw [exec] at step
    have listed : (Engine.syscallNumber ref.entry.context).toNat ∈ closedReplyNumbers := by rw [one]; decide
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    obtain ⟨handled, quiet⟩ := Handlers.closed ready mi.sockets (KernelFrame.callerTargets mi ref)
      (KernelFrame.ioctlSite mi ref) listed exec
    have stored := KernelFrame.handler_storage_all mi ref pending exec step
    have pipes := congrArg KernelData.pipes stored.fields
    change u.external.pipes = r.kernel.pipes at pipes
    rw [pbytes_congr pipes]
    refine reply_handler mi (args ▸ selected) valid (one ▸ exec) ?_
    cases out : r.outcome with
    | returns value => rw [returned_value mi handled.replied (handled.ready ready) out step measured]
    | blocked => rw [blocked_hidden mi handled.replied out step] at measured; contradiction
    | exits =>
      rcases Extra.ChildTrack.exiting_target out step with gone | ⟨_, _, found, phase⟩
      · simp [callValue, gone] at measured
      · simp [callValue, found, phase] at measured
    | executes ip sp => exact (quiet.2 ip sp out).elim
    | restores ctx fp => exact (quiet.1 ctx fp out).elim

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
