import ProvableZdr.Gate.Proof.Machine.ProcessGroups
import ProvableZdr.Gate.Contracts.Sink.Kill

namespace ProvableZdr.Gate.Proof.Procs.KillCall
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Contracts.Sink

private theorem wakeTask {k : KernelData} {child} (h : HandlerState child k) (tid : Tid) :
    HandlerState child (k.modifyTask tid (fun t => {t with sharedSignalWake := true})) := by
  refine ⟨h.facts.modifyTask_view _ _ (fun _ _ => rfl) (fun _ _ => .inr rfl),
    ⟨h.noKvm.files, h.noKvm.vms⟩, ⟨h.ready.root, ?_, h.ready.actions⟩, h.empty⟩
  rw [task?_modifyTask]
  split
  · subst tid
    simpa only [Option.map_map, Function.comp_def] using h.ready.init
  · exact h.ready.init

private theorem wake {k : KernelData} {child} (h : HandlerState child k) (group : ProcessId) (tid : Tid) :
    HandlerState child (k.wakeForSignal group tid Signal.SIGKILL).1 := by
  unfold KernelData.wakeForSignal
  dsimp only
  split <;> try exact h
  split
  · exact wakeTask h _
  · split <;> try exact h
    rename_i chosen task matchAt
    exact wakeTask (h.modifyProcess group (fun p => {p with signalTarget := some chosen}) (fun _ => ⟨⟨rfl, rfl, id, id⟩, rfl, rfl⟩) (fun _ => rfl)) _

private theorem effect {k u : KernelData} {child group tid} (h : HandlerState child k)
    (changed : ChildKillEffect k group tid u) : HandlerState child u := by
  have queued (q : List Signal.Info) : HandlerState child
      ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group (fun p => {p with sharedPending := q})) :=
    (wake h _ _).modifyProcess group _ (fun _ => ⟨⟨rfl, rfl, id, id⟩, rfl, rfl⟩) (fun _ => rfl)
  cases changed with
  | unchanged => exact h
  | queued q _ => exact queued q
  | committed q =>
    apply (queued q).modifyProcess group (fun p => {p with groupExit := some (.killed Signal.SIGKILL false)}) _ (fun _ => rfl)
    intro p
    refine ⟨⟨rfl, rfl, ?_, fun _ => rfl⟩, rfl, rfl⟩
    cases leader : p.leaderExitStatus <;> simp [Process.exitStatus, leader]

/-- The pending PID 1 kill has a single measured child target. The handler
returns a value after leaving the group unchanged, queuing SIGKILL, or committing the exit. -/
theorem handlerEffect {h s w answers last out} (inv : Invariant installed h s w)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 62)
    (body : (Kill.execute (Engine.syscallArguments call.entry.context)).run
      ⟨s.external, answers, [], none, Engine.cpuInfo P⟩ = .ok (out,last)) :
    let target : Tid := ⟨((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat⟩
    ∃ value, out = .returns value ∧ ChildKillEffect s.external target.toProcessId target last.kernel := by
  let args := Engine.syscallArguments call.entry.context
  obtain ⟨present, phase, selected⟩ := Contracts.Attempt.ref_task call
  obtain ⟨target, sig⟩ := inv.endpoint.refined.kill.pending call.task call.entry present (.inl phase) (by rw [number]; rfl)
  obtain ⟨_, _, childTid, _, _, _, _, lo, hi, arg, groupAt, family, found, _⟩ := target
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = childTid := by
    simpa only [args, arg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (args.arg1.setWidth 32).toNat = childTid.val := congrArg Tid.val decoded
  have positive := BitVec.toInt_eq_toNat_of_lt (x := args.arg1.setWidth 32) (by
    rw [idNat]
    change childTid.val < 2^22 at hi
    omega)
  obtain ⟨parent, hit, owner, _⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (hit.symm.trans present)
  obtain ⟨v, rfl, changed, _⟩ := kill_child_effect args
    (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩) selected present owner
    (group := childTid.toProcessId) (by simpa only [decoded] using groupAt) found
    (by intro eq; have same := congrArg ProcessId.val eq; change childTid.val = 1 at same; omega)
    (by change ((Engine.syscallArguments call.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [positive, idNat]; omega) (by rw [positive, idNat]; exact_mod_cast hi) body
  exact ⟨v, rfl, by simpa only [← decoded] using changed⟩

/-- At a pending kill the monitor identifies a distinct child group and signal 9.
Queuing the signal or committing that group to exit preserves process validity. -/
theorem completed {h s w u} {child tid answers r es}
    (inv : Invariant installed h s w) (mi : MachineInv s) (old : Facts s.external child)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 62)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have init : tid = pid1 := by
    refine Classical.byContradiction (fun childTask => ?_)
    have listed := mi.childCalls.pending_number childTask call
    rw [number] at listed
    exact absurd listed (by decide)
  subst tid
  rw [number] at ran
  apply HandlerResult.complete _ done_
  apply Handles.dispatchAt (handler := Kill.execute) rfl _ ran
  intro out mid body
  obtain ⟨v, rfl, changed⟩ := handlerEffect inv call number body
  exact .returned v (effect (.of_machine mi old) changed)

end ProvableZdr.Gate.Proof.Procs.KillCall
