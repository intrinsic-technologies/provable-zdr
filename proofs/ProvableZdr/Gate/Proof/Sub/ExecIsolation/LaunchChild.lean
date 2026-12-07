import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ChildCallTypes
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.LaunchOther
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ChildQuiet
import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.IO
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Observer
import ProvableZdr.Gate.Proof.Machine.Cut.Arrival
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-!
# `LaunchChildEdges`: an edge of the child outside `/engine`

`launch_child_edges` is `LaunchChildEdges` (`LaunchOther.lean`): an accepted edge of a task other
than PID 1 that is not in `/engine` emits nothing or has the child-edge facts of `child_effect`.
It is `Extra.EngineReplay.acceptedChild` for the child before its `execve` and for the copy of
the gate that reports a failed launch.

Proved here, for every such edge:

* the actor has a task, and it is the active attempt's child (`actor_task`, `active_child`);
* the call, if any, is not `socket` or `kill` (`permittedCall`);
* the monitor stays valid (`child_monitor`) and no clock-overflow record appears
  (`child_overflow`);
* an instruction and a scheduling decision have no socket output and keep the NSM log
  (`Extra.EngineReplay.runFrame`, `scheduleFrame`).

Left as hypotheses, each a fact about the kernel or about another track's history:

* `GateChildHandlers`: the handler of a pending call of this child, and a stage of its exit,
  produce no socket output and keep the NSM log;
* `GateChildResume`: the same for the retry of its blocked call;
* `GateChildMarker`: a `write` of this child is one byte to the attempt's status pipe;
* `GateChildArrival`: the machine cuts and the refinement at the successor of an emitting edge
  (the child's exit).
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection
open Extra.EngineReplay (QuietResult)

/-- A task other than PID 1 is the active attempt's child. -/
theorem active_child {h : List Edge} {s : KernelState} {w : Cursor} {tid : Tid} {task : Task}
    (inv : Invariant installed h s w) (other : tid ≠ pid1)
    (found : s.external.task? tid = some task) :
    ∃ i q, (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧
      q.child = some tid := by
  have out := (inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left other
  rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor] at out
  have active := out.symm
  simp only [Launch.activeChild, Option.bind_eq_some_iff] at active
  obtain ⟨q, ⟨i, a, row⟩, child⟩ := active
  split at child <;> try contradiction
  exact ⟨i, q, a, row, child⟩

/-- The actor of an accepted decision has a task. -/
theorem actor_task {s u : KernelState} {d : Decision} {es : List Event} {tid : Tid}
    (mi : MachineInv s) (act : actor s d = some tid) (step : Engine.step P s d = .next u es) :
    ∃ task, s.external.task? tid = some task := by
  cases d with
  | network id a => simp [actor] at act
  | trigger file answers => simp [actor] at act
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => simp [actor] at act
  | run i =>
    have current : s.external.current = some tid := act
    simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => simp [user] at step
    | some ref => exact ⟨ref.task, LinuxUserProofs.TaskAt.lookup ref.toTaskAt⟩
  | schedule t =>
    obtain rfl : t = tid := Option.some.inj act
    cases found : s.external.task? t with
    | some task => exact ⟨task, rfl⟩
    | none =>
      exfalso
      have gone : s.external.taskAt? t = none := by simp [KernelData.taskAt?, found]
      simp only [Engine.step] at step
      split at step <;> try contradiction
      simp [Engine.schedule, gone, Id.run] at step
  | reply answers =>
    have current : s.external.current = some tid := act
    cases KernelFrame.reply mi step with
    | syscall call r pending =>
      cases Option.some.inj (current.symm.trans call.selected)
      exact ⟨call.task, (pendingSyscall_lookup call).2.1⟩
    | exit r cur found =>
      cases Option.some.inj (current.symm.trans cur)
      exact ⟨_, found⟩
    | start cur found =>
      cases Option.some.inj (current.symm.trans cur)
      exact ⟨_, found⟩
  | resume t answers =>
    obtain rfl : t = tid := Option.some.inj act
    obtain ⟨_, _, task, _, _, _, _, found, _⟩ := (KernelFrame.resume mi step).trace
    exact ⟨task, found⟩

/-- An edge of the active attempt's child adds no clock-overflow record, and the prefix has none
while the attempt has a child. -/
theorem child_overflow {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision}
    {es : List Event} {tid : Tid} {i : Nat} {q : Attempt} (inv : Invariant installed h s w)
    (act : actor s d = some tid) (other : tid ≠ pid1)
    (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (child : q.child = some tid) :
    OverflowCleanup installed (h ++ [⟨s, d, u, es⟩]) u := by
  rintro ⟨e, member, bad⟩
  rcases List.mem_append.mp member with old | last
  · obtain ⟨_, ⟨j, t, _, which, hit, _, _, absent, _⟩, _⟩ := inv.endpoint.overflow ⟨e, old, bad⟩
    cases Option.some.inj (active.symm.trans which)
    cases Option.some.inj (row.symm.trans hit)
    rw [absent] at child
    contradiction
  · obtain rfl := List.mem_singleton.mp last
    obtain ⟨c, _, call, parent, _⟩ := bad
    exact (other ((Option.some.inj ((call_actor call).symm.trans act)).symm.trans parent)).elim

/-- A call of a task other than PID 1 outside `/engine` is not `socket` and not `kill`. -/
theorem child_call_numbers {s u : KernelState} {d : Decision} {es : List Event} {tid : Tid}
    {c : Call} (facts : EdgeFacts installed ⟨s, d, u, es⟩) (act : actor s d = some tid)
    (other : tid ≠ pid1) (gate : engineTurn s d = false)
    (seen : (Edge.mk s d u es).call = some c) : c.tid = tid ∧ c.nr ≠ 41 ∧ c.nr ≠ 62 := by
  have who : c.tid = tid := Option.some.inj ((call_actor seen).symm.trans act)
  subst who
  have outside : ¬((s.external.task? c.tid).bind (fun t => s.external.space? t.space)).bind
      (·.executable) = some 4 := by
    have turn := gate
    simp [engineTurn, act, other] at turn
    simpa using turn
  have allowed := (facts.permitted c seen).1
  change (if c.tid = pid1 then _ else if _ then _ else _) at allowed
  rw [ite_eq_right other, ite_eq_right outside] at allowed
  refine ⟨rfl, ?_, ?_⟩ <;> intro eq <;> rw [eq] at allowed <;> exact absurd allowed (by decide)

/-- Premise (the reporter's write): a completed or retried `write` of the active
attempt's child outside `/engine` is one byte to the attempt's status pipe. -/
def GateChildMarker : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event} {c : Call}
    {i : Nat} {q : Attempt},
    Invariant installed h s w → MachineInv s → engineTurn s d = false → c.tid ≠ pid1 →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → (c.nr = 1 ∨ c.nr = 20) →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some c.tid →
    ∃ f p, (Edge.mk s d u es).callFile c = some f ∧ f.target = .pipe p ∧ q.pipes[2]? = some p ∧
      c.args.arg3 = 1

/-- NEEDS the owner of the cuts at an emitting child edge (the child's exit publishes its
status): the machine cuts and the refinement at the successor. This is the hypothesis
`emittingArrival` of `Extra.EngineReplay.acceptedChild`, for a task outside `/engine`. The edge's
socket and NSM frame (`ChildFrame`) is a premise: with `GateChildMarker` it keeps the monitor
(`child_observe`), which the cuts read. -/
def GateChildArrival : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event} {tid : Tid},
    Invariant installed h s w → MachineInv s → engineTurn s d = false → actor s d = some tid →
    tid ≠ pid1 → Engine.step P s d = .next u es → ChildFrame ⟨s, d, u, es⟩ → Emitting h s d →
    EdgeFacts installed ⟨s, d, u, es⟩ → MachineInv u →
    MachineCuts installed (h ++ [⟨s, d, u, es⟩]) u w ∧
      Refinement installed (h ++ [⟨s, d, u, es⟩]) u w

/-- The socket and NSM frame of an edge of a task other than PID 1 outside `/engine`. -/
theorem child_frame (handlers : GateChildHandlers) (retry : GateChildResume)
    {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event} {tid : Tid}
    (inv : Invariant installed h s w) (mi : MachineInv s) (act : actor s d = some tid)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (step : Engine.step P s d = .next u es) (writes : ChildWritesPipe ⟨s, d, u, es⟩) :
    ChildFrame ⟨s, d, u, es⟩ := by
  cases d with
  | network id a => simp [actor] at act
  | trigger file answers => simp [actor] at act
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => simp [actor] at act
  | run i => exact Extra.EngineReplay.runFrame mi other act step
  | schedule t => exact Extra.EngineReplay.scheduleFrame mi step
  | reply answers =>
    have current : s.external.current = some tid := act
    obtain ⟨syscall, exit⟩ := handlers inv mi other gate current step writes
    exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.IO
      ProvableZdr.Gate.Proof.Extra.EngineReplay.replyFrame) mi
      inv.sourceFacts.extra.prefixRest.noStarting current step syscall exit
  | resume t answers =>
    obtain rfl : t = tid := Option.some.inj act
    obtain ⟨out, log⟩ := retry inv mi other gate step writes
    exact .other out log

/-- The monitor stays valid across an edge of a task other than PID 1 outside `/engine`. -/
theorem child_monitor (marker : GateChildMarker)
    {h : List Edge} {s u : KernelState} {w : Cursor} {d : Decision} {es : List Event} {tid : Tid}
    (inv : Invariant installed h s w) (mi : MachineInv s) (frame : ChildFrame ⟨s, d, u, es⟩)
    (facts : EdgeFacts installed ⟨s, d, u, es⟩) (act : actor s d = some tid) (other : tid ≠ pid1)
    (gate : engineTurn s d = false) (step : Engine.step P s d = .next u es) :
    (monAt installed (h ++ [⟨s, d, u, es⟩])).valid = true := by
  obtain ⟨task, found⟩ := actor_task mi act step
  obtain ⟨i, q, active, row, child⟩ := active_child inv other found
  obtain ⟨out, log⟩ := frame.isolated
  have same := child_observe inv.endpoint.monitor act other gate out log (fun c seen => by
    obtain ⟨rfl, socket, kill⟩ := child_call_numbers facts act other gate seen
    exact ⟨socket, kill, i, q, active, row, child,
      fun write => marker inv mi gate other step seen write active row child⟩)
  have fold : monAt installed (h ++ [⟨s, d, u, es⟩]) =
      {observe installed (monAt installed h) ⟨s, d, u, es⟩ with
        pos := (monAt installed h).pos + 1} := by
    simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [fold, same]
  exact inv.endpoint.monitor

/-- `LaunchChildEdges` from the four facts. A quiet edge takes the first arm; an emitting edge
has the child-edge facts. -/
theorem launch_child_edges (handlers : GateChildHandlers) (retry : GateChildResume)
    (marker : GateChildMarker) (arrival : GateChildArrival) : LaunchChildEdges := by
  intro h s w d u es tid inv mi net gate act other covered step
  by_cases quiet : NoEmission h s d u es
  · exact .inl quiet
  right
  have outside : childExecutable s tid ≠ some 4 := by
    have turn := gate
    simp [engineTurn, act, other] at turn
    simpa [childExecutable] using turn
  have target := MachineInv.step inv mi step
  have facts := effect_edge_facts inv mi target step
  obtain ⟨task, found⟩ := actor_task mi act step
  obtain ⟨i, q, active, row, child⟩ := active_child inv other found
  have writes : ChildWritesPipe ⟨s, d, u, es⟩ := fun c seen write => by
    have who : c.tid = tid := Option.some.inj ((call_actor seen).symm.trans act)
    obtain ⟨f, p, file, pipe, _, _⟩ := marker inv mi gate (who ▸ other) step seen (.inl write)
      active row (who ▸ child)
    exact ⟨f, p, file, pipe⟩
  have frame := child_frame handlers retry inv mi act other outside step writes
  have cuts := arrival inv mi gate act other step frame (by simpa [Emitting, step] using quiet)
    facts target
  exact ⟨frame,
    fun c seen => (child_call_numbers facts act other gate seen).1 ▸ other,
    facts, child_monitor marker inv mi frame facts act other gate step, cuts.1,
    child_overflow inv act other active row child, cuts.2, target.pid1.pid1Quiet,
    target.pid1.pid1Process, target.pid1.noKvm⟩

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
