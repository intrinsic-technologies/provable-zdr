import ProvableZdr.Gate.Contracts.Cleanup.Wake
import ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry
import LinuxUserProofs.VM.WriteFileReply
import LinuxUserProofs.VM.ReadFile
import LinuxUserProofs.Process.ExitReplay
import ProvableZdr.Gate.TraceProofs.ChildSink
import LinuxUserProofs.Process.PipeVectorTransfer
import ProvableZdr.Gate.Contracts.Launch.Fork
import ProvableZdr.Gate.Proof.Files.Connect
import ProvableZdr.Gate.Contracts.Launch.ForkReplyAnswer
import LinuxUserProofs.VM.ArchPrctl
import LinuxUserProofs.VM.SetTidAddress
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Files.CloseReferences
import ProvableZdr.Gate.Proof.Files.OpenTables
import LinuxUserProofs.Step.Growth.Kill
import ProvableZdr.Gate.Proof.Files.GeneratedFrame
import ProvableZdr.Gate.Contracts.Cleanup.Signals
import LinuxUserProofs.VM.Schedule
import LinuxUserProofs.VM.ExitGroup
import LinuxUserProofs.Process.SignalPrefix
import LinuxUserProofs.Process.SocketProjection
import LinuxUserProofs.VM.Timer
import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Contracts.Attempt.Premises
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

theorem exitEvent_of_notify {k u : KernelData} {answers es pid status}
    (pending : k.notifyingChild = some pid)
    (found : (k.process? pid).bind Process.exitStatus = some status)
    (done : k.notifyParent answers = some (u, es)) : es = [.exit pid status] := by
  unfold KernelData.notifyParent at done
  simp only [pending, found, Option.bind_some, Option.pure_def, Option.bind_eq_bind] at done
  cases answers <;> simp_all [Option.bind] <;> split at done <;> simp_all
  all_goals repeat' first | split at done | contradiction | simp_all

open Contracts.Attempt

theorem trap_range_ne_sigkill {s : KernelState} {task : Task} {trap : Trap} {sig : Nat}
    (sent : (if Signal.pastEndFault s.external task trap then some Signal.SIGBUS
      else Signal.trapSignal trap s) = some sig) (core : Bool) :
    StatusRange (.killed sig core) ∧ sig ≠ Signal.SIGKILL := by
  unfold Signal.trapSignal at sent
  repeat' split at sent
  all_goals first | contradiction | cases sent; simp only [StatusRange]; decide

theorem notification_childEdge {e : Edge} {tid : Tid} {answers}
    (decision : e.decision = .reply answers) (idle : e.before.external.current = none)
    (pending : e.before.external.notifyingChild = some tid.toProcessId) :
    (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge) tid e = true := by
  cases e with
  | mk before decision' after events =>
    dsimp at decision idle pending
    subst decision'
    change (_ || (_ && _)) = true
    simp [idle, pending]

private theorem reached_trace_take {m : Model} {h : List Edge} {s : KernelState}
    (prior : Reached m h s) (ds : List Decision) (n : Nat) :
    Reached m (h ++ (trace s ds).edges.take n) (stateAfter s ((trace s ds).edges.take n)) := by
  induction ds generalizing h s n with
  | nil => simpa [trace, stateAfter]
  | cons d ds ih =>
    cases n with
    | zero => simpa [stateAfter]
    | succ n =>
      cases step : Engine.step P s d with
      | next u es =>
        have more := ih (prior.snoc step) n
        simp only [trace, step, List.take_succ_cons]
        simp only [List.append_assoc, List.singleton_append] at more
        cases eq : (trace u ds).edges.take n <;> rw [eq] at more <;> exact more
      | _ => simpa [trace, step, stateAfter]

theorem reached_of_bootPrefix {m : Model} {h s} (boot : BootPrefix m h s) : Reached m h s := by
  obtain ⟨b, start, ds, n, ok, loaded, rfl, rfl⟩ := boot
  simpa using reached_trace_take (Reached.boot ok loaded) ds n

/-- Once the idle processor owes a parent notification, the very next accepted
decision is a child-selected reply publishing exactly the saved status. -/
theorem pending_exit_step {s u : KernelState} {d es tid status}
    (idle : s.external.current = none) (pending : s.external.notifyingChild = some tid.toProcessId)
    (found : (s.external.process? tid.toProcessId).bind Process.exitStatus = some status)
    (step : Engine.step P s d = .next u es) :
    es = [.exit tid.toProcessId status] ∧
    (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge) tid ⟨s,d,u,es⟩ = true := by
  cases d <;> simp only [Engine.step, idle, pending, Option.isNone_none, Option.isSome_some,
    Bool.and_self, ↓reduceIte] at step <;> try contradiction
  split at step <;> try contradiction
  rename_i next events got
  cases step
  exact ⟨exitEvent_of_notify pending found got, notification_childEdge rfl idle pending⟩

theorem trigger_processFrame {s u file answers es}
    (step : Engine.step P s (.trigger file answers) = .next u es) :
    u.external.processes = s.external.processes ∧ u.external.notifyingChild = s.external.notifyingChild := by
  rcases LinuxUserProofs.VM.engine_trigger_every P s file answers with
    reject | ⟨_, _, _, _, _, _, _, expired, _⟩
  · rw [reject] at step
    contradiction
  · rw [expired] at step
    cases step
    exact ⟨rfl, rfl⟩

theorem reapExternal_processFrame {s u pid es}
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    u.external.processes = s.external.processes.erase pid ∧
    u.external.notifyingChild = s.external.notifyingChild := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i next got
  cases step
  unfold KernelData.reapExternal at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
  obtain ⟨_, _, _, _, rfl⟩ := got
  exact ⟨rfl, rfl⟩

/-- The event witness remains attached to a process as long as that process
is present at each new endpoint. Indices are absolute in the boot history. -/
def RecordedExit (h : List Edge) (tid : Tid) (st : ExitStatus) : Prop :=
  ∃ (k : Nat) (e : Edge), h[k]? = some e ∧ Event.exit tid.toProcessId st ∈ e.events ∧
    (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge) tid e = true ∧
    ∀ (j : Nat) (x : Edge), k ≤ j → h[j]? = some x →
      (x.after.external.process? tid.toProcessId).isSome = true

theorem RecordedExit.snoc {h tid st} {e : Edge} (past : RecordedExit h tid st)
    (present : (e.after.external.process? tid.toProcessId).isSome = true) :
    RecordedExit (h ++ [e]) tid st := by
  obtain ⟨k, old, atK, event, child, retained⟩ := past
  have hk := List.getElem?_eq_some_iff.mp atK
  refine ⟨k, old, ?_, event, child, ?_⟩
  · rwa [List.getElem?_append_left hk.1]
  · intro j x below position
    by_cases hj : j < h.length
    · rw [List.getElem?_append_left hj] at position
      exact retained j x below position
    · rw [List.getElem?_append_right (by omega)] at position
      cases n : j - h.length <;> simp [n] at position
      subst x
      exact present

theorem RecordedExit.last {h : List Edge} {tid : Tid} {st} {e : Edge}
    (event : Event.exit tid.toProcessId st ∈ e.events)
    (child : (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge) tid e = true)
    (present : (e.after.external.process? tid.toProcessId).isSome = true) :
    RecordedExit (h ++ [e]) tid st := by
  refine ⟨h.length, e, by simp, event, child, ?_⟩
  intro j x hj position
  rw [List.getElem?_append_right hj] at position
  cases n : j - h.length <;> simp [n] at position
  subst x
  exact present

def ExitHistory (h : List Edge) (s : KernelState) : Prop :=
  ∀ (tid : Tid) (p : Process) (st : ExitStatus), s.external.process? tid.toProcessId = some p →
    p.exitStatus = some st → StatusRange st ∧
      ((s.external.current = none ∧ s.external.notifyingChild = some tid.toProcessId) ∨ RecordedExit h tid st)

theorem exitHistory_boot {b s} (loaded : sBoot installed gateElf b = some s) :
    ExitHistory [] s := by
  intro tid p st found published
  rw [(ProcessDomain.boot loaded).allGroupsLive (boot_pid1_process loaded).1 found] at published
  contradiction

private theorem noPending_of_nonReply {s u d es}
    (other : ∀ answers, d ≠ .reply answers) (step : Engine.step P s d = .next u es) :
    ∀ pid, s.external.current = none → s.external.notifyingChild ≠ some pid := by
  intro pid idle pending
  simp only [Engine.step, idle, pending, Option.isNone_none, Option.isSome_some, Bool.and_self, ↓reduceIte] at step
  cases d <;> first | contradiction | exact other _ rfl

private theorem exitHistory_of_preserved {h : List Edge} {e : Edge}
    (prior : ExitHistory h e.before)
    (process : ∀ pid p, e.after.external.process? pid = some p → e.before.external.process? pid = some p)
    (available : ∀ pid, e.before.external.current = none → e.before.external.notifyingChild ≠ some pid) :
    ExitHistory (h ++ [e]) e.after := by
  intro tid p st found published
  obtain ⟨range, wait | recorded⟩ := prior tid p st (process _ _ found) published
  · exact (available _ wait.1 wait.2).elim
  · exact ⟨range, .inr (recorded.snoc (Option.isSome_of_eq_some found))⟩

theorem exitHistory_network {h s u id event es} (prior : ExitHistory h s)
    (step : Engine.step P s (.network id event) = .next u es) :
    ExitHistory (h ++ [⟨s, .network id event, u, es⟩]) u := by
  have same := congrArg EngineSocketView.machine (network_view step)
  apply exitHistory_of_preserved prior
  · intro pid p found
    exact (congrArg (fun k : KernelState => k.external.process? pid) same).symm.trans found
  · exact noPending_of_nonReply (fun _ => by intro eq; contradiction) step

theorem exitHistory_trigger {h s u file answers es} (prior : ExitHistory h s)
    (step : Engine.step P s (.trigger file answers) = .next u es) :
    ExitHistory (h ++ [⟨s, .trigger file answers, u, es⟩]) u := by
  obtain ⟨groups, pending⟩ := trigger_processFrame step
  apply exitHistory_of_preserved prior _ (noPending_of_nonReply (fun _ => by intro eq; contradiction) step)
  intro pid p found
  simpa only [KernelData.process?, groups] using found

theorem exitHistory_reap {h s u pid es} (prior : ExitHistory h s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    ExitHistory (h ++ [⟨s, .reapExternal pid, u, es⟩]) u := by
  obtain ⟨groups, pending⟩ := reapExternal_processFrame step
  apply exitHistory_of_preserved prior _ (noPending_of_nonReply (fun _ => by intro eq; contradiction) step)
  intro other p found
  change u.external.processes[other]? = some p at found
  rw [groups, Std.TreeMap.getElem?_erase] at found
  split at found <;> first | contradiction | exact found

/-- Reduce the frozen exit premise to the four task decisions. The three
environment decisions and the empty boot prefix are discharged here. -/
theorem exitProvenance_of_taskSteps
    (taskStep : ∀ {h s d u es}, Reached installed h s →
      (match d with | .run _ | .reply _ | .resume .. | .schedule _ => True | _ => False) →
      Engine.step P s d = .next u es → PermittedCalls installed (h ++ [⟨s,d,u,es⟩]) →
      ExitHistory h s → ExitHistory (h ++ [⟨s,d,u,es⟩]) u) :
    ExitProvenance installed := by
  intro h s boot calls
  have reached := reached_of_bootPrefix boot
  suffices ExitHistory h s from this
  clear boot
  induction reached with
  | boot _ loaded => exact exitHistory_boot loaded
  | @snoc hist before d after es prior step ih =>
    have past := ih (fun e he => calls e (List.mem_append_left _ he))
    cases d <;> first
      | exact exitHistory_trigger past step
      | exact exitHistory_network past step
      | exact exitHistory_reap past step
      | exact LinuxLemmas.externalPipeEnd_elim step
      | exact taskStep prior trivial step calls past

/-- Signal selection returns an entry that already existed in the queue. -/
theorem nextSignal_mem {task : Task} {queue : List Signal.Info} {info : Signal.Info}
    (picked : task.nextSignal? queue = some info) : info ∈ queue := by
  let choose := fun (best : Option Signal.Info) (i : Signal.Info) => match best with
    | some lowest => if i.number < lowest.number then some i else some lowest
    | none => some i
  have scan (xs : List Signal.Info) (best : Option Signal.Info)
      (found : xs.foldl choose best = some info) : best = some info ∨ info ∈ xs := by
    induction xs generalizing best with
    | nil => exact .inl found
    | cons i tail ih =>
      rcases ih _ found with selected | later
      · cases best <;> simp only [choose] at selected
        · exact .inr (List.mem_cons.mpr (.inl (Option.some.inj selected).symm))
        · split at selected
          · exact .inr (List.mem_cons.mpr (.inl (Option.some.inj selected).symm))
          · exact .inl selected
      · exact .inr (.tail _ later)
  unfold Task.nextSignal? at picked
  dsimp only at picked
  rcases scan _ none picked with bad | member
  · contradiction
  · split at member
    · exact (List.mem_filter.mp member).1
    · exact (List.mem_filter.mp (List.mem_filter.mp member).1).1

private theorem success_at_takeWhile {α} (test : α → Bool) (xs : List α) {x : α}
    (atCut : xs[(xs.takeWhile fun y => !test y).length]? = some x) : test x = true := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases yes : test y
    · exact ih (by simpa [List.takeWhile_cons, yes] using atCut)
    · simp [yes] at atCut
      exact atCut ▸ yes

set_option quotPrecheck false
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
local notation "Delivered" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill
local notation "Alive" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive

/-- Recover the successful syscall and the delivery event at their actual
indices, including the case where both observations occur on the same edge. -/
theorem deadlinePrefix_witnesses {tid : Tid} {edges cut : List Edge}
    (found : deadlinePrefix tid edges = some cut) :
    ∃ i send deliver, i ≤ cut.length ∧ edges[i]? = some send ∧ KillCall tid send = true ∧
      Alive tid send.before = true ∧ edges[cut.length]? = some deliver ∧ Delivered tid deliver = true := by
  unfold deadlinePrefix at found
  dsimp only at found
  generalize beforeEq : edges.takeWhile _ = before at found
  generalize restEq : edges.drop before.length = rest at found
  generalize waitEq : rest.takeWhile _ = waitEdges at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
  obtain ⟨send, sent, _, alive, deliver, atDelivery, _, _, rfl⟩ := found
  have sendAt : edges[before.length]? = some send := by
    rw [← restEq, List.head?_drop] at sent
    exact sent
  refine ⟨before.length, send, deliver, by simp, sendAt, ?_, ?_, ?_, ?_⟩
  · exact success_at_takeWhile (KillCall tid) edges (beforeEq ▸ sendAt)
  · by_cases yes : Alive tid send.before = true
    · exact yes
    · simp [guard, yes] at alive
  · rw [← restEq, List.getElem?_drop] at atDelivery
    simpa only [List.length_append] using atDelivery
  · exact success_at_takeWhile (Delivered tid) rest (waitEq ▸ atDelivery)

open LinuxUserProofs.TwoProcessFrame

open LinuxUser.Syscalls

/-- Neither a successful allocation nor allocation failure changes the number
of the signal being queued. This also covers unallocated SIGKILL entries. -/
theorem queueEntry_number {sender senderPid target uid signal code} {ctx next : Context} {info}
    (got : (SendSignal.queueEntry sender senderPid target uid signal code).run ctx =
      .ok (.ok info, next)) : info.number = signal := by
  let exhausted := !(decide (signal < Signal.SIGRTMIN) && code == Signal.SI_USER) &&
    (target.limits.limit RLIMIT_SIGPENDING).toOption.any fun limit =>
      SendSignal.chargedEntries ctx.kernel uid ≥ limit.soft.toNat
  cases kill : signal == Signal.SIGKILL <;>
    cases full : exhausted <;>
    cases realtime : decide (signal ≥ Signal.SIGRTMIN) && code == Signal.SI_TKILL <;>
    simp only [exhausted] at full <;>
    simp only [SendSignal.queueEntry, kill, full, realtime, Bool.false_eq_true,
      ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure] at got
  all_goals first | cases got; rfl | contradiction | (solve | simp [Pure.pure, Except.pure] at got) |
    (cases reply : SendSignal.QueueAllocation.read.run ctx with
      | error err => rw [reply] at got; contradiction
      | ok pair =>
        obtain ⟨flag, after⟩ := pair
        cases flag <;> rw [reply] at got <;> cases got <;> rfl)

private def KeepsPublished (k u : KernelData) : Prop :=
  ∀ q st, (u.process? q).bind Process.exitStatus = some st →
    (k.process? q).bind Process.exitStatus = some st

private theorem keeps_modify {k : KernelData} {pid} {f : Process → Process}
    (same : ∀ p, (f p).exitStatus = p.exitStatus) : KeepsPublished k (k.modifyProcess pid f) := by
  intro q st got
  change ((k.processes.modify pid f)[q]?).bind Process.exitStatus = some st at got
  rw [Std.TreeMap.getElem?_modify] at got
  split at got
  · rename_i eq
    have lookup : k.processes[pid]? = k.processes[q]? :=
      Std.TreeMap.getElem?_congr eq
    obtain ⟨p, hp, pub⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨old, h, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact Option.bind_eq_some_iff.mpr ⟨old, lookup.symm.trans h, (same old).symm.trans pub⟩
  · exact got

private theorem keeps_reap (k : KernelData) (pid : ProcessId) : KeepsPublished k (k.reapProcess pid) := by
  intro q st got
  change ((k.processes.erase pid)[q]?).bind Process.exitStatus = some st at got
  rw [Std.TreeMap.getElem?_erase] at got
  split at got <;> first | contradiction | exact got

private theorem keeps_wake (k : KernelData) (pid : ProcessId) (tid : Tid) (sig : Nat) :
    KeepsPublished k (k.wakeForSignal pid tid sig).1 := by
  simp only [KernelData.wakeForSignal, Id.run, pure]
  repeat' split
  all_goals first | exact fun _ _ h => h | (rename_i t _ _; exact keeps_modify (k := k) (pid := pid) (f := fun p => {p with signalTarget := some t}) (fun _ => rfl))

private theorem keeps_queueNotification {k u : KernelData} {pid flag answers rest}
    (done : k.queueParentNotification pid flag answers = some (u, rest)) : KeepsPublished k u := by
  unfold KernelData.queueParentNotification at done
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at done
  obtain ⟨child, hc, notify, hn, owner, ho, task, ht, parent, hp, leader, hl, result⟩ := done
  have finish (info : Signal.Info) (dump : Option Bool) (auto : Bool) :
      let woken := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
      let notified := woken.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending ++ [info]}
      let recorded := notified.modifyProcess pid fun p => {p with coreDumped := dump}
      KeepsPublished k (if auto then recorded.reapProcess pid else recorded) := by
    dsimp only
    intro q st published
    apply keeps_wake k task.process owner Signal.SIGCHLD q st
    apply keeps_modify (pid := task.process) (f := fun p => {p with sharedPending := p.sharedPending ++ [info]}) (fun _ => rfl) q st
    apply keeps_modify (pid := pid) (f := fun p => {p with coreDumped := dump}) (fun _ => rfl) q st
    cases auto
    · exact published
    · exact keeps_reap _ _ q st published
  split at result <;>
    simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at result
  all_goals repeat' first | obtain ⟨_, _, result⟩ := result | split at result
  all_goals first | exact finish _ _ _ | contradiction | (cases result; exact finish _ _ _)

/-- These are the two kernel fields read by ExitHistory. -/
def processView (k : KernelData) := (k.processes, k.notifyingChild)

/-- The process projection required of a single generated machine successor. -/
def GeneratedProcessFrame : Prop := ∀ (s u : KernelState) (tsc : BitVec 64) (fault : Bool),
  letI : X86.Machine.Bindings := {P.bindings with timestamp := fun {_} => ⟨pure tsc⟩}
  X86.Machine.step s (Attempt.translation fault) Attempt.delivery {} = some (.next u) →
    processView s.external = processView u.external

private theorem repaired {k u : KernelData} {tid trap}
    (ran : Attempt.repairWrite? k tid trap = some u) : processView k = processView u := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, t, _, _, _, _, _, after, copy, rfl⟩ := ran
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨_, _, pair, _, eq⟩ := copy
  cases pair
  cases eq
  rfl

private theorem stack_frame {k u : KernelData} {tid trap fails}
    (ran : Attempt.growStack? k tid trap fails = some u) : processView k = processView u := by
  unfold Attempt.growStack? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ran
  obtain ⟨_, _, t, _, tail⟩ := ran
  split at tail <;> try contradiction
  cases Option.some.inj tail
  unfold StackGrowth.grow
  split <;> rfl

private def attemptedState : Attempt.Result → Option KernelState
  | .completed s | .syscall s | .trap _ s => some s
  | .gap _ | .reject => none

private theorem classified {s u : KernelState} {tid}
    (found : attemptedState (Attempt.classify tid s) = some u) : s = u := by
  unfold Attempt.classify at found
  repeat' first | exact Option.some.inj found | contradiction | split at found

open LinuxUserProofs in
private theorem restarting_frame (generated : GeneratedProcessFrame) (tid : Tid) (tsc : BitVec 64)
    (fault : Bool) (fuel : Nat) (s u : KernelState) (fail : Option Nat) (bits : List Bool)
    (found : attemptedState (Attempt.runRestarting P tid tsc fault fail (fun _ _ => {}) fuel bits s) = some u) :
    processView s.external = processView u.external := by
  induction fuel generalizing s fail bits with
  | zero => contradiction
  | succ fuel ih =>
    rw [Attempt.runRestarting] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    rename_i after executed
    have first : processView s.external = processView after.external :=
      generated (attemptState s bits) after tsc fault executed
    cases k : Attempt.classify tid after with
    | reject => simp [k,attemptedState] at found
    | gap g => simp [k,attemptedState] at found
    | completed v =>
      have eq := classified (tid := tid) (s := after) (u := v) (by simp [k,attemptedState])
      simp only [k,attemptedState,Option.some.injEq] at found
      exact found ▸ eq ▸ first
    | syscall v =>
      have eq := classified (tid := tid) (s := after) (u := v) (by simp [k,attemptedState])
      simp only [k,attemptedState,Option.some.injEq] at found
      exact found ▸ eq ▸ first
    | trap trap stopped =>
      have eq := classified (tid := tid) (s := after) (u := stopped) (by simp [k,attemptedState])
      subst stopped
      rw [k] at found
      dsimp only at found
      split at found
      · rename_i fixed cow
        exact first.trans ((repaired cow).trans (ih _ _ _ found))
      · split at found
        · rename_i fixed stack
          exact first.trans ((stack_frame stack).trans (ih _ _ _ found))
        · exact Option.some.inj found ▸ first

theorem attempt_processFrame (generated : GeneratedProcessFrame) {s u : KernelState} {tid} (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (found : (Attempt.run P s task i = .completed u) ∨ (Attempt.run P s task i = .syscall u) ∨
      (∃ trap, Attempt.run P s task i = .trap trap u)) : processView s.external = processView u.external := by
  have done_ : attemptedState (Attempt.run P s task i) = some u := by
    rcases found with h | h | ⟨trap,h⟩ <;> simp [h,attemptedState]
  unfold Attempt.run at done_
  split at done_ <;> try contradiction
  exact restarting_frame generated _ _ _ _ _ _ _ _ done_

private theorem retarget_processView (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    processView (k.retargetSignals tid task mask) = processView k := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.forIn_preserves)
      (fun (b : BitVec 64 × KernelData) => processView b.2)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true <;> simp only [wake] <;> rfl

private theorem modify_committed {k : KernelData} {pid q : ProcessId} {f : Process → Process}
    {st : ExitStatus} (was : (k.process? q).bind Process.groupExit = some st)
    (keeps : ∀ p, p.groupExit = some st → (f p).groupExit = some st) :
    ((k.modifyProcess pid f).process? q).bind Process.groupExit = some st := by
  obtain ⟨p, present, committed⟩ := Option.bind_eq_some_iff.mp was
  change ((k.processes.modify pid f)[q]?).bind Process.groupExit = some st
  rw [Std.TreeMap.getElem?_modify]
  split
  · rename_i cmp
    rw [Std.TreeMap.getElem?_congr cmp, show k.processes[q]? = some p from present]
    exact keeps p committed
  · exact Option.bind_eq_some_iff.mpr ⟨p, present, committed⟩

/-- Starting thread exit for any thread and with any requested status preserves
an earlier group-exit commitment, including SIGKILL from an immediate send. -/
theorem beginThread_committed {k : KernelData} {q : ProcessId} {st : ExitStatus}
    (was : (k.process? q).bind Process.groupExit = some st)
    (tid : Tid) (task : Task) (requested : ExitStatus) (entered : Bool) :
    ((Syscalls.Exit.beginThread k tid task requested entered).process? q).bind Process.groupExit = some st := by
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · exact was
  · let store := match task.phase with | .starting _ addr => some addr | _ => none
    let marked := (k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid fun t =>
      Rseq.clear {t with phase := .exiting ⟨requested, .cleanup, store, task.heldWait, entered⟩, pendingSignals := []}
    have groups : marked.processes = k.processes :=
      congrArg Prod.fst (retarget_processView k tid task _)
    have old : (marked.process? q).bind Process.groupExit = some st := by
      simpa only [KernelData.process?, groups] using was
    change ((if !marked.onlyLiveThread tid task.process then marked else marked.modifyProcess task.process
      (fun group => {group with groupExit := group.groupExit <|> some requested})).process? q).bind _ = _
    split
    · exact old
    · apply modify_committed old
      intro p prior
      simp [prior]

/-- Immediately after committing group exit, every thread has been asked to
start its exit work. Even a later fatal signal leaves the first status in force. -/
theorem startGroupExit_commits (k : KernelData) {pid : ProcessId} {p : Process}
    (found : k.process? pid = some p) (requested : ExitStatus) (members : List (Tid × Task)) :
    ((LinuxUserProofs.VM.startGroupExitMembers k pid p requested members).process? pid).bind Process.groupExit =
      some (p.groupExit.getD requested) := by
  let status := p.groupExit.getD requested
  have fold (xs : List (Tid × Task)) (u : KernelData)
      (old : (u.process? pid).bind Process.groupExit = some status) :
      ((xs.foldl (fun v (t, task) => Syscalls.Exit.beginThread v t task status false) u).process? pid).bind
        Process.groupExit = some status := by
    induction xs generalizing u with
    | nil => exact old
    | cons x xs ih => exact ih _ (beginThread_committed old x.1 x.2 status false)
  apply fold
  change ((k.processes.modify pid (fun g => {g with groupExit := some status}))[pid]?).bind _ = _
  rw [Std.TreeMap.getElem?_modify_self, show k.processes[pid]? = some p from found]
  rfl

open LinuxUserProofs.VM

private theorem retarget_taskCount (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    (k.retargetSignals tid task mask).tasks.size = k.tasks.size := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.forIn_preserves)
      (fun (b : BitVec 64 × KernelData) => b.2.tasks.size)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]
        exact Std.TreeMap.size_modify
      · simp only [ite_eq_right wake]; rfl

private theorem beginThread_taskCount (k : KernelData) (tid : Tid) (task : Task) (st : ExitStatus) :
    (Syscalls.Exit.beginThread k tid task st false).tasks.size = k.tasks.size := by
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · rfl
  · try dsimp only
    repeat' split
    all_goals exact Std.TreeMap.size_modify.trans (retarget_taskCount k tid task _)

private theorem group_taskCount (k : KernelData) (pid : ProcessId) (proc : Process) (st : ExitStatus)
    (members : List (Tid × Task)) : (startGroupExitMembers k pid proc st members).tasks.size = k.tasks.size := by
  let status := proc.groupExit.getD st
  have fold (xs : List (Tid × Task)) (u : KernelData) :
      (xs.foldl (fun v (t, task) => Syscalls.Exit.beginThread v t task status false) u).tasks.size = u.tasks.size := by
    induction xs generalizing u with
    | nil => rfl
    | cons x xs ih => exact (ih _).trans (beginThread_taskCount u x.1 x.2 status)
  exact fold _ _

/-- In the joint process run, a fatal signal starts teardown in stages when
at least one task lies outside the group. The same rule covers faults and
scheduled fatal delivery. -/
theorem fatal_with_peer (k : KernelData) {pid : ProcessId} {proc : Process} (st : ExitStatus)
    (found : k.process? pid = some proc) (peer : (k.threadsInOrder pid).length ≠ k.tasks.size)
    (init : pid.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()) :
    Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid st) =
      .ok ⟨.exits, startGroupExitMembers k pid proc st (k.threadsInOrder pid), []⟩ := by
  apply runOutcome_of_run (growths := none) (cpu' := {})
  simp only [Syscalls.Exit.fatal, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.run, Except.bind, Except.pure]
  conv => lhs; arg 2; whnf
  generalize hb : ProcessId.requireNotGlobalInit _ _ = checked
  rw [init] at hb
  subst checked
  conv => lhs; arg 2; whnf
  dsimp only
  conv => lhs; arg 2; whnf
  simp only [found]
  simp only [modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  split
  · rename_i immediate
    have count := beq_iff_eq.mp (Bool.and_eq_true_iff.mp immediate).1
    exact False.elim (peer (count.trans (group_taskCount k pid proc st _)))
  · rfl

private theorem modify_read {α : Type} (read : Process → α) (k : KernelData)
    (pid q : ProcessId) (f : Process → Process) (frame : ∀ p, read (f p) = read p) :
    ((k.modifyProcess pid f).process? q).map read = (k.process? q).map read := by
  change ((k.processes.modify pid f)[q]?).map read = k.processes[q]?.map read
  rw [Std.TreeMap.getElem?_modify]
  split
  · rename_i eq
    rw [Std.TreeMap.getElem?_congr eq]
    cases k.processes[q]? <;> simp [frame]
  · rfl

private theorem beginThread_leader (k : KernelData) (tid : Tid) (task : Task) (st : ExitStatus)
    (q : ProcessId) :
    (((Syscalls.Exit.beginThread k tid task st false).process? q).map Process.leaderExitStatus) =
      (k.process? q).map Process.leaderExitStatus := by
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · rfl
  · let store := match task.phase with | .starting _ addr => some addr | _ => none
    let marked := (k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid fun t =>
      Rseq.clear {t with phase := .exiting ⟨st, .cleanup, store, task.heldWait, false⟩, pendingSignals := []}
    have kept : (marked.process? q).map Process.leaderExitStatus = (k.process? q).map Process.leaderExitStatus :=
      congrArg (fun v => (v.1[q]?).map Process.leaderExitStatus) (retarget_processView k tid task _)
    change ((if !marked.onlyLiveThread tid task.process then marked else marked.modifyProcess task.process
      (fun group => {group with groupExit := group.groupExit <|> some st})).process? q).map _ = _
    split
    · exact kept
    · exact (modify_read Process.leaderExitStatus marked task.process q (fun g => {g with groupExit := g.groupExit <|> some st}) (fun _ => rfl)).trans kept

/-- A staged fatal signal updates groupExit and queues task cleanup. It cannot
publish a new leader status or remove an existing process. -/
theorem startGroupExit_leader (k : KernelData) (pid q : ProcessId) (proc : Process) (st : ExitStatus)
    (members : List (Tid × Task)) :
    ((startGroupExitMembers k pid proc st members).process? q).map Process.leaderExitStatus =
      (k.process? q).map Process.leaderExitStatus := by
  let status := proc.groupExit.getD st
  have fold (xs : List (Tid × Task)) (u : KernelData) :
      ((xs.foldl (fun v (t, task) => Syscalls.Exit.beginThread v t task status false) u).process? q).map
        Process.leaderExitStatus = (u.process? q).map Process.leaderExitStatus := by
    induction xs generalizing u with
    | nil => rfl
    | cons x xs ih => exact (ih _).trans (beginThread_leader u x.1 x.2 status q)
  unfold startGroupExitMembers
  dsimp only
  exact (fold _ _).trans (modify_read Process.leaderExitStatus _ pid q _ (fun _ => rfl))

/-- An unhandled hardware trap in a child, with a task outside its group,
starts group exit and emits only the trap. It preserves a prior commitment. -/
theorem unhandled_child_trap {s : KernelState} {tid : Tid}
    (ref : KernelData.TaskAt s.external tid) (trap : Trap) (growths : List Nat)
    {proc : Process} (found : s.external.process? ref.task.process = some proc)
    (child : ref.task.process ≠ .namespaceInit)
    (peer : (s.external.threadsInOrder ref.task.process).length ≠ s.external.tasks.size)
    (init : ref.task.process.requireNotGlobalInit s.external.hostFacts.nestedPidNamespace = .ok ())
    (covered : Signal.pastEndGap s.external ref.task trap = false) {sig : Nat}
    (signal : (if Signal.pastEndFault s.external ref.task trap then some Signal.SIGBUS
               else Signal.trapSignal trap s) = some sig)
    (unhandled : Engine.forcedHandler proc ref.task sig = none) :
    let k := startGroupExitMembers s.external ref.task.process proc (.killed sig true)
      (s.external.threadsInOrder ref.task.process)
    Engine.trapped P s ref trap growths = .next {s with external := k} [.trap tid trap] ∧
      (k.process? ref.task.process).bind Process.groupExit = some (proc.groupExit.getD (.killed sig true)) ∧
      StatusRange (.killed sig true) ∧ sig ≠ Signal.SIGKILL := by
  refine ⟨?_, startGroupExit_commits _ found _ _, trap_range_ne_sigkill signal true⟩
  simp only [Engine.trapped, found, covered, Bool.false_eq_true, ite_false, signal, unhandled, Id.run]
  change (match Syscalls.runOutcome (s.external.clearUnkillable ref.task.process) []
      (Syscalls.Exit.fatal ref.task.process (.killed sig true)) with
    | .ok r => Step.Result.next {s with external := r.kernel} ([Event.trap tid trap] ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = _
  rw [show s.external.clearUnkillable ref.task.process = s.external by simp [KernelData.clearUnkillable, child]]
  rw [fatal_with_peer _ _ found peer init]
  rfl

private theorem reached_suffix_preserves {m h s} (reach : Reached m h s) (C : KernelState → Prop)
    {i : Nat} {e : Edge} (atI : h[i]? = some e) (first : C e.after)
    (later : ∀ j x, i < j → h[j]? = some x → C x.before → C x.after) : C s := by
  induction reach with
  | boot => simp at atI
  | @snoc hist prev d u es prior step ih =>
    by_cases before : i < hist.length
    · rw [List.getElem?_append_left before] at atI
      apply later hist.length ⟨prev,d,u,es⟩ before (by simp)
      exact ih atI (fun j x hj pos => later j x hj (by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).1]; exact pos))
    · rw [List.getElem?_append_right (by omega)] at atI
      cases n : i - hist.length <;> simp [n] at atI
      subst e
      exact first

/-- For a continuously present child, local delivery and commitment-preservation
facts suffice from the actual delivery edge onward, even when the send was earlier. -/
theorem sigkill_of_deadline_of_frames {m h s} (reach : Reached m h s) {i : Nat} {tid : Tid}
    {p : Process} {st : ExitStatus} (found : s.external.process? tid.toProcessId = some p)
    (pub : p.exitStatus = some st)
    (continuous : ∀ j (x : Edge), i ≤ j → h[j]? = some x →
      (x.after.external.process? tid.toProcessId).isSome = true)
    (cut : (deadlinePrefix tid (h.drop (i+1))).isSome = true)
    (delivery : ∀ j (x : Edge), i < j → h[j]? = some x → Delivered tid x = true →
      (x.after.external.process? tid.toProcessId).isSome = true →
      ∃ core, (x.after.external.process? tid.toProcessId).bind Process.groupExit =
        some (.killed Signal.SIGKILL core))
    (frame : ∀ j (x : Edge) core, i < j → h[j]? = some x →
      (x.after.external.process? tid.toProcessId).isSome = true →
      (x.before.external.process? tid.toProcessId).bind Process.groupExit = some (.killed Signal.SIGKILL core) →
      (x.after.external.process? tid.toProcessId).bind Process.groupExit = some (.killed Signal.SIGKILL core)) :
    ∃ core, st = .killed Signal.SIGKILL core := by
  obtain ⟨prefixEdges, atCut⟩ := Option.isSome_iff_exists.mp cut
  obtain ⟨_, _, deliver, _, _, _, _, atDeliver, observed⟩ := deadlinePrefix_witnesses atCut
  rw [List.getElem?_drop] at atDeliver
  have afterFork : i < i + 1 + prefixEdges.length := by omega
  obtain ⟨core, committed⟩ := delivery _ deliver afterFork atDeliver observed
    (continuous _ _ (by omega) atDeliver)
  have held := reached_suffix_preserves reach
    (fun s => (s.external.process? tid.toProcessId).bind Process.groupExit = some (.killed Signal.SIGKILL core))
    atDeliver committed (fun j x later atJ => frame j x core (by omega) atJ (continuous j x (by omega) atJ))
  simp only [found, Option.bind_some] at held
  unfold Process.exitStatus at pub
  refine ⟨core, ?_⟩
  cases reported : p.leaderExitStatus <;> simp [reported, held] at pub
  exact pub.symm

local notation "FatalStep" => privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep

/-- The engine accepts an exiting syscall only on an idle processor. Its
recorded events and all kernel tables are exactly the handler's outputs. -/
theorem completeSyscall_exits {s u : KernelState} {tid : Tid} {result : Syscalls.Result} {es}
    (outcome : result.outcome = .exits)
    (done : Engine.completeSyscall P s tid result = .next u es) :
    u.external = result.kernel ∧ es = result.events ∧ u.external.current = none := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, outcome] at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  rename_i guard
  cases done
  refine ⟨rfl, rfl, ?_⟩
  cases sel : result.kernel.current <;> first | rfl | simp [sel] at guard

/-- A blocked syscall can park its task or defer an exec. Both paths preserve
the handler's process table and publish exactly its recorded event list. -/
theorem completeSyscall_blocked {s u : KernelState} {tid : Tid} {result : Syscalls.Result} {es}
    (outcome : result.outcome = .blocked)
    (done : Engine.completeSyscall P s tid result = .next u es) :
    processView u.external = processView result.kernel ∧ es = result.events ∧ u.external.current = none := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, outcome] at done
  split at done <;> try contradiction
  split at done
  · cases done
    exact ⟨rfl, rfl, rfl⟩
  · split at done <;> try contradiction
    split at done <;> try contradiction
    cases done
    exact ⟨rfl, rfl, rfl⟩

/-- Remember the first successful live send on this incarnation, and its
immediate delivery. The suffix may contain more cleanup sends. -/
private def FirstKill (tid : Tid) (xs : List Edge) : Prop :=
  ∃ before send tail, xs = before ++ send :: tail ∧
    (∀ x ∈ before, KillCall tid x = false) ∧ KillCall tid send = true ∧
    Alive tid send.before = true ∧ Delivered tid send = true

private theorem firstKill_snoc {tid xs e} (known : FirstKill tid xs) : FirstKill tid (xs ++ [e]) := by
  obtain ⟨before, send, tail, rfl, quiet, hit, live, delivered⟩ := known
  exact ⟨before, send, tail ++ [e], by simp [List.append_assoc], quiet, hit, live, delivered⟩

private theorem firstKill_cut {tid xs} (known : FirstKill tid xs) : (deadlinePrefix tid xs).isSome = true := by
  obtain ⟨before, send, tail, rfl, quiet, hit, live, delivered⟩ := known
  have atSend : deadlinePrefix tid (before ++ send :: tail) = some before :=
    beforeSignalDelivery_immediate (KillCall tid) (fun x => Alive tid x.before)
      (Delivered tid) (fun x => Alive tid x.after) before send tail quiet hit live delivered
  simp only [atSend, Option.isSome_some]

private def Dying (tid : Tid) (s : KernelState) : Bool :=
  (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill) tid s

private theorem fork_suffix_origin {m h s} (reach : Reached m h s) {i : Nat} {fork : Edge} {tid : Tid}
    (atFork : h[i]? = some fork) (fresh : Dying tid fork.after = false)
    (liveStep : ∀ j (e : Edge), i < j → h[j]? = some e → Alive tid e.after = true →
      Alive tid e.before = true ∧ KillCall tid e = false)
    (newKill : ∀ j (e : Edge), i < j → h[j]? = some e → Dying tid e.after = true →
      Dying tid e.before = false → Alive tid e.before = true ∧ KillCall tid e = true ∧ Delivered tid e = true) :
    (Alive tid s = true → ∀ e ∈ h.drop (i+1), KillCall tid e = false) ∧
    (Dying tid s = true → FirstKill tid (h.drop (i+1))) := by
  induction reach with
  | boot => simp at atFork
  | @snoc hist prev d u es prior step ih =>
    let last : Edge := ⟨prev, d, u, es⟩
    by_cases inside : i < hist.length
    · rw [List.getElem?_append_left inside] at atFork
      have oldPos {j : Nat} {e : Edge} (pos : hist[j]? = some e) : (hist ++ [last])[j]? = some e := by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).1]; exact pos
      obtain ⟨quiet, origin⟩ := ih atFork
        (fun j e hj pos => liveStep j e hj (oldPos pos))
        (fun j e hj pos => newKill j e hj (oldPos pos))
      have lastPos : (hist ++ [last])[hist.length]? = some last := by simp
      have length : i+1 ≤ hist.length := by omega
      change (_ → ∀ e ∈ (hist ++ [last]).drop (i+1), _) ∧ (_ → FirstKill tid ((hist ++ [last]).drop (i+1)))
      rw [List.drop_append_of_le_length length]
      constructor
      · intro live e mem
        obtain ⟨before, miss⟩ := liveStep _ last inside lastPos live
        rcases List.mem_append.mp mem with old | endMem
        · exact quiet before e old
        · exact List.mem_singleton.mp endMem ▸ miss
      · intro dying
        cases past : Dying tid prev with
        | true => exact firstKill_snoc (origin past)
        | false =>
          obtain ⟨alive, hit, observed⟩ := newKill _ last inside lastPos dying past
          exact ⟨_, last, [], rfl, quiet alive, hit, alive, observed⟩
    · rw [List.getElem?_append_right (by omega)] at atFork
      cases n : i - hist.length <;> simp [n] at atFork
      subst fork
      have atEnd : i = hist.length := by omega
      subst i
      have cleared : Dying tid u = false := fresh
      simp [cleared]

/-- From a fresh fork, every first transition into SIGKILL must account for its
send. The history induction excludes an earlier kill while the child stayed live. -/
theorem deadline_of_sigkill_of_frames {m h s} (reach : Reached m h s) {i : Nat} {fork : Edge} {tid : Tid}
    (atFork : h[i]? = some fork) (fresh : Dying tid fork.after = false)
    (liveStep : ∀ j (e : Edge), i < j → h[j]? = some e → Alive tid e.after = true →
      Alive tid e.before = true ∧ KillCall tid e = false)
    (newKill : ∀ j (e : Edge), i < j → h[j]? = some e → Dying tid e.after = true →
      Dying tid e.before = false → Alive tid e.before = true ∧ KillCall tid e = true ∧ Delivered tid e = true)
    {p : Process} {core : Bool} (found : s.external.process? tid.toProcessId = some p)
    (published : p.exitStatus = some (.killed Signal.SIGKILL core)) :
    (deadlinePrefix tid (h.drop (i+1))).isSome = true := by
  apply firstKill_cut
  apply (fork_suffix_origin reach atFork fresh liveStep newKill).2
  let killed := fun st => match st with
    | ExitStatus.killed sig _ => sig == Signal.SIGKILL
    | _ => false
  change ((s.external.process? tid.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
    (s.external.task? tid).any (fun t => t.exitWork.any (fun w => killed w.status))) = true
  simp [found, published, killed]

/-- Recover the reached source, accepted decision, and call-policy evidence
needed by a local frame from an arbitrary edge of a permitted boot prefix. -/
theorem localFacts_of_bootPrefix {m h s} (boot : BootPrefix m h s) (allowed : PermittedCalls m h)
    {j : Nat} {e : Edge} (pos : h[j]? = some e) :
    Reached m (h.take j) e.before ∧ Engine.step P e.before e.decision = .next e.after e.events ∧
      PermittedCalls m (h.take j) ∧ (∀ c, e.call = some c → permittedCall m e c) := by
  have reach := reached_of_bootPrefix boot
  have edge : Reached m (h.take j) e.before ∧ Engine.step P e.before e.decision = .next e.after e.events := by
    clear boot allowed
    induction reach with
    | boot => simp at pos
    | @snoc hist before d after log prior accepted ih =>
      by_cases hj : j < hist.length
      · rw [List.getElem?_append_left hj] at pos
        simpa only [List.take_append_of_le_length (Nat.le_of_lt hj)] using ih pos
      · rw [List.getElem?_append_right (by omega)] at pos
        cases n : j - hist.length <;> simp [n] at pos
        subst e
        have atEnd : j = hist.length := by omega
        subst j
        simpa using And.intro prior accepted
  exact ⟨edge.1, edge.2, fun x mem => allowed x (List.mem_of_mem_take mem),
    allowed e (List.mem_of_getElem? pos)⟩

private theorem beginThread_other {k : KernelData} {q : ProcessId} {tid : Tid} {task : Task} {st : ExitStatus}
    (other : compare task.process q ≠ .eq) :
    (Syscalls.Exit.beginThread k tid task st false).process? q = k.process? q ∧
    (Syscalls.Exit.beginThread k tid task st false).notifyingChild = k.notifyingChild := by
  let store := match task.phase with | .starting _ addr => some addr | _ => none
  let marked := (k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid fun t =>
    Rseq.clear {t with phase := .exiting ⟨st, .cleanup, store, task.heldWait, false⟩, pendingSignals := []}
  have table : marked.processes = k.processes := congrArg Prod.fst (retarget_processView k tid task _)
  have notify : marked.notifyingChild = k.notifyingChild := congrArg Prod.snd (retarget_processView k tid task _)
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · exact ⟨rfl, rfl⟩
  · change (if !marked.onlyLiveThread tid task.process then marked else marked.modifyProcess task.process
      (fun g => {g with groupExit := g.groupExit <|> some st})).process? q = _ ∧
      (if !marked.onlyLiveThread tid task.process then marked else marked.modifyProcess task.process
      (fun g => {g with groupExit := g.groupExit <|> some st})).notifyingChild = _
    split <;> constructor
    · simp only [KernelData.process?, table]
    · exact notify
    · simp only [KernelData.process?, KernelData.modifyProcess, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_modify, other, ite_false, table]
    · exact notify

/-- Staged group exit affects only the target process. A zombie retained for a
different parent/child pair keeps its process record and notification slot. -/
theorem startGroupExit_other (k : KernelData) (pid q : ProcessId) (proc : Process) (st : ExitStatus)
    (other : compare pid q ≠ .eq) :
    let after := startGroupExitMembers k pid proc st (k.threadsInOrder pid)
    after.process? q = k.process? q ∧ after.notifyingChild = k.notifyingChild := by
  let status := proc.groupExit.getD st
  have fold (xs : List (Tid × Task)) (u : KernelData) (groups : ∀ x ∈ xs, x.2.process = pid) :
      let after := xs.foldl (fun v (t, task) => Syscalls.Exit.beginThread v t task status false) u
      after.process? q = u.process? q ∧ after.notifyingChild = u.notifyingChild := by
    induction xs generalizing u with
    | nil => exact ⟨rfl, rfl⟩
    | cons x tail ih =>
      have here := groups x List.mem_cons_self
      have one := beginThread_other (k := u) (tid := x.1) (task := x.2) (st := status) (q := q)
        (by simpa only [here] using other)
      have more := ih (Syscalls.Exit.beginThread u x.1 x.2 status false)
        (fun y mem => groups y (List.mem_cons_of_mem _ mem))
      exact ⟨more.1.trans one.1, more.2.trans one.2⟩
  have groups (x) (mem : x ∈ k.threadsInOrder pid) : x.2.process = pid := by
    unfold KernelData.threadsInOrder at mem
    exact beq_iff_eq.mp (List.mem_filter.mp (List.mem_mergeSort.mp mem)).2
  unfold startGroupExitMembers
  dsimp only
  apply And.intro
  · apply (fold _ _ groups).1.trans
    simp only [KernelData.process?, KernelData.modifyProcess, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify, other, ite_false]
  · exact (fold _ _ groups).2

open Syscalls in
theorem fork_handler_tables_and_signals {k : KernelData} {entry : SyscallEntry} {parent : Task} {owner : Tid}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some owner) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit) (fresh : k.pidInUse ⟨id⟩ = false)
    (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    (∀ q : ProcessId, (⟨id⟩ : Tid).toProcessId ≠ q → last.kernel.process? q = k.process? q) ∧
    ( ((last.kernel.process? (⟨id⟩ : Tid).toProcessId).map Process.signalActions = some proc.signalActions) ∧
    ((last.kernel.task? ⟨id⟩).any (fun t => t.pendingSignals.isEmpty && !t.sharedSignalWake &&
      t.blockedSignals == parent.blockedSignals && t.seccompFilters.isEmpty == parent.seccompFilters.isEmpty) = true ∧
      (last.kernel.process? (⟨id⟩ : Tid).toProcessId).any (fun g => g.sharedPending.isEmpty) = true) ∧
    (last.kernel.current = k.current ∧ last.kernel.openFiles = k.openFiles ∧ last.kernel.drivers.kvm = k.drivers.kvm) ∧
    (∀ q : Tid, (⟨id⟩ : Tid) ≠ q → last.kernel.task? q =
      if owner = q then (k.task? q).map forkSettled else k.task? q) ∧
    (last.kernel.process? (⟨id⟩ : Tid).toProcessId).any
      (fun p => p.groupExit.isSome || p.leaderExitStatus.isSome) = false ∧
    (last.kernel.task? ⟨id⟩).any (fun t => t.exitWork.isSome) = false) := by
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change (Clone.execute args).run _ = _ at ran
  have fork : args.isFork = true := by decide +kernel
  have flag (f : BitVec 32) (member : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide +kernel
  have stack : (args.stack != 0) = false := by decide +kernel
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute, fork, flag, flags, stack,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at ran
  simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,
    getFsContext,getCurrent,setKernel,
    task,phase,process,vm,table,context,cur,spec,pure,StateT.pure,Except.pure,
    bind,StateT.bind,Except.bind,StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,
    StateT.get,StateT.set,StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,
    throw,MonadExceptOf.throw] at ran
  split at ran
  · contradiction
  · rename_i r read
    obtain ⟨choice, ctx⟩ := r
    obtain ⟨same, value⟩ := clone_choice_read read
    obtain ⟨kc, ac, ec, gc, cc⟩ := ctx
    cases (congrArg Context.kernel same : kc = k)
    cases choice with
    | failed error allowed =>
      -- A TID answer is not a failure: an error result is negative and the TID is above 1.
      simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      have negative : error.result.toInt < 0 := by
        change (BitVec.ofInt 64 (-(error.val : Int))).toInt < 0
        obtain ⟨elo, ehi⟩ := error.property
        rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
        omega
      have positive : (BitVec.ofNat 64 id).toInt = (id : Int) := by
        unfold pidMaxLimit at hi
        rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
      rw [ran.1, positive] at negative
      omega
    | created tid valid unused copied =>
      have head := value tid valid unused copied rfl
      obtain ⟨tv⟩ := tid
      simp only [List.cons.injEq, Answer.value.injEq] at head
      obtain ⟨rfl, -⟩ := head
      simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,cur,
        getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
        StateT.set,set,MonadStateOf.set] at ran
      first | obtain ⟨-, rfl⟩ := ran | subst ran
      constructor
      · intro q different
        simp [KernelData.process?,KernelData.setTask,KernelData.modifyTask,Id.run,
          Std.TreeMap.getElem?_insert,different]
      case right =>
        refine ⟨by simp [KernelData.process?, KernelData.setTask, KernelData.modifyTask, Id.run], ?_⟩
        constructor
        · constructor
          · simp [KernelData.task?, KernelData.setTask, KernelData.modifyTask, Id.run, Rseq.onFork]
          · simp [KernelData.process?, KernelData.setTask, KernelData.modifyTask, Id.run]
        case right =>
          refine ⟨by simp [KernelData.setTask, KernelData.modifyTask, Id.run, cur], ?_⟩
          constructor
          · -- `copy_process` clears the caller's `PF_NPROC_EXCEEDED` (`forkSettled`); other rows are kept.
            intro q different
            have cmp : compare (⟨id⟩ : Tid) q ≠ .eq := fun h => different (Std.LawfulEqCmp.eq_of_compare h)
            simp only [KernelData.task?, KernelData.setTask, KernelData.modifyTask, Id.run,
              Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, cmp, different, reduceIte,
              Std.TreeMap.getElem?_modify, Std.compare_eq_iff_eq]
            split
            · rename_i same; subst same; rfl
            · rfl
          constructor
          · simp [KernelData.process?, KernelData.setTask, KernelData.modifyTask, Id.run]
          · simp [KernelData.task?, KernelData.setTask, KernelData.modifyTask, Id.run, Rseq.onFork,
              Task.exitWork]

open Syscalls in
theorem fork_handler_signal_inheritance {k : KernelData} {entry : SyscallEntry} {parent : Task} {owner : Tid}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some owner) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit) (fresh : k.pidInUse ⟨id⟩ = false)
    (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    ((last.kernel.process? (⟨id⟩ : Tid).toProcessId).map Process.signalActions = some proc.signalActions) ∧
    ((last.kernel.task? ⟨id⟩).any (fun t => t.pendingSignals.isEmpty && !t.sharedSignalWake &&
      t.blockedSignals == parent.blockedSignals && t.seccompFilters.isEmpty == parent.seccompFilters.isEmpty) = true ∧
      (last.kernel.process? (⟨id⟩ : Tid).toProcessId).any (fun g => g.sharedPending.isEmpty) = true) ∧
    (last.kernel.current = k.current ∧ last.kernel.openFiles = k.openFiles ∧ last.kernel.drivers.kvm = k.drivers.kvm) ∧
    (∀ q : Tid, (⟨id⟩ : Tid) ≠ q → last.kernel.task? q =
      if owner = q then (k.task? q).map forkSettled else k.task? q) ∧
    (last.kernel.process? (⟨id⟩ : Tid).toProcessId).any
      (fun p => p.groupExit.isSome || p.leaderExitStatus.isSome) = false ∧
    (last.kernel.task? ⟨id⟩).any (fun t => t.exitWork.isSome) = false :=
  (fork_handler_tables_and_signals cur task phase process vm table context spec id lo hi fresh rest cpu ran).2

open Syscalls in
theorem fork_handler_signal_state {k : KernelData} {entry : SyscallEntry} {parent : Task} {owner : Tid}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some owner) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit) (fresh : k.pidInUse ⟨id⟩ = false)
    (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    ((last.kernel.task? ⟨id⟩).any (fun t => t.pendingSignals.isEmpty && !t.sharedSignalWake &&
      t.blockedSignals == parent.blockedSignals && t.seccompFilters.isEmpty == parent.seccompFilters.isEmpty) = true ∧
      (last.kernel.process? (⟨id⟩ : Tid).toProcessId).any (fun g => g.sharedPending.isEmpty) = true) ∧
    (last.kernel.current = k.current ∧ last.kernel.openFiles = k.openFiles ∧ last.kernel.drivers.kvm = k.drivers.kvm) ∧
    (∀ q : Tid, (⟨id⟩ : Tid) ≠ q → last.kernel.task? q =
      if owner = q then (k.task? q).map forkSettled else k.task? q) ∧
    (last.kernel.process? (⟨id⟩ : Tid).toProcessId).any
      (fun p => p.groupExit.isSome || p.leaderExitStatus.isSome) = false ∧
    (last.kernel.task? ⟨id⟩).any (fun t => t.exitWork.isSome) = false := by
  exact (fork_handler_signal_inheritance cur task phase process vm table context spec id lo hi fresh rest cpu ran).2

open Syscalls in
theorem fork_handler_kernel {k : KernelData} {entry : SyscallEntry} {parent : Task} {owner : Tid}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some owner) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit) (fresh : k.pidInUse ⟨id⟩ = false)
    (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    (last.kernel.current = k.current ∧ last.kernel.openFiles = k.openFiles ∧ last.kernel.drivers.kvm = k.drivers.kvm) ∧
    (∀ q : Tid, (⟨id⟩ : Tid) ≠ q → last.kernel.task? q =
      if owner = q then (k.task? q).map forkSettled else k.task? q) ∧
    (last.kernel.process? (⟨id⟩ : Tid).toProcessId).any
      (fun p => p.groupExit.isSome || p.leaderExitStatus.isSome) = false ∧
    (last.kernel.task? ⟨id⟩).any (fun t => t.exitWork.isSome) = false :=
  (fork_handler_signal_state cur task phase process vm table context spec id lo hi fresh rest cpu ran).2

private def exitTables (k : KernelData) := (processView k, k.tasks)

private theorem filePage_tables {k u : KernelData} {id page} (copy : k.copyFilePage id page = some u) :
    exitTables u = exitTables k := by
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨_, _, pair, _, eq⟩ := copy
  cases pair
  cases eq
  rfl

private theorem filePages_tables (k : KernelData) (id : AddressSpaceId) (addr len : Nat) :
    exitTables (k.copyFilePages id addr len) = exitTables k := by
  have go (fuel : Nat) (page : Nat) (u : KernelData) :
      exitTables (KernelData.copyFilePages.go id u page fuel) = exitTables u := by
    induction fuel generalizing u page with
    | zero => rfl
    | succ fuel ih =>
      rw [KernelData.copyFilePages.go]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      rw [ih]
      cases cp : u.copyFilePage id page with
      | none => rfl
      | some next => exact filePage_tables cp
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply go

/-- Copying arbitrary bytes to user memory may replace private backing pages.
It preserves every task, process and pending child notification. -/
theorem copyToUser_exitTables {k u : KernelData} {addr bytes}
    (copy : k.copyToUser addr bytes = some u) : exitTables u = exitTables k := by
  unfold KernelData.copyToUser at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨t, _, _, _, _, _, rfl⟩ := copy
  exact filePages_tables k t.space addr bytes.length

local notation "WriteRseqFields" => privconst% LinuxUser.Rseq LinuxUser.Rseq.writeIdFields
local notation "RseqFault" => privconst% LinuxUser.Rseq LinuxUser.Rseq.faultStop

private theorem rseq_fields_tables {k u : KernelData} {base cpu}
    (written : WriteRseqFields k base cpu = .ok u) : exitTables u = exitTables k := by
  let write := fun (v : KernelData) (pair : BitVec 64 × BitVec 32) => do
    let some next := v.copyToUser (base + pair.1).toNat (littleEndianBytes pair.2.toNat 4)
      | throw RseqFault
    pure (f := Except Stop) next
  have fold (xs : List (BitVec 64 × BitVec 32)) (v : KernelData)
      (done : xs.foldlM write v = .ok u) : exitTables u = exitTables v := by
    induction xs generalizing v with
    | nil => cases done; rfl
    | cons x tail ih =>
      change ((write v x).bind (fun mid => tail.foldlM write mid)) = _ at done
      cases copy : v.copyToUser (base + x.1).toNat (littleEndianBytes x.2.toNat 4) with
      | none => simp only [write, copy, throw, Except.bind] at done
                contradiction
      | some mid =>
        apply (ih mid _).trans (copyToUser_exitTables copy)
        simpa only [write, copy, pure, Except.pure, Except.bind] using done
  exact fold _ k written

/-- Rseq return-to-user may write memory or clear its caller's notification.
Every other task and the entire process table are preserved. -/
theorem rseq_refresh_other {k u : KernelData} {tid q : Tid} (other : tid ≠ q)
    (refreshed : Rseq.refresh k tid = .ok u) :
    processView u = processView k ∧ u.task? q = k.task? q := by
  have update (mid : KernelData) (f : Task → Task) (same : exitTables mid = exitTables k) :
      processView (mid.modifyTask tid f) = processView k ∧ (mid.modifyTask tid f).task? q = k.task? q := by
    refine ⟨congrArg Prod.fst same, ?_⟩
    rw [LinuxUserProofs.task?_modifyTask, if_neg other]
    simp only [KernelData.task?, show mid.tasks = k.tasks from congrArg Prod.snd same]
  unfold Rseq.refresh at refreshed
  split at refreshed
  · split at refreshed
    · rename_i registration registered
      cases wr : WriteRseqFields k registration.address k.processor with
      | error err =>
        simp only [wr, bind, Except.bind, pure, Except.pure, throw] at refreshed
        repeat' first | contradiction | split at refreshed
      | ok mid =>
        have post : ∀ v, (Except.ok (ε := Stop) (mid.modifyTask tid (fun t => { t with rseqNotify := false }))) =
            .ok v → processView v = processView k ∧ v.task? q = k.task? q := by
          intro v eq
          cases eq
          exact update mid _ (rseq_fields_tables wr)
        apply post
        simp only [wr, bind, Except.bind, pure, Except.pure, throw] at refreshed
        repeat' first | exact refreshed | contradiction | split at refreshed
    · split at refreshed <;> cases refreshed
      · exact update k _ rfl
      · exact ⟨rfl,rfl⟩
  · cases refreshed
    exact ⟨rfl,rfl⟩

theorem quiet_delivery_other {s u : KernelState} {tid q : Tid} {events after}
    (other : tid ≠ q) (quiet : (s.external.task? tid).all (fun t => !t.signalPending))
    (done : Engine.deliverSignals P s tid events = .next u after) :
    processView u.external = processView s.external ∧ u.external.task? q = s.external.task? q := by
  have guard : Engine.deliverSignals P s tid events = Rseq.onUserReturn tid (.next s events) := by
    unfold Engine.deliverSignals
    cases found : s.external.task? tid with
    | none => rfl
    | some task =>
      have off : task.signalPending = false := by simpa [found] using quiet
      simp only [off, Bool.false_eq_true, ite_false]
      rfl
  rw [guard] at done
  simp only [Rseq.onUserReturn] at done
  cases refreshed : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [refreshed] at done; cases stop <;> contradiction
  | ok next =>
    rw [refreshed] at done
    cases done
    unfold Rseq.refreshIfNotified at refreshed
    split at refreshed
    · exact rseq_refresh_other other refreshed
    · cases refreshed; exact ⟨rfl,rfl⟩

/-- A returning syscall with no pending signal or rseq refresh updates only the
caller's task entry. In particular it preserves the new child's fork state. -/
theorem completeSyscall_signalQuiet_other {s u : KernelState} {owner tid : Tid} {r : Syscalls.Result}
    {value es} (out : r.outcome = .returns value) (other : compare owner tid ≠ .eq)
    (quiet : (r.kernel.task? owner).all (fun t => !t.signalPending) = true)
    (done : Engine.completeSyscall P s owner r = .next u es) :
    u.external.processes = r.kernel.processes ∧ u.external.task? tid = r.kernel.task? tid := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out] at done
  split at done <;> try contradiction
  split at done <;> try (first | contradiction |
    simp only [apply_ite (fun x => x = Step.Result.next u es), reduceCtorEq, ite_self] at done)
  cases pending : r.kernel.pendingSyscall? owner with
  | none => simp [pending] at done
  | some call =>
    have lookup : r.kernel.task? owner = some call.task := Option.eq_some_of_isSome call.present
    have distinct : owner ≠ tid := by intro eq; subst tid; exact other (by simp)
    simp only [pending] at done
    have delivered := quiet_delivery_other (u := u) (after := es) (q := tid) distinct (s := Engine.resumeSyscall
      {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)) (events := r.events)
    have off : ((r.kernel.setTask owner {call.task with phase := .user}).task? owner).all
        (fun t => !t.signalPending) := by
      simp only [LinuxUserProofs.task?_setTask, ↓reduceIte, Option.all_some]
      change (!call.task.signalPending) = true
      simpa [lookup] using quiet
    obtain ⟨groups, task⟩ := delivered off done
    refine ⟨congrArg Prod.fst groups, ?_⟩
    simpa [Engine.resumeSyscall, LinuxUserProofs.task?_setTask, distinct] using task

/-- At completion of a quiet fork, the child still has no SIGKILL commitment. -/
theorem fork_return_signalQuiet {s u : KernelState} {owner tid : Tid} {r : Syscalls.Result}
    {value es} (out : r.outcome = .returns value) (other : compare owner tid ≠ .eq)
    (quiet : (r.kernel.task? owner).all (fun t => !t.signalPending) = true)
    (done : Engine.completeSyscall P s owner r = .next u es)
    (fresh : (r.kernel.process? tid.toProcessId).any
      (fun p => p.groupExit.isSome || p.leaderExitStatus.isSome) = false ∧
      (r.kernel.task? tid).any (fun t => t.exitWork.isSome) = false) : Dying tid u = false := by
  obtain ⟨table, task⟩ := completeSyscall_signalQuiet_other out other quiet done
  let killed := fun st => match st with
    | ExitStatus.killed sig _ => sig == Signal.SIGKILL
    | _ => false
  change ((u.external.process? tid.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
    (u.external.task? tid).any (fun t => t.exitWork.any (fun w => killed w.status))) = false
  have process : u.external.process? tid.toProcessId = r.kernel.process? tid.toProcessId := by
    simp only [KernelData.process?, table]
  rw [process, task]
  obtain ⟨groups, tasks⟩ := fresh
  apply Bool.or_eq_false_iff.mpr
  constructor
  · cases g : r.kernel.process? tid.toProcessId with
    | none => rfl
    | some p =>
      simp [g] at groups
      simp [groups, Process.exitStatus]
  · cases t : r.kernel.task? tid with
    | none => rfl
    | some a =>
      simp [t] at tasks
      simp [tasks]

/-- Environment decisions preserve the complete record of each retained process. -/
theorem environment_process_retained {s u : KernelState} {d es} (step : Engine.step P s d = .next u es)
    (env : (∃ id ev, d = .network id ev) ∨ (∃ file a, d = .trigger file a) ∨ (∃ pid, d = .reapExternal pid))
    {pid : ProcessId} {p : Process} (present : u.external.process? pid = some p) :
    s.external.process? pid = some p := by
  rcases env with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨removed, rfl⟩
  · have same := congrArg EngineSocketView.machine (network_view step)
    exact (congrArg (fun k : KernelState => k.external.process? pid) same).symm.trans present
  · have same := (trigger_processFrame step).1
    simpa only [KernelData.process?, same] using present
  · change u.external.processes[pid]? = some p at present
    rw [(reapExternal_processFrame step).1, Std.TreeMap.getElem?_erase] at present
    split at present <;> first | contradiction | exact present

private def SignalsNumber (sig : Nat) (result : SendSignal.Delivery) : Prop :=
  ∀ i, result = .queued i → i.number = sig

private def ReturnsOnly {α : Type} (m : SysM α) (post : α → Prop) : Prop :=
  ∀ ctx x next, m.run ctx = .ok (x, next) → post x

private theorem returns_bind {α β : Type} {m : SysM α} {f : α → SysM β} {post : β → Prop}
    (every : ∀ ctx x next, m.run ctx = .ok (x, next) → ReturnsOnly (f x) post) :
    ReturnsOnly (m >>= f) post := by
  intro ctx x next ran
  change ((m.run ctx).bind fun y => (f y.1).run y.2) = _ at ran
  cases got : m.run ctx with
  | error err => simp [got, Except.bind] at ran
  | ok pair => exact every ctx pair.1 pair.2 got pair.2 x next (by simpa [got, Except.bind] using ran)

private theorem returns_pure {α : Type} {x : α} {post : α → Prop} (h : post x) : ReturnsOnly (pure x) post := by
  intro ctx v next done
  cases done
  exact h

/-- Preparing either an explicitly requested or a kernel-generated thread
signal retains the supplied number in every deliverable queue entry. -/
theorem prepare_queued_number {tid task sig code ctx next info}
    (got : (SendSignal.prepare tid task sig code).run ctx = .ok (.queued info, next)) :
    info.number = sig := by
  suffices proof : ReturnsOnly (SendSignal.prepare tid task sig code) (SignalsNumber sig) from
    proof ctx _ next got info rfl
  unfold SendSignal.prepare
  apply returns_bind
  intro k ctx₀ next₀ read
  apply returns_bind
  intro k sender next₁ current
  apply returns_bind
  intro k process next₂ group
  split
  · apply returns_pure; intro i eq; contradiction
  apply returns_bind
  intro k discard next₃ discarded
  split
  · apply returns_pure; intro i eq; contradiction
  apply returns_bind
  intro k action next₄ disposition
  apply returns_bind
  intro k ignore next₅ ignored
  split
  · apply returns_pure; intro i eq; contradiction
  split
  · apply returns_pure; intro i eq; contradiction
  apply returns_bind
  intro k entry next₆ queued
  cases entry with
  | error err => apply returns_pure; intro i eq; contradiction
  | ok info =>
    have number := queueEntry_number queued
    simp only [pure_bind]
    split
    · apply returns_pure; intro i eq; contradiction
    · apply returns_pure; intro i eq; cases eq; exact number

/-- Task fields observed by signal selection and the exit-commitment predicate. -/
def taskSignalView (t : Task) :=
  (t.process, t.exitWork, t.pendingSignals, t.sharedSignalWake, t.blockedSignals)

def GeneratedSignalFrame : Prop := ∀ (s u : KernelState) (tsc : BitVec 64) (fault : Bool),
  letI : X86.Machine.Bindings := {P.bindings with timestamp := fun {_} => ⟨pure tsc⟩}
  X86.Machine.step s (Attempt.translation fault) Attempt.delivery {} = some (.next u) →
    processView s.external = processView u.external ∧
    ∀ tid, (s.external.task? tid).map taskSignalView = (u.external.task? tid).map taskSignalView

theorem GeneratedSignalFrame.processFrame (gen : GeneratedSignalFrame) : GeneratedProcessFrame :=
  fun s u tsc fault step => (gen s u tsc fault step).1

/-- The user-to-trap write made by the machine exception hook preserves the
signal projection for both the current task and every other task. -/
theorem trap_task_signalView (k : KernelData) (tid q : Tid) (task : Task) (trap : Trap)
    (found : k.task? tid = some task) (user : task.phase = .user) :
    ((k.setTask tid {task with phase := .trapped trap}).task? q).map taskSignalView =
      (k.task? q).map taskSignalView := by
  rw [LinuxUserProofs.task?_setTask]
  by_cases same : tid = q
  · subst q
    simp [found, taskSignalView, Task.exitWork, user]
  · simp [same]

private theorem retry_task_view {k mid : KernelData} (tid q : Tid)
    (same : mid.tasks = k.tasks) (clear : (k.task? tid).all (fun t => t.exitWork.isNone)) :
    ((mid.modifyTask tid fun t => {t with phase := .user}).task? q).map taskSignalView =
      (k.task? q).map taskSignalView := by
  have table (x : Tid) : mid.task? x = k.task? x := by simp only [KernelData.task?, same]
  rw [LinuxUserProofs.task?_modifyTask, table, table]
  by_cases eq : tid = q
  · subst q
    cases found : k.task? tid with
    | none => simp [found]
    | some t =>
      have noExit : t.exitWork = none := by simpa [found] using clear
      simp only [found, ↓reduceIte, Option.map_some, Option.some.injEq, taskSignalView]
      exact congrArg (fun x => (t.process, x, t.pendingSignals, t.sharedSignalWake, t.blockedSignals)) noExit.symm
  · simp [eq]

theorem repair_task_signalView {k after : KernelData} {tid trap}
    (clear : (k.task? tid).all (fun t => t.exitWork.isNone))
    (ran : Attempt.repairWrite? k tid trap = some after) (q : Tid) :
    (after.task? q).map taskSignalView = (k.task? q).map taskSignalView := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, t, _, _, _, _, _, mid, copy, rfl⟩ := ran
  apply retry_task_view _ _ _ clear
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨_, _, pair, _, eq⟩ := copy
  cases pair
  cases eq
  rfl

theorem grow_task_signalView {k after : KernelData} {tid trap fails}
    (clear : (k.task? tid).all (fun t => t.exitWork.isNone))
    (ran : Attempt.growStack? k tid trap fails = some after) (q : Tid) :
    (after.task? q).map taskSignalView = (k.task? q).map taskSignalView := by
  unfold Attempt.growStack? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ran
  obtain ⟨_, _, t, _, tail⟩ := ran
  split at tail <;> try contradiction
  cases Option.some.inj tail
  apply retry_task_view _ _ _ clear
  unfold StackGrowth.grow
  split <;> rfl

private theorem clear_of_classified_trap {tid s trap stopped}
    (classified : Attempt.classify tid s = .trap trap stopped) :
    (s.external.task? tid).all (fun t => t.exitWork.isNone) := by
  unfold Attempt.classify at classified
  split at classified <;> try contradiction
  cases found : s.external.task? tid with
  | none => simp [found]
  | some t =>
    simp only [found] at classified
    cases phase : t.phase <;> simp [phase] at classified
    all_goals first | simp [found, Task.exitWork, phase] |
      (repeat' first | contradiction | split at classified)

open LinuxUserProofs in
private theorem restarting_signal_frame (generated : GeneratedSignalFrame) (q tid : Tid) (tsc : BitVec 64)
    (fault : Bool) (fuel : Nat) (s u : KernelState) (fail : Option Nat) (bits : List Bool)
    (found : attemptedState (Attempt.runRestarting P tid tsc fault fail (fun _ _ => {}) fuel bits s) = some u) :
    (s.external.task? q).map taskSignalView = (u.external.task? q).map taskSignalView := by
  induction fuel generalizing s fail bits with
  | zero => contradiction
  | succ fuel ih =>
    rw [Attempt.runRestarting] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    rename_i after executed
    have first : (s.external.task? q).map taskSignalView = (after.external.task? q).map taskSignalView :=
      (generated (attemptState s bits) after tsc fault executed).2 q
    cases k : Attempt.classify tid after with
    | reject => simp [k,attemptedState] at found
    | gap g => simp [k,attemptedState] at found
    | completed v =>
      have eq := classified (tid := tid) (s := after) (u := v) (by simp [k,attemptedState])
      simp only [k,attemptedState,Option.some.injEq] at found
      exact found ▸ eq ▸ first
    | syscall v =>
      have eq := classified (tid := tid) (s := after) (u := v) (by simp [k,attemptedState])
      simp only [k,attemptedState,Option.some.injEq] at found
      exact found ▸ eq ▸ first
    | trap trap stopped =>
      have eq := classified (tid := tid) (s := after) (u := stopped) (by simp [k,attemptedState])
      subst stopped
      have clear := clear_of_classified_trap k
      rw [k] at found
      dsimp only at found
      split at found
      · rename_i fixed cow
        exact first.trans ((repair_task_signalView clear cow q).symm.trans (ih _ _ _ found))
      · split at found
        · rename_i fixed stack
          exact first.trans ((grow_task_signalView clear stack q).symm.trans (ih _ _ _ found))
        · exact Option.some.inj found ▸ first

theorem attempt_signalFrame (generated : GeneratedSignalFrame) (q : Tid) {s u : KernelState} {tid} (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (found : (Attempt.run P s task i = .completed u) ∨ (Attempt.run P s task i = .syscall u) ∨
      (∃ trap, Attempt.run P s task i = .trap trap u)) : (s.external.task? q).map taskSignalView = (u.external.task? q).map taskSignalView := by
  have done_ : attemptedState (Attempt.run P s task i) = some u := by
    rcases found with h | h | ⟨trap,h⟩ <;> simp [h,attemptedState]
  unfold Attempt.run at done_
  split at done_ <;> try contradiction
  exact restarting_signal_frame generated q _ _ _ _ _ _ _ _ done_


private theorem dying_of_tables {s u : KernelState} (q : Tid)
    (groups : s.external.processes = u.external.processes)
    (work : (s.external.task? q).bind Task.exitWork = (u.external.task? q).bind Task.exitWork) :
    Dying q s = Dying q u := by
  let killed := fun st => match st with
    | ExitStatus.killed sig _ => sig == Signal.SIGKILL
    | _ => false
  have workView (k : KernelData) : (k.task? q).any (fun t => t.exitWork.any (fun w => killed w.status)) =
      ((k.task? q).bind Task.exitWork).any (fun w => killed w.status) := by
    cases k.task? q <;> rfl
  let marked := fun (p : Process) => p.groupExit.any killed || p.exitStatus.any killed
  change ((s.external.process? q.toProcessId).any marked ||
    (s.external.task? q).any (fun t => t.exitWork.any (fun w => killed w.status))) =
    ((u.external.process? q.toProcessId).any marked ||
    (u.external.task? q).any (fun t => t.exitWork.any (fun w => killed w.status)))
  rw [workView s.external, workView u.external, work]
  simp only [KernelData.process?, groups]

/-- Ordinary fork dispatch retains the precise handler kernel when driver release
has no unreferenced KVM object. -/
theorem fork_dispatch_kernel {k : KernelData} {args : RawArguments} {answers : List Answer}
    {cpu : CpuInfo} {value : BitVec 64} {last : Context} {r : Result}
    (raw : Fork.execute.run {kernel := k, answers, cpu} = .ok (value,last))
    (referenced : last.kernel.allKvmReferenced = true)
    (present : last.kernel.currentTask?.isSome = true)
    (dispatch : Syscalls.execute k 57 args answers cpu = .ok r) :
    r.outcome = .returns value ∧ r.kernel = last.kernel := by
  let start : Context := {kernel := k, answers, cpu}
  have lifted : (Outcome.returns <$> Fork.execute).run start = .ok (.returns value,last) := by
    change (Fork.execute start).map (fun x => (Outcome.returns x.1, x.2)) = _
    change Fork.execute start = _ at raw
    simp [raw, Except.map]
  have released := withDriverReleaseOnReturn_run_returns _ _ _ _ lifted referenced present
  have site : catalog.lookup (57 : BitVec 64) = some (Handler.returning fun _ => Fork.execute) := rfl
  unfold Syscalls.execute at dispatch
  rw [site] at dispatch
  change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Fork.execute)) cpu = _ at dispatch
  unfold runOutcome at dispatch
  change (withDriverReleaseOnReturn (Outcome.returns <$> Fork.execute)).run
    {kernel := k, answers, cpu} = _ at released
  rw [released] at dispatch
  cases left : last.answers.isEmpty <;> simp [left, bind, Except.bind, pure, Except.pure, throw] at dispatch
  cases dispatch
  exact ⟨rfl, rfl⟩

/-- Follow the newly allocated PID through fork execution, driver release and
completion. All signal and KVM preconditions concern the source kernel. -/
theorem fork_completion_fresh {s u : KernelState} {entry : SyscallEntry} {parent : Task}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : s.external.current = some pid1) (task : s.external.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : s.external.currentProcess? = some proc)
    (vm : s.external.currentSpace? = some space) (table : s.external.currentFileTable? = some files)
    (context : s.external.currentFsContext? = some fs) (spec : s.external.driverLeavesUnspecified .fork = false)
    (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit) (fresh : s.external.pidInUse ⟨id⟩ = false)
    {rest : List Answer} {cpu : CpuInfo} {last : Context} {args r es}
    (raw : Fork.execute.run {kernel := s.external,answers := .value id :: rest,cpu} =
      .ok (BitVec.ofNat 64 id,last))
    (dispatch : Syscalls.execute s.external 57 args (.value id :: rest) cpu = .ok r)
    (noKvm : NoKvm s.external) (quiet : Cleanup.Pid1SignalsQuiet s.external)
    (done : Engine.completeSyscall P s pid1 r = .next u es) : Dying ⟨id⟩ u = false := by
  obtain ⟨⟨selected,opened,kvm⟩, others, child⟩ :=
    fork_handler_kernel cur task phase process vm table context spec id lo hi fresh rest cpu raw
  have diff : (⟨id⟩ : Tid) ≠ pid1 := by
    intro equal
    have val := congrArg Tid.val equal
    change id = 1 at val
    omega
  have old : s.external.task? pid1 = some parent := by simpa [KernelData.currentTask?, cur] using task
  -- The handler settles PID 1's row (`forkSettled`), which keeps its signal state.
  have retained : last.kernel.task? pid1 = some (forkSettled parent) := by
    rw [others pid1 diff, if_pos rfl, old] <;> rfl
  have current : last.kernel.currentTask? = some (forkSettled parent) := by
    simp [KernelData.currentTask?, selected, cur, retained]
  have settledQuiet : (forkSettled parent).signalPending = false :=
    (quiet.not_pending old : parent.signalPending = false)
  have safe : NoKvm last.kernel := ⟨by simpa [opened] using noKvm.files, by simpa [kvm] using noKvm.vms⟩
  obtain ⟨out,result⟩ := fork_dispatch_kernel raw safe.allKvmReferenced (Option.isSome_of_eq_some current) dispatch
  refine fork_return_signalQuiet out ?_ ?_ done ?_
  · intro equal
    exact diff ((LinuxUserProofs.tid_compare_eq _ _).mp equal).symm
  · simp [result, retained, settledQuiet]
  · simpa [result] using child

/-- Every accepted resume installs exactly the result of the blocked syscall.
It performs no additional signal delivery between that result and the edge. -/
theorem resume_dispatch {s u : KernelState} {tid answers es}
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ r, Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r ∧
      u.external = r.kernel ∧ es = r.events := by
  let held := match s.external.currentTask? with
    | some task => match task.phase with
      | .syscall _ | .trapped _ => true
      | .user => (Machine.ThreadContext.capture s).inShadow
      | .parked _ | .starting _ _ | .blocked _ _ | .interrupted _ _ | .exiting _ | .exec => false
    | none => false
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  change (if held then .reject else _) = Step.Result.next u es at step
  split at step <;> try contradiction
  cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok result =>
    rw [ran] at step
    dsimp only [Rseq.guardTransition] at step
    split at step <;> try contradiction
    cases step
    exact ⟨result, rfl, rfl,rfl⟩

/-- Collecting a PID can mark a child wait stale. Both wait variants carry the
same signal state and neither carries exit work. -/
theorem reap_task_signalView (k : KernelData) (pid : ProcessId) (q : Tid) :
    ((k.reapProcess pid).task? q).map taskSignalView = (k.task? q).map taskSignalView := by
  simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_map]
  cases old : k.tasks[q]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some, Option.some.injEq]
    split
    · rename_i phase
      split <;> simp [taskSignalView, Task.exitWork, phase]
    · rfl

private theorem retarget_exitWork (k : KernelData) (tid q : Tid) (task : Task) (mask : BitVec 64) :
    ((k.retargetSignals tid task mask).task? q).bind Task.exitWork = (k.task? q).bind Task.exitWork := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.forIn_preserves)
      (fun (b : BitVec 64 × KernelData) => (b.2.task? q).bind Task.exitWork)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [wake, ↓reduceIte]
        change ((b.2.modifyTask a.1 (fun t => {t with sharedSignalWake := true})).task? q).bind Task.exitWork = _
        rw [LinuxUserProofs.task?_modifyTask]
        split
        · rename_i eq
          subst q
          cases b.2.task? a.1 <;> rfl
        · rfl
      · simp only [wake]; rfl

/-- Beginning exit can only retain an old exit-work status or install the
explicit status passed by the caller, including after signal retargeting. -/
theorem beginThread_status_origin (k : KernelData) (tid q : Tid) (task : Task) (status : ExitStatus)
    (entered : Bool) {work : Task.ExitWork}
    (found : ((Exit.beginThread k tid task status entered).task? q).bind Task.exitWork = some work) :
    (k.task? q).bind Task.exitWork = some work ∨ work.status = status := by
  unfold Exit.beginThread at found
  simp only [Id.run] at found
  split at found
  · exact .inl found
  · let mid := k.retargetSignals tid task (~~~task.blockedSignals)
    let store := match task.phase with | .starting _ addr => some addr | _ => none
    let queued : Task.ExitWork := ⟨status,.cleanup,store,task.heldWait,entered⟩
    let mark := fun (t : Task) => Rseq.clear {t with phase := .exiting queued, pendingSignals := []}
    have changed : ((mid.modifyTask tid mark).task? q).bind Task.exitWork = some work := by
      let marked := mid.modifyTask tid mark
      change ((if !marked.onlyLiveThread tid task.process then marked else marked.modifyProcess task.process
        (fun g => {g with groupExit := g.groupExit <|> some status})).task? q).bind Task.exitWork = _ at found
      split at found <;> exact found
    rw [LinuxUserProofs.task?_modifyTask] at changed
    by_cases eq : tid = q
    · subst q
      cases old : mid.task? tid with
      | none => simp [old] at changed
      | some t =>
        have same : queued = work := by simpa [old, mark, Rseq.clear, Task.exitWork] using changed
        exact .inr (same ▸ rfl)
    · rw [if_neg eq] at changed
      exact .inl ((retarget_exitWork k tid q task _).symm.trans changed)

theorem startGroupExit_work_origin (k : KernelData) (pid : ProcessId) (proc : Process) (status : ExitStatus)
    (members : List (Tid × Task)) (q : Tid) {work : Task.ExitWork}
    (found : ((startGroupExitMembers k pid proc status members).task? q).bind Task.exitWork = some work) :
    (k.task? q).bind Task.exitWork = some work ∨ work.status = proc.groupExit.getD status := by
  let requested := proc.groupExit.getD status
  have fold (xs : List (Tid × Task)) (mid : KernelData) :
      (((xs.foldl (fun v (id,t) => Exit.beginThread v id t requested false) mid).task? q).bind Task.exitWork =
        some work) → (mid.task? q).bind Task.exitWork = some work ∨ work.status = requested := by
    induction xs generalizing mid with
    | nil => exact Or.inl
    | cons x xs ih =>
      intro after
      obtain old | new := ih _ after
      · exact beginThread_status_origin mid x.1 q x.2 requested false old
      · exact .inr new
  let prepared := {k with pendingExecs := k.pendingExecs.filter fun t _ => !(k.task? t).any (fun (member : Task) => member.process == pid)}
  let marked := prepared.modifyProcess pid fun p => {p with groupExit := some requested}
  exact fold members marked found

private def isFatalKill : ExitStatus → Bool
  | .killed sig _ => sig == Signal.SIGKILL
  | _ => false

/-- A fatal trap or signal with a different number cannot introduce the
child's first SIGKILL when Linux stages the target group's exit. -/
theorem staged_no_first_sigkill {s u : KernelState} (q : Tid) {p : Process}
    (found : s.external.process? q.toProcessId = some p) (requested : ExitStatus)
    (members : List (Tid × Task))
    (staged : u.external = startGroupExitMembers s.external q.toProcessId p requested members)
    (before : Dying q s = false) (notKill : isFatalKill requested = false) : Dying q u = false := by
  let taskKill := fun (t : Task) => t.exitWork.any (fun w => isFatalKill w.status)
  let groupKill := fun (g : Process) => g.groupExit.any isFatalKill || g.exitStatus.any isFatalKill
  change ((s.external.process? q.toProcessId).any groupKill || (s.external.task? q).any taskKill) = false at before
  change ((u.external.process? q.toProcessId).any groupKill || (u.external.task? q).any taskKill) = false
  have separate := Bool.or_eq_false_iff.mp before
  have clean : isFatalKill (p.groupExit.getD requested) = false := by
    cases g : p.groupExit with
    | none => simpa [g] using notKill
    | some st =>
      have old := separate.1
      simp only [found, Option.any_some, groupKill, g, Option.any_some, Bool.or_eq_false_iff] at old
      exact old.1
  have marked := startGroupExit_commits _ found requested members
  rw [← staged] at marked
  apply Bool.or_eq_false_iff.mpr
  constructor
  · cases g : u.external.process? q.toProcessId with
    | none => rfl
    | some final =>
      have st : final.groupExit = some (p.groupExit.getD requested) := by simpa [g] using marked
      cases pub : final.leaderExitStatus <;> simp [groupKill, Process.exitStatus, st, pub, clean]
  · cases curr : u.external.task? q with
    | none => rfl
    | some t =>
      cases w : t.exitWork with
      | none => simp [taskKill, w]
      | some work =>
        have seen : (u.external.task? q).bind Task.exitWork = some work := by simp [curr, w]
        rw [staged] at seen
        rcases startGroupExit_work_origin s.external q.toProcessId p requested members q seen with old | new
        · cases prev : s.external.task? q with
          | none => simp [prev] at old
          | some t₀ =>
            have work₀ : t₀.exitWork = some work := by simpa [prev] using old
            have noKill : isFatalKill work.status = false := by simpa [prev,taskKill,work₀] using separate.2
            simp [taskKill,w,noKill]
        · simp [taskKill,w,new,clean]

/-- The release invariant keeps an init task outside every child group, so
fatal delivery to a child always takes the staged branch of Exit.fatal. -/
theorem child_fatal_has_peer {k : KernelData} (parent : Pid1ProcessFacts k)
    {pid : ProcessId} (child : pid ≠ .namespaceInit) : (k.threadsInOrder pid).length ≠ k.tasks.size := by
  obtain ⟨t, found, root, _, _⟩ := parent.task
  have member : (pid1, t) ∈ k.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  intro all
  rw [KernelData.threadsInOrder, List.length_mergeSort, ← Std.TreeMap.length_toList] at all
  have eq := List.length_filter_eq_length_iff.mp all (pid1,t) member
  exact child ((beq_iff_eq.mp eq).symm.trans root)

theorem child_fatal_step {s u : KernelState} {pid : ProcessId} {proc : Process}
    (parent : Pid1ProcessFacts s.external) (child : pid ≠ .namespaceInit)
    (found : s.external.process? pid = some proc) (status : ExitStatus)
    (events : List Event) (forced : Bool) {es}
    (done : FatalStep s pid status events forced = .next u es) :
    u.external = startGroupExitMembers s.external pid proc status (s.external.threadsInOrder pid) ∧
    es = events := by
  have base : (if forced then s.external.clearUnkillable pid else s.external) = s.external := by
    simp [KernelData.clearUnkillable, child]
  change (match runOutcome (if forced then s.external.clearUnkillable pid else s.external) [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (events ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = _ at done
  rw [base, fatal_with_peer _ status found (child_fatal_has_peer parent child)
    (by simp [ProcessId.requireNotGlobalInit, child])] at done
  cases done
  exact ⟨rfl, List.append_nil _⟩


/-- The exact two-queue selection in deliverSignalsUpTo. A chosen signal came
from the receiving task or its owning process, including on a scheduling edge. -/
theorem delivery_queue_origin (k : KernelData) (t : Task) {info : Signal.Info}
    (chosen : (t.nextSignal? <|> t.nextSignal? (k.sharedForDelivery t)) = some info) :
    info ∈ t.pendingSignals ∨ ∃ p, k.process? t.process = some p ∧ info ∈ p.sharedPending := by
  cases privatePick : t.nextSignal? with
  | some picked =>
    have eq : picked = info := by simpa [privatePick] using chosen
    exact .inl (eq ▸ nextSignal_mem privatePick)
  | none =>
    have shared : t.nextSignal? (k.sharedForDelivery t) = some info := by simpa [privatePick] using chosen
    have mem := nextSignal_mem shared
    unfold KernelData.sharedForDelivery KernelData.sharedPending at mem
    split at mem <;> try contradiction
    cases group : k.process? t.process with
    | none => simp [group] at mem
    | some p => exact .inr ⟨p, rfl, by simpa [group] using mem⟩

/-- The two kernel updates made immediately before the signal action in
Engine.deliverSignalsUpTo. -/
def dequeueSignal (k : KernelData) (tid : Tid) (task : Task) (info : Signal.Info) : KernelData :=
  let mid := if task.pendingSignals.contains info then
    k.setTask tid {task with pendingSignals := task.pendingSignals.erase info}
    else k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}
  mid.modifyTask tid fun t => {t with sharedSignalWake := !(t.unblockedSignals (mid.sharedPending t)).isEmpty}

/-- Dequeuing an entry (private or shared) changes signal queues and wake flags.
A new fatal status can arise only in the subsequent handling of the entry. -/
theorem dequeue_dying_preserved (s : KernelState) (tid q : Tid) (task : Task) (info : Signal.Info)
    (found : s.external.task? tid = some task) :
    Dying q {s with external := dequeueSignal s.external tid task info} = Dying q s := by
  let k := if task.pendingSignals.contains info then
    s.external.setTask tid {task with pendingSignals := task.pendingSignals.erase info}
    else s.external.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}
  let wake := fun (t : Task) => {t with sharedSignalWake := !(t.unblockedSignals (k.sharedPending t)).isEmpty}
  let killed := fun (t : Task) => t.exitWork.any (fun w => isFatalKill w.status)
  let marked := fun (p : Process) => p.groupExit.any isFatalKill || p.exitStatus.any isFatalKill
  change (((k.modifyTask tid wake).process? q.toProcessId).any marked ||
    ((k.modifyTask tid wake).task? q).any killed) =
    ((s.external.process? q.toProcessId).any marked || (s.external.task? q).any killed)
  have group : (k.process? q.toProcessId).any marked = (s.external.process? q.toProcessId).any marked := by
    unfold k
    split
    · rfl
    · let f := fun (p : Process) => {p with sharedPending := p.sharedPending.erase info}
      have eq := modify_read marked s.external task.process q.toProcessId f (fun _ => rfl)
      change ((s.external.modifyProcess task.process f).process? q.toProcessId).any marked = _
      cases l : (s.external.modifyProcess task.process f).process? q.toProcessId <;>
        cases r : s.external.process? q.toProcessId <;> simp_all
  have task₁ : (k.task? q).any killed = (s.external.task? q).any killed := by
    unfold k
    split
    · rw [LinuxUserProofs.task?_setTask]
      split
      · rename_i eq
        subst q
        rw [found]
        rfl
      · rfl
    · rfl
  have task₂ : ((k.modifyTask tid wake).task? q).any killed = (k.task? q).any killed := by
    rw [LinuxUserProofs.task?_modifyTask]
    split
    · rename_i eq
      subst q
      cases k.task? tid <;> rfl
    · rfl
  rw [task₂, task₁]
  change ((k.process? q.toProcessId).any marked || _) = _
  rw [group]

theorem dequeue_child_parent {k : KernelData} (parent : Pid1ProcessFacts k)
    {tid : Tid} {task : Task} (other : tid ≠ pid1) (child : task.process ≠ .namespaceInit)
    (info : Signal.Info) : Pid1ProcessFacts (dequeueSignal k tid task info) := by
  let mid := if task.pendingSignals.contains info then
    k.setTask tid {task with pendingSignals := task.pendingSignals.erase info}
    else k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}
  have sameT : mid.task? pid1 = k.task? pid1 := by
    unfold mid
    split
    · simp [LinuxUserProofs.task?_setTask, other]
    · rfl
  have sameP : mid.process? .namespaceInit = k.process? .namespaceInit := by
    unfold mid
    split
    · rfl
    · have ne : compare task.process ProcessId.namespaceInit ≠ .eq :=
        fun eq => child (Std.LawfulEqOrd.eq_of_compare eq)
      simp only [KernelData.modifyProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_modify, ne, ite_false]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dequeueSignal; split <;> exact parent.rootNamespace
  · unfold dequeueSignal; split <;> exact parent.reaper
  · obtain ⟨t, found, fields⟩ := parent.task
    refine ⟨t, ?_, fields⟩
    change (mid.modifyTask tid _).task? pid1 = _
    rw [LinuxUserProofs.task?_modifyTask, if_neg other, sameT, found]
  · obtain ⟨p, found, fields⟩ := parent.group
    exact ⟨p, sameP.trans found, fields⟩

private theorem dequeue_target {k : KernelData} {tid : Tid} {task : Task} {proc : Process}
    (found : k.process? task.process = some proc) (info : Signal.Info) :
    ∃ p, (dequeueSignal k tid task info).process? task.process = some p := by
  unfold dequeueSignal
  split
  · exact ⟨proc, found⟩
  · refine ⟨{proc with sharedPending := proc.sharedPending.erase info}, ?_⟩
    change ((k.processes.modify task.process _)[task.process]?) = _
    change k.processes[task.process]? = some proc at found
    simp [Std.TreeMap.getElem?_modify, found]

/-- If the default fatal branch of signal delivery first marks the child for
SIGKILL, a SIGKILL entry was already present in a queue of that child. -/
theorem fatal_delivery_queue_origin {s u : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (parent : Pid1ProcessFacts s.external) (other : tid ≠ pid1)
    (child : tid.toProcessId ≠ .namespaceInit) (leader : task.process = tid.toProcessId)
    (atTask : s.external.task? tid = some task) (atGroup : s.external.process? task.process = some proc)
    {info : Signal.Info}
    (chosen : (task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task)) = some info)
    (core : Bool) (events : List Event) {es}
    (done : FatalStep {s with external := dequeueSignal s.external tid task info} task.process
      (.killed info.number core) events false = .next u es)
    (fresh : Dying tid s = false) (dying : Dying tid u = true) :
    info.number = Signal.SIGKILL ∧ (info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending) := by
  let mid : KernelState := {s with external := dequeueSignal s.external tid task info}
  have noninit : task.process ≠ .namespaceInit := by simpa [leader] using child
  obtain ⟨g, seen⟩ := dequeue_target (tid := tid) atGroup info
  have root := dequeue_child_parent parent other noninit info
  obtain ⟨staged, _⟩ := child_fatal_step (s := mid) root noninit seen _ _ _ done
  have new : Dying tid mid = false := (dequeue_dying_preserved s tid tid task info atTask).trans fresh
  have kill : info.number = Signal.SIGKILL := by
    apply Classical.byContradiction
    intro ne
    have no := staged_no_first_sigkill (s := mid) (u := u) tid (by simpa [leader] using seen)
      (.killed info.number core) (mid.external.threadsInOrder tid.toProcessId)
      (by simpa [leader] using staged) new (by simp [isFatalKill, ne])
    simp [no] at dying
  refine ⟨kill, ?_⟩
  obtain privateQ | ⟨group, lookup, shared⟩ := delivery_queue_origin s.external task chosen
  · exact .inl privateQ
  · rw [atGroup] at lookup
    cases lookup
    exact .inr shared

theorem delivery_fatal_branch {s : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    {info : Signal.Info}
    (chosen : (task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task)) = some info)
    (child : task.process ≠ .namespaceInit)
    (takeSignal : (proc.action info.number).ignores info.number = false)
    (defaulted : (proc.action info.number).handler = Signal.SIG_DFL)
    {core} (fatal : Signal.defaultAction info.number = .terminate core) (fuel events interrupted growths) :
    Engine.deliverSignalsUpTo P (fuel+1) s tid events interrupted growths =
      FatalStep {s with external := dequeueSignal s.external tid task info} task.process
        (.killed info.number core) events false := by
  rw [Engine.deliverSignalsUpTo]
  simp only [found, chosen, group, takeSignal, defaulted, bne_self_eq_false, Bool.false_eq_true, ite_false]
  change (if (dequeueSignal s.external tid task info).unkillable task.process && !Signal.unblockable info.number then
    _ else _) = _
  simp [KernelData.unkillable, child, fatal, dequeueSignal]

theorem delivery_first_sigkill {s : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    {info : Signal.Info}
    (chosen : (task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task)) = some info)
    (leader : task.process = tid.toProcessId) (other : tid ≠ pid1) (child : tid.toProcessId ≠ .namespaceInit)
    (parent : Pid1ProcessFacts s.external)
    (takeSignal : (proc.action info.number).ignores info.number = false)
    (defaulted : (proc.action info.number).handler = Signal.SIG_DFL)
    {core} (fatal : Signal.defaultAction info.number = .terminate core) (fuel events interrupted growths) {u es}
    (edge : Engine.deliverSignalsUpTo P (fuel+1) s tid events interrupted growths = .next u es)
    (before : Dying tid s = false) (after : Dying tid u = true) :
    info.number = Signal.SIGKILL ∧ (info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending) := by
  have target : task.process ≠ .namespaceInit := by simpa [leader] using child
  rw [delivery_fatal_branch found group chosen target takeSignal defaulted fatal] at edge
  exact fatal_delivery_queue_origin parent other child leader found group chosen core events edge before after

/-- Unary specialization for a LinuxUser machine step. The backing belongs to
the successor; an optional exception hook marks the selected user task trapped. -/
theorem Files.GeneratedPlatformFrame.signalFrame (generated : Files.GeneratedPlatformFrame) : GeneratedSignalFrame := by
  intro s u tsc fault step
  have platform := generated s u tsc fault step
  have changes : ∃ b : BackingStore,
      let next := {s.external with backing := b}
      u.external = next ∨ ∃ (tid : Tid) (t : Task) (trap : Trap),
        next.current = some tid ∧ next.task? tid = some t ∧ t.phase = .user ∧
        u.external = next.setTask tid {t with phase := .trapped trap} := by
    first | exact platform | exact platform.changes
  obtain ⟨b, change⟩ := changes
  let written := {s.external with backing := b}
  obtain ordinary | ⟨tid, task, trap, _, found, user, trapped⟩ := change
  · rw [ordinary]
    exact ⟨rfl, fun _ => rfl⟩
  · constructor
    · rw [trapped]
      rfl
    · intro q
      have frame := trap_task_signalView written tid q task trap found user
      exact frame.symm.trans (congrArg (fun k : KernelData => (k.task? q).map taskSignalView) trapped.symm)

/-- Rseq refresh preserves every task phase, including the caller whose refresh flag is cleared. -/
theorem rseq_refresh_view {k u : KernelData} {tid q : Tid}
    (refreshed : Rseq.refresh k tid = .ok u) :
    (u.task? q).map (fun t => (t.phase, taskSignalView t)) = (k.task? q).map (fun t => (t.phase, taskSignalView t)) := by
  have update (mid : KernelData) (f : Task → Task) (same : exitTables mid = exitTables k)
      (phase : ∀ t, ((f t).phase, taskSignalView (f t)) = (t.phase, taskSignalView t)) :
      ((mid.modifyTask tid f).task? q).map (fun t => (t.phase, taskSignalView t)) = (k.task? q).map (fun t => (t.phase, taskSignalView t)) := by
    have old (x : Tid) : mid.task? x = k.task? x := by
      simp only [KernelData.task?, show mid.tasks = k.tasks from congrArg Prod.snd same]
    rw [LinuxUserProofs.task?_modifyTask, old, old]
    by_cases eq : tid = q
    · subst q
      cases k.task? tid with
      | none => simp
      | some t => simpa using congrArg some (phase t)
    · simp [eq]
  unfold Rseq.refresh at refreshed
  split at refreshed
  · split at refreshed
    · rename_i registration registered
      cases wr : WriteRseqFields k registration.address k.processor with
      | error err =>
        simp only [wr, bind, Except.bind, pure, Except.pure, throw] at refreshed
        repeat' first | contradiction | split at refreshed
      | ok mid =>
        have post : ∀ v, (Except.ok (ε := Stop) (mid.modifyTask tid (fun t => { t with rseqNotify := false }))) =
            .ok v → (v.task? q).map (fun t => (t.phase, taskSignalView t)) = (k.task? q).map (fun t => (t.phase, taskSignalView t)) := by
          intro v eq
          cases eq
          exact update mid _ (rseq_fields_tables wr) (fun _ => rfl)
        apply post
        simp only [wr, bind, Except.bind, pure, Except.pure, throw] at refreshed
        repeat' first | exact refreshed | contradiction | split at refreshed
    · split at refreshed <;> cases refreshed
      · exact update k _ rfl (fun _ => rfl)
      · rfl
  · cases refreshed
    rfl

theorem rseq_refresh_phase {k u : KernelData} {tid q : Tid}
    (refreshed : Rseq.refresh k tid = .ok u) :
    (u.task? q).map Task.phase = (k.task? q).map Task.phase := by
  simpa only [Option.map_map, Function.comp_def] using
    congrArg (Option.map Prod.fst) (rseq_refresh_view (q := q) refreshed)

/-- Quiet return-to-user preserves the observed RAX and the phase read by
Edge.call, including when rseq refresh writes user memory. -/
theorem quiet_delivery_signalView {s u : KernelState} {tid q : Tid} {events after}
    (quiet : (s.external.task? tid).all (fun t => !t.signalPending))
    (done : Engine.deliverSignals P s tid events = .next u after) :
    (u.external.task? q).map taskSignalView = (s.external.task? q).map taskSignalView := by
  have guard : Engine.deliverSignals P s tid events = Rseq.onUserReturn tid (.next s events) := by
    unfold Engine.deliverSignals
    cases found : s.external.task? tid with
    | none => rfl
    | some task =>
      have off : task.signalPending = false := by simpa [found] using quiet
      simp only [off, Bool.false_eq_true, ite_false]
      rfl
  rw [guard] at done
  simp only [Rseq.onUserReturn] at done
  cases refreshed : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [refreshed] at done; cases stop <;> contradiction
  | ok next =>
    rw [refreshed] at done
    cases done
    unfold Rseq.refreshIfNotified at refreshed
    split at refreshed
    · simpa only [Option.map_map, Function.comp_def] using
        congrArg (Option.map Prod.snd) (rseq_refresh_view (q := q) refreshed)
    · cases refreshed; rfl

theorem quiet_delivery_result {s u : KernelState} {tid : Tid} {events after}
    (quiet : (s.external.task? tid).all (fun t => !t.signalPending))
    (done : Engine.deliverSignals P s tid events = .next u after) :
    Machine.ThreadContext.capture u = Machine.ThreadContext.capture s ∧
    (u.external.task? tid).map Task.phase = (s.external.task? tid).map Task.phase := by
  have guard : Engine.deliverSignals P s tid events = Rseq.onUserReturn tid (.next s events) := by
    unfold Engine.deliverSignals
    cases found : s.external.task? tid with
    | none => rfl
    | some task =>
      have off : task.signalPending = false := by simpa [found] using quiet
      simp only [off, Bool.false_eq_true, ite_false]
      rfl
  rw [guard] at done
  simp only [Rseq.onUserReturn] at done
  cases refreshed : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [refreshed] at done; cases stop <;> contradiction
  | ok next =>
    rw [refreshed] at done
    cases done
    refine ⟨rfl, ?_⟩
    unfold Rseq.refreshIfNotified at refreshed
    split at refreshed
    · exact rseq_refresh_phase refreshed
    · cases refreshed; rfl

/-- A returning quiet syscall leaves its real return value visible to the
trace, even when Linux refreshes a registered rseq area during completion. -/
theorem completeSyscall_quiet_result {s u : KernelState} {tid : Tid} {r : Result} {value es}
    (out : r.outcome = .returns value) (quiet : (r.kernel.task? tid).all (fun t => !t.signalPending))
    (done : Engine.completeSyscall P s tid r = .next u es) :
    (Machine.ThreadContext.capture u).get .rax = value ∧
      (u.external.task? tid).map Task.phase = some .user := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out] at done
  split at done <;> try contradiction
  split at done <;> try (first | contradiction |
    simp only [apply_ite (fun x => x = Step.Result.next u es), reduceCtorEq, ite_self] at done)
  cases pending : r.kernel.pendingSyscall? tid with
  | none => simp [pending] at done
  | some call =>
    have lookup : r.kernel.task? tid = some call.task := Option.eq_some_of_isSome call.present
    simp only [pending] at done
    let resumed := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)
    have task : resumed.external.task? tid = some {call.task with phase := .user} := by
      simp [resumed, Engine.resumeSyscall, LinuxUserProofs.task?_setTask]
    have off : (resumed.external.task? tid).all (fun t => !t.signalPending) := by
      rw [task]
      change (!call.task.signalPending) = true
      simpa [lookup] using quiet
    obtain ⟨cpu,phase⟩ := quiet_delivery_result off done
    rw [cpu, phase, task]
    refine ⟨?_, rfl⟩
    change (call.entry.context.set .rax value).get .rax = value
    simp [Machine.ThreadContext.set, Machine.ThreadContext.get]

theorem reply_quiet_call_result {s u : KernelState} {tid : Tid} {r : Result} {value es answers}
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (out : r.outcome = .returns value) (quiet : (r.kernel.task? tid).all (fun t => !t.signalPending))
    (done : Engine.completeSyscall P s tid r = .next u es) :
    (Edge.mk s (.reply answers) u es).call = some ⟨tid,(Engine.syscallNumber call.entry.context).toNat,
      Engine.syscallArguments call.entry.context,some value.toInt⟩ := by
  obtain ⟨rax, phase⟩ := completeSyscall_quiet_result out quiet done
  obtain ⟨task, found, user⟩ := Option.map_eq_some_iff.mp phase
  simp [Edge.call, call.selected, pending, found, user, rax]

/-- An accepted PID 1 resume cannot select the blocked task as the current
thread when the decision begins. -/
theorem pid1_resume_off_cpu {s u : KernelState} {task : Task} {entry wait answers es}
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : s.external.current ≠ some pid1 := by
  intro current
  obtain ⟨r, dispatched, _⟩ := resume_dispatch step
  have refused : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run
      ⟨s.external, answers, [], some [], Engine.cpuInfo P⟩ =
      .error (.invariant "a blocked task is current") := by
    simp [withDriverReleaseOnCompletion, resumeStep, found, blocked, current, bind,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.run,
      Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift]
  have err := (privconst% ProvableZdr.Gate.Contracts.Cleanup.Signals ProvableZdr.Gate.Proof.Cleanup.run_resume_failure)
    (s := s) (.inr ⟨_,rfl⟩) refused
  rw [err] at dispatched
  contradiction

/-- Ignoring a queued signal removes it before the recursive delivery step.
Every task has the same SIGKILL commitment at that recursive entry. -/
theorem delivery_ignored_branch {s : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    {info : Signal.Info}
    (chosen : (task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task)) = some info)
    (ignored : (proc.action info.number).ignores info.number = true) (fuel events interrupted growths) :
    let next := {s with external := dequeueSignal s.external tid task info}
    Engine.deliverSignalsUpTo P (fuel+1) s tid events interrupted growths =
      Engine.deliverSignalsUpTo P fuel next tid events interrupted growths ∧
    ∀ q, Dying q next = Dying q s := by
  constructor
  · rw [Engine.deliverSignalsUpTo]
    simp only [found, chosen, group, ignored, ite_true]
    rfl
  · exact fun q => dequeue_dying_preserved s tid q task info found

/-- A blocked caller can relinquish the CPU with an rseq refresh scheduled.
Both paths preserve the handler's process records and every task's signal fields. -/
theorem completeSyscall_blocked_signalView {s u : KernelState} {owner : Tid} {r : Syscalls.Result}
    {es} (blocked : r.outcome = .blocked)
    (done : Engine.completeSyscall P s owner r = .next u es) :
    processView u.external = processView r.kernel ∧
    ∀ q, (u.external.task? q).map taskSignalView = (r.kernel.task? q).map taskSignalView := by
  have refresh (q : Tid) : ((Rseq.scheduleRefreshFor r.kernel owner).task? q).map taskSignalView =
      (r.kernel.task? q).map taskSignalView := by
    rw [Rseq.scheduleRefreshFor, LinuxUserProofs.task?_modifyTask]
    by_cases eq : owner = q
    · subst q
      cases r.kernel.task? owner <;> simp [taskSignalView, Rseq.scheduleRefresh, Task.exitWork]
    · simp [eq]
  simp only [Engine.completeSyscall, Rseq.guardTransition, blocked] at done
  repeat' first | contradiction | split at done
  all_goals cases done
  all_goals exact ⟨rfl, fun q => by first | rfl | exact refresh q⟩

theorem completeSyscall_return_signalView {s u : KernelState} {tid : Tid} {r : Result} {value es}
    (out : r.outcome = .returns value) (quiet : (r.kernel.task? tid).all (fun t => !t.signalPending))
    (done : Engine.completeSyscall P s tid r = .next u es) :
    ∀ q, (u.external.task? q).map taskSignalView = (r.kernel.task? q).map taskSignalView := by
  simp only [Engine.completeSyscall, Rseq.guardTransition, out] at done
  split at done <;> try contradiction
  split at done <;> try (first | contradiction |
    simp only [apply_ite (fun x => x = Step.Result.next u es), reduceCtorEq, ite_self] at done)
  cases pending : r.kernel.pendingSyscall? tid with
  | none => simp [pending] at done
  | some call =>
    have lookup : r.kernel.task? tid = some call.task := Option.eq_some_of_isSome call.present
    simp only [pending] at done
    let resumed := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)
    have task : resumed.external.task? tid = some {call.task with phase := .user} := by
      simp [resumed, Engine.resumeSyscall, LinuxUserProofs.task?_setTask]
    have off : (resumed.external.task? tid).all (fun t => !t.signalPending) := by
      rw [task]
      change (!call.task.signalPending) = true
      simpa [lookup] using quiet
    intro q
    have frame := quiet_delivery_signalView (q := q) off done
    rw [frame]
    by_cases eq : tid = q
    · subst q
      rw [task, lookup]
      have pendingPhase : call.task.phase.syscallEntry?.isSome = true := call.pending
      cases phase : call.task.phase <;> simp [phase, Task.Phase.syscallEntry?] at pendingPhase
      simp [taskSignalView, Task.exitWork, phase]
    · simp [resumed, Engine.resumeSyscall, LinuxUserProofs.task?_setTask, eq]

/-- Finishing delivery may clear the wake flag and settle an interrupted
syscall's registers. The signal queues and death commitment do not change. -/
theorem delivery_zero_frame {s u : KernelState} {tid : Tid} {events after interrupted growths}
    (step : Engine.deliverSignalsUpTo P 0 s tid events interrupted growths = .next u after) :
    processView u.external = processView s.external ∧ after = events ∧
      ∀ q, Dying q u = Dying q s ∧
        (u.external.task? q).map Task.pendingSignals = (s.external.task? q).map Task.pendingSignals := by
  let cleared := s.external.modifyTask tid fun t => {t with sharedSignalWake := false}
  let next := if (s.external.task? tid).any (·.sharedSignalWake) then cleared else s.external
  have ext : u.external = next ∧ after = events := by
    change (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := next} events interrupted = .next u after at step
    cases interrupted with
    | none => cases step; exact ⟨rfl,rfl⟩
    | some pair => obtain ⟨number,code⟩ := pair; cases step; exact ⟨rfl,rfl⟩
  obtain ⟨kernel, rfl⟩ := ext
  have view : processView u.external = processView s.external := by
    rw [kernel]; dsimp only [next]; split <;> rfl
  refine ⟨view, rfl, fun q => ?_⟩
  have task : (u.external.task? q).bind Task.exitWork = (s.external.task? q).bind Task.exitWork ∧
      (u.external.task? q).map Task.pendingSignals = (s.external.task? q).map Task.pendingSignals := by
    rw [kernel]; dsimp only [next]; split
    · dsimp only [cleared]; rw [LinuxUserProofs.task?_modifyTask]
      by_cases eq : tid = q
      · subst q; cases s.external.task? tid <;> simp [Task.exitWork]
      · simp [eq]
    · exact ⟨rfl,rfl⟩
  exact ⟨dying_of_tables q (congrArg Prod.fst view) task.1, task.2⟩

theorem delivery_no_candidate {s : KernelState} {tid : Tid} {task : Task}
    (found : s.external.task? tid = some task)
    (empty : (task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task)) = none)
    (fuel events interrupted growths) :
    Engine.deliverSignalsUpTo P (fuel+1) s tid events interrupted growths =
    Engine.deliverSignalsUpTo P 0 s tid events interrupted growths := by
  simp [Engine.deliverSignalsUpTo, found, empty]

/-- The reap and resource accounting performed by wait4 preserve the shared
signal queue, published status and commitment of each surviving process. -/
theorem wait4_retained_signals (k : KernelData) (child parent q : ProcessId) (usage : ResourceUsage)
    {p : Process} (found : ((k.reapProcess child).modifyProcess parent (fun g =>
      {g with reapedUsage := g.reapedUsage.add usage})).process? q = some p) :
    ∃ old, k.process? q = some old ∧ old.sharedPending = p.sharedPending ∧
      old.groupExit = p.groupExit ∧ old.leaderExitStatus = p.leaderExitStatus := by
  let view := fun (g : Process) => (g.sharedPending,g.groupExit,g.leaderExitStatus)
  have frame := modify_read view (k.reapProcess child) parent q
    (fun g => {g with reapedUsage := g.reapedUsage.add usage}) (fun _ => rfl)
  rw [found] at frame
  cases old : (k.reapProcess child).process? q with
  | none => simp [old] at frame
  | some prev =>
    have same : view prev = view p := by simpa [old] using frame.symm
    refine ⟨prev, ?_, congrArg Prod.fst same, congrArg (fun v => v.2.1) same,
      congrArg (fun v => v.2.2) same⟩
    change (k.processes.erase child)[q]? = some prev at old
    rw [Std.TreeMap.getElem?_erase] at old
    split at old <;> first | contradiction | exact old

/-- After dequeuing one signal, every entry still available at either queue of
the selected task was already available at that same queue before the dequeue. -/
theorem dequeue_queue_origin {k : KernelData} {tid : Tid} {task : Task} {proc : Process}
    (found : k.task? tid = some task) (group : k.process? task.process = some proc)
    (taken : Signal.Info) :
    let after := dequeueSignal k tid task taken
    ∃ t p, after.task? tid = some t ∧ after.process? task.process = some p ∧
      t.process = task.process ∧ p.signalActions = proc.signalActions ∧
      (∀ i ∈ t.pendingSignals, i ∈ task.pendingSignals) ∧
      (∀ i ∈ p.sharedPending, i ∈ proc.sharedPending) := by
  let mid := if task.pendingSignals.contains taken then
    k.setTask tid {task with pendingSignals := task.pendingSignals.erase taken}
    else k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase taken}
  have queues : ∃ t p, mid.task? tid = some t ∧ mid.process? task.process = some p ∧
      t.process = task.process ∧ p.signalActions = proc.signalActions ∧
      (∀ i ∈ t.pendingSignals, i ∈ task.pendingSignals) ∧
      (∀ i ∈ p.sharedPending, i ∈ proc.sharedPending) := by
    dsimp only [mid]
    split
    · exact ⟨{task with pendingSignals := task.pendingSignals.erase taken}, proc, by simp [LinuxUserProofs.task?_setTask], group, rfl, rfl,
        fun _ mem => List.mem_of_mem_erase mem, fun _ mem => mem⟩
    · refine ⟨task, {proc with sharedPending := proc.sharedPending.erase taken}, found, ?_, rfl,
        rfl, fun _ mem => mem, fun _ mem => List.mem_of_mem_erase mem⟩
      change (k.processes.modify task.process _)[task.process]? = _
      rw [Std.TreeMap.getElem?_modify_self, show k.processes[task.process]? = some proc from group]
      rfl
  obtain ⟨t,p, ht,hp, ident, actions, privateQ, sharedQ⟩ := queues
  let wake := fun (t : Task) =>
    {t with sharedSignalWake := !(t.unblockedSignals (mid.sharedPending t)).isEmpty}
  refine ⟨wake t, p, ?_, hp, ident, actions, privateQ, sharedQ⟩
  change (mid.modifyTask tid wake).task? tid = _
  simp [LinuxUserProofs.task?_modifyTask, ht]

/-- Across an entire child signal scan, including any number of ignored
entries, a first fatal SIGKILL requires an entry in one of the original queues. -/
theorem delivery_scan_first_sigkill (fuel : Nat) {s u : KernelState} {tid : Tid}
    {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (leader : task.process = tid.toProcessId) (other : tid ≠ pid1)
    (child : tid.toProcessId ≠ .namespaceInit) (parent : Pid1ProcessFacts s.external)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    {events interrupted growths es}
    (edge : Engine.deliverSignalsUpTo P fuel s tid events interrupted growths = .next u es)
    (before : Dying tid s = false) (after : Dying tid u = true) :
    ∃ info : Signal.Info, info.number = Signal.SIGKILL ∧
      (info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending) := by
  induction fuel generalizing s task proc with
  | zero =>
    have same := ((delivery_zero_frame edge).2.2 tid).1
    simp [before, after] at same
  | succ fuel ih =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none =>
      rw [delivery_no_candidate found chosen] at edge
      have same := ((delivery_zero_frame edge).2.2 tid).1
      simp [before, after] at same
    | some info =>
      have nonInit : task.process ≠ .namespaceInit := by simpa [leader] using child
      cases ignored : (proc.action info.number).ignores info.number with
      | true =>
        let next := dequeueSignal s.external tid task info
        obtain ⟨scan, preserved⟩ := delivery_ignored_branch found group chosen ignored fuel events interrupted growths
        rw [scan] at edge
        obtain ⟨t,p, ht,hp,ident,actions,privateQ,sharedQ⟩ := dequeue_queue_origin found group info
        have sameAction (n : Nat) : p.action n = proc.action n := by simp [Process.action, actions]
        have newGroup : next.process? t.process = some p := by rw [ident]; exact hp
        obtain ⟨original, killed, source⟩ := ih ht newGroup (ident.trans leader)
          (dequeue_child_parent parent other nonInit info)
          (fun n => by simpa only [sameAction] using defaults n) edge ((preserved tid).trans before)
        exact ⟨original,killed,source.imp (privateQ _) (sharedQ _)⟩
      | false =>
        have defaulted := defaults info.number ignored
        cases action : Signal.defaultAction info.number with
        | terminate core =>
          exact ⟨info, delivery_first_sigkill found group chosen leader other child parent ignored
            defaulted action fuel events interrupted growths edge before after⟩
        | ignore | stop =>
          rw [Engine.deliverSignalsUpTo] at edge
          simp [found, chosen, group, ignored, defaulted, KernelData.unkillable, nonInit, action] at edge

theorem onUserReturn_dying {result : Step.Result} {u : KernelState} {tid : Tid} {es}
    (done : Rseq.onUserReturn tid result = .next u es) :
    ∃ mid, result = .next mid es ∧ ∀ q, Dying q mid = Dying q u := by
  cases result <;> try contradiction
  rename_i mid events
  simp only [Rseq.onUserReturn] at done
  cases ref : Rseq.refreshIfNotified mid.external tid with
  | error stop => rw [ref] at done; cases stop <;> contradiction
  | ok k =>
    rw [ref] at done
    cases done
    refine ⟨mid,rfl, fun q => ?_⟩
    unfold Rseq.refreshIfNotified at ref
    split at ref
    · have other : tid ≠ (⟨tid.val+1⟩ : Tid) := by
        intro eq
        have bad := congrArg Tid.val eq
        change tid.val = tid.val+1 at bad
        omega
      apply dying_of_tables q (congrArg Prod.fst (rseq_refresh_other other ref).1).symm
      have views := congrArg (fun v => v.bind (fun row => row.2.2.1)) (rseq_refresh_view (q := q) ref)
      change (mid.external.task? q).bind Task.exitWork = (k.task? q).bind Task.exitWork
      cases lhs : mid.external.task? q <;> cases rhs : k.task? q <;>
        simpa only [lhs,rhs,Option.map_some,Option.map_none,Option.bind_some,Option.bind_none,taskSignalView]
          using views.symm
    · cases ref; rfl

theorem deliverSignals_first_sigkill {s u : KernelState} {tid : Tid}
    {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (leader : task.process = tid.toProcessId) (other : tid ≠ pid1)
    (child : tid.toProcessId ≠ .namespaceInit) (parent : Pid1ProcessFacts s.external)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    {events interrupted growths es}
    (edge : Engine.deliverSignals P s tid events interrupted growths = .next u es)
    (before : Dying tid s = false) (after : Dying tid u = true) :
    ∃ info : Signal.Info, info.number = Signal.SIGKILL ∧
      (info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending) := by
  unfold Engine.deliverSignals at edge
  rw [found] at edge
  obtain ⟨mid, scan, frame⟩ := onUserReturn_dying edge
  have dying := (frame tid).trans after
  cases pending : task.signalPending with
  | true =>
    simp only [pending, ite_true] at scan
    exact delivery_scan_first_sigkill _ found group leader other child parent defaults scan before dying
  | false =>
    simp only [pending, Bool.false_eq_true, ite_false] at scan
    have same : mid.external = s.external := by
      cases interrupted with
      | none => cases scan; rfl
      | some pair => obtain ⟨number,code⟩ := pair; cases scan; rfl
    have eq := dying_of_tables (s := mid) (u := s) tid (congrArg KernelData.processes same)
      (congrArg (fun k : KernelData => (k.task? tid).bind Task.exitWork) same)
    simp [dying,before] at eq

/-- A pending signal resumes pause by marking the caller interrupted. The
signal remains queued until a scheduling decision selects that thread. -/
theorem pause_resume_body {ctx : Context} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (found : ctx.kernel.task? tid = some task) (blocked : task.phase = .blocked entry .pause)
    (offCPU : ctx.kernel.current ≠ some tid) (pending : task.signalPending = true) :
    let active := {ctx.kernel with current := some tid}.setTask tid {task with phase := .syscall entry}
    let parked := active.setTask tid {task with phase := .interrupted entry .ERESTARTNOHAND}
    (resumeStep tid).run ctx = .ok (0,{ctx with kernel := {parked with current := ctx.kernel.current}}) := by
  have restart : Errno.restartCode? Errno.ERESTARTNOHAND.result = some .ERESTARTNOHAND := by decide
  have saves : (Errno.ERESTARTNOHAND.result == Errno.ERESTART_RESTARTBLOCK.result) = false := by decide
  have distinct : Errno.ERESTARTNOHAND.result ≠ Errno.ERESTART_RESTARTBLOCK.result := by decide
  simp [resumeStep, waitOperations, found, blocked, beq_eq_false_iff_ne.mpr offCPU, pending, distinct,
    readIfNext, peekAnswer?, restart, saves, setKernel, getCurrentTask, modifyCurrentTask,
    getCurrent, modifyKernel, KernelData.currentTask?, LinuxUserProofs.task?_setTask,
    Wait.releaseOrder, Wait.references, setReleased_eq, KernelData.releaseOutputs_self,
    KernelData.releaseOutputs_of_sockets,
    bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
    Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    liftM, monadLift, MonadLift.monadLift, StateT.lift]
  all_goals rfl

/-- Successful resume bodies pass their entire context through the optional
driver release when all KVM objects remain referenced. -/
theorem resume_completion_of_body {ctx last : Context} {tid : Tid} {t : Task} {value}
    (found : ctx.kernel.task? tid = some t) (ran : (resumeStep tid).run ctx = .ok (value,last))
    (referenced : last.kernel.allKvmReferenced = true) :
    (withDriverReleaseOnCompletion tid (resumeStep tid)).run ctx = .ok (value,last) := by
  have release := releaseUnheld_run_of_allKvmReferenced t.space last referenced
  simp only [StateT.run] at ran
  simp only [withDriverReleaseOnCompletion, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, found, ran, pure, StateT.pure, StateT.run, Except.bind, Except.pure]
  split <;> simp [Driver.releaseUnheld, release, pure, StateT.pure, Except.pure, bind,
    StateT.bind, Except.bind]

/-- Transport any successful resume body to its accepted Engine.step. It is
enough to know the handler context before driver release and stack retry. -/
theorem resume_edge_of_body {s u : KernelState} {tid : Tid} {t : Task} {answers es value}
    {last : Context} (found : s.external.task? tid = some t)
    (ran : (resumeStep tid).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = .ok (value,last))
    (referenced : last.kernel.allKvmReferenced = true)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    u.external = last.kernel ∧ es = last.events ∧ last.answers = [] := by
  have released := resume_completion_of_body (ctx := ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩)
    found ran referenced
  have grown := growingStacks_run_ok _ ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ _ _ released
  obtain ⟨r,dispatch,ext,events⟩ := resume_dispatch step
  simp only [Syscalls.run, Syscalls.resume, runOutcome, StateT.run_map, grown,
    bind, Except.bind, Except.map, pure, Except.pure] at dispatch
  cases remaining : last.answers with
  | nil =>
    simp [remaining, Functor.map, Except.map] at dispatch
    subst r
    exact ⟨ext,events,rfl⟩
  | cons a rest => simp [remaining, Functor.map, Except.map, throw, throwThe, MonadExceptOf.throw] at dispatch

theorem pause_resume_signalView {s u : KernelState} {tid : Tid} {task : Task}
    {entry : SyscallEntry} {answers es} (noKvm : NoKvm s.external)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry .pause)
    (offCPU : s.external.current ≠ some tid) (pending : task.signalPending = true)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    processView u.external = processView s.external ∧ es = [] ∧
      ∀ q, (u.external.task? q).map taskSignalView = (s.external.task? q).map taskSignalView := by
  let ctx : Context := ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩
  let active := {ctx.kernel with current := some tid}.setTask tid {task with phase := .syscall entry}
  let parked := active.setTask tid {task with phase := .interrupted entry .ERESTARTNOHAND}
  let last := {ctx with kernel := {parked with current := ctx.kernel.current}}
  have raw : (resumeStep tid).run ctx = .ok (0,last) := pause_resume_body found blocked offCPU pending
  have retained : NoKvm last.kernel := ⟨noKvm.files,noKvm.vms⟩
  obtain ⟨kernel,events,_⟩ := resume_edge_of_body found raw retained.allKvmReferenced step
  rw [kernel]
  refine ⟨rfl,events,fun q => ?_⟩
  change (parked.task? q).map taskSignalView = _
  by_cases eq : tid = q
  · subst q
    simp [parked, LinuxUserProofs.task?_setTask, found, taskSignalView, Task.exitWork, blocked]
  · dsimp only [parked,active]
    simp only [LinuxUserProofs.task?_setTask,if_neg eq]
    rfl

private theorem resume_reject_body {s : KernelState} {tid : Tid} {answers} {err : Stop}
    (kind : err = .input .invalid ∨ ∃ why, err = .invariant why)
    (failed : (withDriverReleaseOnCompletion tid (resumeStep tid)).run
      ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = .error err) :
    Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .error err := by
  let body := withDriverReleaseOnCompletion tid (resumeStep tid)
  have stopped : (growingStacks body).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ = .error err := by
    unfold growingStacks
    conv => lhs; whnf
    dsimp only [body]
    rw [failed]
    rcases kind with rfl | ⟨_,rfl⟩ <;> rfl
  change Syscalls.run _ _ (growingStacks body) _ = _
  simp only [Syscalls.run,runOutcome,StateT.run_map,stopped]
  rfl

theorem pause_resume_frames {s u : KernelState} {tid : Tid} {task : Task}
    {entry : SyscallEntry} {answers es} (noKvm : NoKvm s.external)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry .pause)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    processView u.external = processView s.external ∧ es = [] ∧
      ∀ q, (u.external.task? q).map taskSignalView = (s.external.task? q).map taskSignalView := by
  obtain ⟨r,dispatch,_⟩ := resume_dispatch step
  by_cases selected : s.external.current = some tid
  · have refused : (withDriverReleaseOnCompletion tid (resumeStep tid)).run
        ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ =
        .error (.invariant "a blocked task is current") := by
      simp [withDriverReleaseOnCompletion,resumeStep,found,blocked,selected,bind,StateT.bind,
        get,getThe,MonadStateOf.get,StateT.get,pure,StateT.run,Except.bind,Except.pure,
        throw,throwThe,MonadExceptOf.throw,StateT.lift]
    rw [resume_reject_body (.inr ⟨_,rfl⟩) refused] at dispatch
    contradiction
  · cases pending : task.signalPending with
    | true => exact pause_resume_signalView noKvm found blocked selected pending step
    | false =>
      have refused : (withDriverReleaseOnCompletion tid (resumeStep tid)).run
          ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = .error (.input .invalid) := by
        simp only [withDriverReleaseOnCompletion,resumeStep,waitOperations,found,blocked,
          beq_eq_false_iff_ne.mpr selected,pending,bind,StateT.bind,get,getThe,MonadStateOf.get,
          StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,throw,throwThe,
          MonadExceptOf.throw,StateT.lift,Function.comp_def,Bool.false_eq_true,Bool.not_false,
          Bool.and_self,↓reduceIte]
      rw [resume_reject_body (.inl rfl) refused] at dispatch
      contradiction

namespace ProcOpen
open LinuxUser.Syscalls.Files

private theorem consume (k : KernelData) (id : OpenFileId) :
    exitTables (k.consumeEventfdCounter id).2 = exitTables k := by
  unfold KernelData.consumeEventfdCounter
  repeat first | rfl | split

private theorem irq (k : KernelData) (vm : KvmVmId) : exitTables (k.releaseKvmVmIrqfds vm) = exitTables k := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u => exitTables u = exitTables k) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (consume u reg.openFileId).trans before

private theorem release (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    exitTables (k.releaseKvm space «slots») = exitTables k := by
  have files : exitTables k.releaseKvmFiles = exitTables k := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := fun u => exitTables u = exitTables k) _ _ rfl
    rintro u prior ⟨id,f⟩ _
    dsimp only
    repeat first | exact prior | exact (irq u _).trans prior | split
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := fun u => exitTables u = exitTables k) _ _ files
  rintro u prior ⟨id,vm⟩ _
  dsimp only
  split
  · exact prior
  · unfold KernelData.destroyKvmVm
    split <;> first | exact prior | split <;> exact prior

private theorem driver_process_tables {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) :
    exitTables last.kernel = exitTables ctx.kernel := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  simp only [bind,Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair parsed
    cases ran
    exact release ctx.kernel space (fun id => !pair.1.contains id)

private theorem fill (k : KernelData) (file indices) : exitTables (k.fillHoles file indices) = exitTables k := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => exitTables u = exitTables k) _ _ rfl
  intro u ih _ _
  repeat' first | exact ih | split

private theorem sync (k : KernelData) (file) : exitTables (k.syncFile file) = exitTables k := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill k file _

private theorem contents (k : KernelData) (file sz) :
    exitTables (k.truncateFileContents file sz) = exitTables k := by
  unfold KernelData.truncateFileContents
  split <;> first | rfl | exact sync _ file

private theorem trunc (k : KernelData) (file sz c) : exitTables (k.truncateFile file sz c) = exitTables k := by
  unfold KernelData.truncateFile
  split <;> first | rfl | exact contents k file sz

local macro "procOpenSource" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.OpenReferences `ProvableZdr.Gate.Proof.Files.opened_source))

private theorem effect {k rs req} (choice : Open.Choice k rs req) :
    exitTables (Open.effect k rs req choice).kernel = exitTables k := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨rfl,_⟩ := procOpenSource got
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | rfl | exact trunc next file 0 rs.credentials
  | created => rfl
  | failed err why =>
    cases why <;> try rfl
    case truncation st => cases st <;> first | rfl | exact contents k _ 0

private theorem retry {α} (body : SysM α)
    (preserves : ∀ {ctx next v}, body.run ctx = .ok (v,next) → exitTables next.kernel = exitTables ctx.kernel)
    {ctx next v} (ran : (growingStacks body).run ctx = .ok (v,next)) :
    exitTables next.kernel = exitTables ctx.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack found
        have recurred := ih _ _ ran
        unfold StackGrowth.grow at recurred
        split at recurred <;> exact recurred
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact preserves ok
    · contradiction

/-- Every accepted open, including truncation, retry on stack growth and the
driver sweep, preserves the process table, notification and all task queues. -/
theorem open_dispatch_frames {k raw answers cpu result}
    (done : Syscalls.execute k 2 raw answers cpu = .ok result) :
    exitTables result.kernel = exitTables k ∧ ∃ v, result.outcome = .returns v := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v,last,space,post,ran,out,sweep,eq⟩ := Files.dispatch_return which done
  have same : exitTables last.kernel = exitTables k := retry _ (fun body => by
    obtain ⟨_,choice,_,actual,_⟩ := Files.open_run_effect body
    rw [actual]
    exact effect choice) ran
  rw [eq]
  exact ⟨(driver_process_tables sweep).trans same, v,out⟩

end ProcOpen

namespace ProcOpen
open LinuxUser.Syscalls.Files
private theorem driverFile (k : KernelData) (file) : exitTables (k.releaseDriverFile file) = exitTables k := by
  unfold KernelData.releaseDriverFile
  repeat' first | rfl | exact irq k _ | split

private theorem driverRefs (k : KernelData) (file) : exitTables (k.releaseDriverReferences file) = exitTables k := by
  have irq (s : KernelData) : exitTables (s.releaseEventfdIrqfd file) = exitTables s := by
    unfold KernelData.releaseEventfdIrqfd
    apply List.foldlRecOn (motive := fun u : KernelData => exitTables u = exitTables s) _ _ rfl
    rintro _ prior ⟨_,_⟩ _; exact prior
  have io (s : KernelData) : exitTables (s.releaseEventfdIoeventfds file) = exitTables s := by
    unfold KernelData.releaseEventfdIoeventfds
    apply List.foldlRecOn (motive := fun u : KernelData => exitTables u = exitTables s) _ _ rfl
    rintro _ prior ⟨_,_⟩ _; exact prior
  unfold KernelData.releaseDriverReferences
  repeat' first | rfl | exact (io _).trans (irq _) | split

theorem release_resource_tables (k : KernelData) (file) :
    exitTables (LinuxUserProofs.VM.releasedFileResources k file) = exitTables k := by
  unfold LinuxUserProofs.VM.releasedFileResources
  apply Eq.trans _ ((driverRefs _ file).trans (driverFile k file))
  generalize (k.releaseDriverFile file).releaseDriverReferences file = base
  unfold KernelData.dropUnopenedPipes
  dsimp only
  repeat' first | rfl | split

/-- The release of a description keeps the exit tables; a released socket leaves the socket
table only. -/
theorem release_file_tables (k : KernelData) (file) :
    exitTables (k.releaseOpenFile file) = exitTables k := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · rfl
  · have kept := release_resource_tables k file
    split <;> exact kept

theorem release_checked_tables {k u : KernelData} {file events} (_protocols : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE file = .ok (u,events)) : exitTables u = exitTables k := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  exact release_file_tables k file

theorem close_dispatch_frames {k raw answers cpu result} (protocols : OnlyVsockSockets k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok result) :
    exitTables result.kernel = exitTables k ∧ ∃ v, result.outcome = .returns v := by
  have which : catalog.lookup 3 = some (Handler.returning fun raw =>
    Close.execute (Close.Arguments.decode raw)) := rfl
  obtain ⟨v,last,sid,post,body,out,sweep,eq⟩ := Files.dispatch_return which ran
  refine ⟨?_,v,out⟩
  rw [eq]
  apply Eq.trans (driver_process_tables sweep)
  obtain same | ⟨table,descriptor,file,events,released⟩ := Files.close_run_release _ body
  · rw [same]
  · exact release_checked_tables (k := k.modifyFileTable table (·.erase descriptor)) protocols released

end ProcOpen

private def ReadsKernel {α : Type} (body : SysM α) : Prop :=
  ∀ ctx last value, body.run ctx = .ok (value,last) → last.kernel = ctx.kernel

private theorem reads_bind {α β : Type} {body : SysM α} {next : α → SysM β}
    (left : ReadsKernel body) (right : ∀ x, ReadsKernel (next x)) : ReadsKernel (body >>= next) := by
  intro ctx last value ran
  change ((body.run ctx).bind fun y => (next y.1).run y.2) = _ at ran
  cases first : body.run ctx with
  | error e => simp [first, Except.bind] at ran
  | ok pair =>
    exact (right pair.1 pair.2 last value (by simpa [first,Except.bind] using ran)).trans (left ctx pair.2 pair.1 first)

private theorem reads_pure {α : Type} (x : α) : ReadsKernel (pure x) := fun _ _ _ h => by cases h; rfl
private theorem reads_get : ReadsKernel (get : SysM Context) := fun _ _ _ h => by cases h; rfl
private theorem reads_throw {α : Type} (e : Stop) : ReadsKernel (throw e : SysM α) := fun _ _ _ h => by contradiction
private theorem reads_answer : ReadsKernel readAnswer := by
  intro ctx last value ran
  unfold readAnswer at ran
  cases rest : ctx.answers <;>
    simp [rest,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,set,MonadStateOf.set,StateT.set,
      StateT.run,pure,StateT.pure,Except.bind,Except.pure,throw,throwThe,MonadExceptOf.throw,StateT.lift] at ran
  obtain ⟨rfl,rfl⟩ := ran
  rfl

/-- Allocation of an I/O signal queue entry can consume an environmental
answer. Its preparation leaves the kernel intact on every successful path. -/
theorem io_prepare_kernel {sig : Nat} (source : sig = Signal.SIGPIPE ∨ sig = Signal.SIGXFSZ)
    (tid : Tid) (task : Task) (code : BitVec 32) : ReadsKernel (SendSignal.prepare tid task sig code) := by
  have notStop : sig ≠ Signal.SIGSTOP := by rcases source with rfl | rfl <;> decide
  have notKill : sig ≠ Signal.SIGKILL := by rcases source with rfl | rfl <;> decide
  have discard (pid : ProcessId) : ReadsKernel (SendSignal.discardInitStop pid sig) := by
    unfold SendSignal.discardInitStop
    simp only [bne_iff_ne.mpr notStop, Bool.true_or, ite_true]
    exact reads_pure false
  have ignore (k pid blocked action) : ReadsKernel (SendSignal.ignored k pid blocked action sig) := by
    unfold SendSignal.ignored
    simp only [beq_eq_false_iff_ne.mpr notKill, Bool.and_false, Bool.false_eq_true, ite_false]
    repeat' first | apply reads_pure | split
  unfold SendSignal.prepare
  repeat' first
    | apply reads_pure | apply reads_throw | apply reads_get | apply reads_answer
    | apply discard | apply ignore
    | apply reads_bind; rotate_left; intro x
    | split
    | unfold getCurrentTask | unfold getProcess | unfold SendSignal.action
    | unfold SendSignal.queueEntry | unfold readSucceedsOr
  all_goals
    dsimp only
    repeat' first | apply reads_pure | apply reads_throw | apply reads_answer
                  | apply reads_bind; rotate_left; intro x
                  | split | unfold readSucceedsOr

/-- Network and timer decisions preserve task records. External reaping may
repair a saved wait but preserves its task's queues, masks and exit work. -/
theorem environment_task_signalView {s u : KernelState} {d es} (step : Engine.step P s d = .next u es)
    (env : (∃ id ev, d = .network id ev) ∨ (∃ file a, d = .trigger file a) ∨ (∃ pid, d = .reapExternal pid))
    (q : Tid) : (u.external.task? q).map taskSignalView = (s.external.task? q).map taskSignalView := by
  rcases env with ⟨_,_,rfl⟩ | ⟨file,answers,rfl⟩ | ⟨pid,rfl⟩
  · have same := congrArg (fun x : KernelState => (x.external.task? q).map taskSignalView)
        (congrArg EngineSocketView.machine (network_view step))
    exact same
  · rcases LinuxUserProofs.VM.engine_trigger_every P s file answers with
      reject | ⟨_,_,_,_,_,_,_,expired,_⟩
    · rw [reject] at step; contradiction
    · rw [expired] at step; cases step; rfl
  · simp only [Engine.step] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i next got
    cases step
    unfold KernelData.reapExternal at got
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
    obtain ⟨_,_,_,_,rfl⟩ := got
    exact reap_task_signalView _ _ q

theorem dequeue_group_commitment (k : KernelData) (tid : Tid) (t : Task) (info : Signal.Info)
    (q : ProcessId) :
    ((dequeueSignal k tid t info).process? q).map Process.groupExit = (k.process? q).map Process.groupExit := by
  unfold dequeueSignal
  split
  · rfl
  · exact modify_read Process.groupExit k t.process q _ (fun _ => rfl)

private theorem finished_commitment {tid : Tid} {proc : Process} {status : ExitStatus}
    (committed : proc.groupExit = some status) {v u : KernelState} {ev interrupt grow out}
      (same : v.external.process? tid.toProcessId = some proc)
      (stop : Engine.deliverSignalsUpTo P 0 v tid ev interrupt grow = .next u out) :
      (u.external.process? tid.toProcessId).bind Process.groupExit = some status := by
    have tables : u.external.processes = v.external.processes := congrArg Prod.fst (delivery_zero_frame stop).1
    have lookup : u.external.process? tid.toProcessId = some proc := by
      simpa only [KernelData.process?,tables] using same
    rw [lookup]; exact committed

/-- A child that already has a group exit commitment retains the exact status
through an entire delivery scan, even if it dequeues another fatal signal. -/
theorem delivery_scan_keeps_commitment (fuel : Nat) {s u : KernelState} {tid : Tid}
    {task : Task} {proc : Process} {status : ExitStatus}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (leader : task.process = tid.toProcessId) (other : tid ≠ pid1)
    (child : tid.toProcessId ≠ .namespaceInit) (parent : Pid1ProcessFacts s.external)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    (committed : proc.groupExit = some status) {events interrupted growths es}
    (edge : Engine.deliverSignalsUpTo P fuel s tid events interrupted growths = .next u es) :
    (u.external.process? tid.toProcessId).bind Process.groupExit = some status := by
  induction fuel generalizing s task proc with
  | zero => exact finished_commitment committed (leader ▸ group) edge
  | succ fuel ih =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none => rw [delivery_no_candidate found chosen] at edge; exact finished_commitment committed (leader ▸ group) edge
    | some info =>
      have nonInit : task.process ≠ .namespaceInit := by simpa [leader] using child
      let mid : KernelState := {s with external := dequeueSignal s.external tid task info}
      obtain ⟨t,p, ht,hp,ident,actions,_,_⟩ := dequeue_queue_origin found group info
      have sameAction (n : Nat) : p.action n = proc.action n := by simp [Process.action, actions]
      have old := dequeue_group_commitment s.external tid task info task.process
      rw [hp,group] at old
      have held : p.groupExit = some status := (Option.some.inj old).trans committed
      have root := dequeue_child_parent parent other nonInit info
      cases ignored : (proc.action info.number).ignores info.number with
      | true =>
        rw [(delivery_ignored_branch found group chosen ignored fuel events interrupted growths).1] at edge
        exact ih (s := mid) ht (by rw [ident]; exact hp) (ident.trans leader) root
          (fun n => by simpa only [sameAction] using defaults n) held edge
      | false =>
        have defaulted := defaults info.number ignored
        cases action : Signal.defaultAction info.number with
        | terminate core =>
          rw [delivery_fatal_branch found group chosen nonInit ignored defaulted action] at edge
          have staged := (child_fatal_step (s := mid) root nonInit hp _ _ _ edge).1
          rw [← leader,staged,startGroupExit_commits _ hp,held]
          rfl
        | ignore | stop =>
          rw [Engine.deliverSignalsUpTo] at edge
          simp [found,chosen,group,ignored,defaulted,KernelData.unkillable,nonInit,action] at edge

theorem onUserReturn_processView {result : Step.Result} {u : KernelState} {tid : Tid} {es}
    (done : Rseq.onUserReturn tid result = .next u es) :
    ∃ mid, result = .next mid es ∧ processView u.external = processView mid.external := by
  cases result <;> try contradiction
  rename_i mid events
  simp only [Rseq.onUserReturn] at done
  cases ref : Rseq.refreshIfNotified mid.external tid with
  | error stop => rw [ref] at done; cases stop <;> contradiction
  | ok k =>
    rw [ref] at done
    cases done
    refine ⟨mid,rfl,?_⟩
    unfold Rseq.refreshIfNotified at ref
    split at ref
    · have distinct : tid ≠ (⟨tid.val+1⟩ : Tid) := by
        intro eq
        have bad := congrArg Tid.val eq
        change tid.val = tid.val+1 at bad
        omega
      exact (rseq_refresh_other distinct ref).1
    · cases ref; rfl

theorem deliverSignals_keeps_commitment {s u : KernelState} {tid : Tid}
    {task : Task} {proc : Process} {status : ExitStatus}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (leader : task.process = tid.toProcessId) (other : tid ≠ pid1)
    (child : tid.toProcessId ≠ .namespaceInit) (parent : Pid1ProcessFacts s.external)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    (committed : proc.groupExit = some status) {events interrupted growths es}
    (edge : Engine.deliverSignals P s tid events interrupted growths = .next u es) :
    (u.external.process? tid.toProcessId).bind Process.groupExit = some status := by
  unfold Engine.deliverSignals at edge
  rw [found] at edge
  obtain ⟨mid,scan,view⟩ := onUserReturn_processView edge
  have eq (pid : ProcessId) : u.external.process? pid = mid.external.process? pid :=
    congrArg (fun tables => tables.get? pid) (congrArg Prod.fst view)
  rw [eq]
  cases pending : task.signalPending with
  | true =>
    simp only [pending,ite_true] at scan
    exact delivery_scan_keeps_commitment _ found group leader other child parent defaults committed scan
  | false =>
    simp only [pending,Bool.false_eq_true,ite_false] at scan
    have same : mid.external = s.external := by
      cases interrupted with
      | none => cases scan; rfl
      | some pair => obtain ⟨number,code⟩ := pair; cases scan; rfl
    rw [same,← leader, group]; exact committed

/-- A retained child's queue is free of SIGKILL until its process is already
committed. This local implication suffices to exclude a first commitment at
signal delivery on an ordinary syscall return or a scheduling edge. -/
theorem delivery_no_first_commitment {s u : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (leader : task.process = tid.toProcessId) (other : tid ≠ pid1)
    (child : tid.toProcessId ≠ .namespaceInit) (parent : Pid1ProcessFacts s.external)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    (queues : ∀ info : Signal.Info, info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending →
        info.number = Signal.SIGKILL → Dying tid s = true)
    {events interrupted growths es}
    (edge : Engine.deliverSignals P s tid events interrupted growths = .next u es)
    (fresh : Dying tid s = false) : Dying tid u = false := by
  cases dying : Dying tid u with
  | false => rfl
  | true =>
    obtain ⟨i,number,source⟩ := deliverSignals_first_sigkill found group leader other child parent
      defaults edge fresh dying
    have committed := queues i source number
    simp [fresh] at committed

/-- Starting exit on a live leader cannot publish a new wait status on any PID.
This applies with an arbitrary intermediate kernel on a run or reply edge. -/
theorem staged_keeps_published (k : KernelData) (pid : ProcessId) (proc : Process) (st : ExitStatus)
    (found : k.process? pid = some proc) (live : proc.leaderExitStatus = none) :
    KeepsPublished k (startGroupExitMembers k pid proc st (k.threadsInOrder pid)) := by
  intro q status got
  by_cases same : compare pid q = .eq
  · obtain rfl := Std.LawfulEqOrd.eq_of_compare same
    obtain ⟨p, present,pub⟩ := Option.bind_eq_some_iff.mp got
    have unchanged := startGroupExit_leader k pid pid proc st (k.threadsInOrder pid)
    rw [present,found] at unchanged
    have cleared := (Option.some.inj unchanged).trans live
    simp [Process.exitStatus, cleared] at pub
  · rw [(startGroupExit_other k pid q proc st same).1] at got
    exact got

private theorem dequeue_process_field {α : Type} (k : KernelData) (tid : Tid) (t : Task)
    (info : Signal.Info) (q : ProcessId) (read : Process → α)
    (keep : ∀ p : Process, read {p with sharedPending := p.sharedPending.erase info} = read p) :
    ((dequeueSignal k tid t info).process? q).map read = (k.process? q).map read := by
  unfold dequeueSignal
  split
  · rfl
  · exact modify_read read k t.process q _ keep

private theorem kept_of_tables {k u : KernelData} (groups : u.processes = k.processes) :
    KeepsPublished k u := by
  intro q st got
  simpa only [KernelData.process?,groups] using got

theorem delivery_scan_keeps_published (fuel : Nat) {s u : KernelState} {tid : Tid}
    {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (other : tid ≠ pid1) (child : task.process ≠ .namespaceInit) (parent : Pid1ProcessFacts s.external)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    (live : proc.leaderExitStatus = none) {events interrupted growths es}
    (edge : Engine.deliverSignalsUpTo P fuel s tid events interrupted growths = .next u es) :
    KeepsPublished s.external u.external := by
  induction fuel generalizing s task proc with
  | zero => exact kept_of_tables (congrArg Prod.fst (delivery_zero_frame edge).1)
  | succ fuel ih =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none =>
      rw [delivery_no_candidate found chosen] at edge
      exact kept_of_tables (congrArg Prod.fst (delivery_zero_frame edge).1)
    | some info =>
      let mid : KernelState := {s with external := dequeueSignal s.external tid task info}
      obtain ⟨t,p, ht,hp,ident,actions,_,_⟩ := dequeue_queue_origin found group info
      have sameAction (n : Nat) : p.action n = proc.action n := by simp [Process.action,actions]
      have lead := dequeue_process_field s.external tid task info task.process Process.leaderExitStatus (fun _ => rfl)
      rw [hp,group] at lead
      have stillLive : p.leaderExitStatus = none := (Option.some.inj lead).trans live
      have root := dequeue_child_parent parent other child info
      have first : KeepsPublished s.external mid.external := by
        intro q st got
        have value := dequeue_process_field s.external tid task info q Process.exitStatus (fun _ => rfl)
        obtain ⟨now, present, published⟩ := Option.bind_eq_some_iff.mp got
        change (mid.external.process? q).map Process.exitStatus = _ at value
        rw [present] at value
        cases old : s.external.process? q with
        | none => simp [old] at value
        | some prev =>
          simp only [old,Option.map_some,Option.some.injEq] at value
          exact value.symm.trans published
      suffices next : KeepsPublished mid.external u.external from fun q st got => first q st (next q st got)
      cases ignored : (proc.action info.number).ignores info.number with
      | true =>
        rw [(delivery_ignored_branch found group chosen ignored fuel events interrupted growths).1] at edge
        exact ih (s := mid) ht (by rw [ident]; exact hp) (by simpa only [ident] using child) root
          (fun n => by simpa only [sameAction] using defaults n) stillLive edge
      | false =>
        have defaulted := defaults info.number ignored
        cases action : Signal.defaultAction info.number with
        | terminate core =>
          rw [delivery_fatal_branch found group chosen child ignored defaulted action] at edge
          rw [(child_fatal_step (s := mid) root child hp _ _ _ edge).1]
          exact staged_keeps_published _ _ _ _ hp stillLive
        | ignore | stop =>
          rw [Engine.deliverSignalsUpTo] at edge
          simp [found,chosen,group,ignored,defaulted,KernelData.unkillable,child,action] at edge

theorem deliverSignals_keeps_published {s u : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (other : tid ≠ pid1) (child : task.process ≠ .namespaceInit) (parent : Pid1ProcessFacts s.external)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    (live : proc.leaderExitStatus = none) {events interrupted growths es}
    (edge : Engine.deliverSignals P s tid events interrupted growths = .next u es) :
    KeepsPublished s.external u.external := by
  unfold Engine.deliverSignals at edge
  rw [found] at edge
  obtain ⟨mid,scan,view⟩ := onUserReturn_processView edge
  have post := kept_of_tables (k := mid.external) (u := u.external) (congrArg Prod.fst view)
  suffices first : KeepsPublished s.external mid.external from fun q st got => first q st (post q st got)
  cases pending : task.signalPending with
  | true =>
    simp only [pending,ite_true] at scan
    exact delivery_scan_keeps_published _ found group other child parent defaults live scan
  | false =>
    simp only [pending,Bool.false_eq_true,ite_false] at scan
    cases interrupted with
    | none => cases scan; exact kept_of_tables rfl
    | some pair => obtain ⟨number,code⟩ := pair; cases scan; exact kept_of_tables rfl

/-- Invert an accepted returning syscall before signal delivery. The
intermediate task is the handler's caller in user mode, with the same queues. -/
theorem completeSyscall_return_delivery {s u : KernelState} {tid : Tid} {r : Result} {v es}
    (out : r.outcome = .returns v) (completed : Engine.completeSyscall P s tid r = .next u es) :
    ∃ call : KernelData.PendingSyscall r.kernel tid,
      let mid := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry v)
      r.kernel.pendingSyscall? tid = some call ∧
      mid.external.task? tid = some {call.task with phase := .user} ∧
      call.task.exitWork = none ∧
      Engine.deliverSignals P mid tid r.events = .next u es := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,out] at completed
  split at completed <;> try contradiction
  split at completed <;> try (first | contradiction |
    simp only [apply_ite (fun x => x = Step.Result.next u es), reduceCtorEq, ite_self] at completed)
  cases pending : r.kernel.pendingSyscall? tid with
  | none => simp [pending] at completed
  | some call =>
    refine ⟨call,rfl,by simp [Engine.resumeSyscall,LinuxUserProofs.task?_setTask],?_,?_⟩
    · have pendingPhase : call.task.phase.syscallEntry?.isSome = true := call.pending
      cases phase : call.task.phase <;> simp [phase,Task.Phase.syscallEntry?] at pendingPhase
      simp [Task.exitWork,phase]
    · simpa only [pending] using completed

/-- Exit's notify stage removes the task before inspecting the remaining
members and invoking finishProcess. -/
private def removedLeader (k : KernelData) (tid : Tid) (pid : ProcessId) : KernelData :=
  let retired := (k.retireSignalTarget pid tid).rememberLeader pid
  { retired with
    current := none
    tasks := retired.tasks.erase tid
    time := {retired.time with observations := retired.time.observations.erase (.threadCpu tid)} }

theorem notify_stage_of_last_leader {ctx : Context} {tid : Tid} {task : Task} {work : Task.ExitWork}
    (selected : ctx.kernel.current = some tid) (current : ctx.kernel.currentTask? = some task)
    (stage : work.stage = .notify) (leader : tid = task.process.leaderTid)
    (child : task.process ≠ .namespaceInit) {proc : Process} {next : KernelData} {events}
    (noChildren : (removedLeader ctx.kernel tid task.process).childrenOf tid = [])
    (last : (removedLeader ctx.kernel tid task.process).tasks.toList.any
      (fun entry => entry.2.process == task.process) = false)
    (group : (removedLeader ctx.kernel tid task.process).process? task.process = some proc)
    (finish : (removedLeader ctx.kernel tid task.process).finishProcess task.process
      (proc.groupExit.getD work.status) work.status = .ok (next,events)) :
    (Exit.advance work).run ctx = .ok (.exits,{ctx with kernel := next, events := ctx.events ++ events}) := by
  let k := removedLeader ctx.kernel tid task.process
  have reparent : (privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.reparent) k tid task = pure k := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent))))
    simp [child,noChildren,k]
  have allowed : (privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit) k task.process =
      pure () := by
    change liftRequire (task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace) = pure ()
    simp [ProcessId.requireNotGlobalInit,child,liftRequire]
  simp only [Exit.advance,stage,getCurrent,getCurrentTask,selected,current,bind,StateT.bind,get,getThe,
    MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,beq_iff_eq.mpr leader,
    ite_true]
  let retired := (ctx.kernel.retireSignalTarget task.process tid).rememberLeader task.process
  have idKernel : {retired with
      current := none
      tasks := retired.tasks.erase tid
      time := {retired.time with observations := retired.time.observations.erase (.threadCpu tid)}} = k := rfl
  rw [idKernel]
  change k.childrenOf tid = [] at noChildren
  change k.tasks.toList.any _ = false at last
  change k.process? task.process = some proc at group
  change k.finishProcess task.process _ _ = _ at finish
  simp [reparent,allowed,last,group,finish,Except.mapError,bind,StateT.bind,pure,StateT.pure,Except.bind,Except.pure,
    liftM,monadLift,MonadLift.monadLift,StateT.lift,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]

/-- On every environment edge, a surviving child's liveness and SIGKILL
commitment are unchanged and no process exit is emitted. -/
private theorem alive_dying_of_exit_work {s u : KernelState} {tid : Tid} {p old : Process}
    (survives : u.external.process? tid.toProcessId = some p)
    (present : s.external.process? tid.toProcessId = some old)
    (group : old.groupExit = p.groupExit) (leader : old.leaderExitStatus = p.leaderExitStatus)
    (views : (u.external.task? tid).map Task.exitWork = (s.external.task? tid).map Task.exitWork) :
    Alive tid u = Alive tid s ∧ Dying tid u = Dying tid s := by
  have alive : (u.external.task? tid).any (fun t => t.exitWork.isNone) =
      (s.external.task? tid).any (fun t => t.exitWork.isNone) := by
    have eq := congrArg (fun v => v.any (fun row => row.isNone)) views
    cases hu : u.external.task? tid <;> cases hs : s.external.task? tid <;>
      simpa only [hu,hs,Option.map_some,Option.map_none,Option.any_some,Option.any_none,taskSignalView] using eq
  have dying : (u.external.task? tid).any (fun t => t.exitWork.any (fun w => isFatalKill w.status)) =
      (s.external.task? tid).any (fun t => t.exitWork.any (fun w => isFatalKill w.status)) := by
    have eq := congrArg (fun v => v.any (fun row => row.any (fun w => isFatalKill w.status))) views
    cases hu : u.external.task? tid <;> cases hs : s.external.task? tid <;>
      simpa only [hu,hs,Option.map_some,Option.map_none,Option.any_some,Option.any_none,taskSignalView] using eq
  constructor
  · change ((u.external.task? tid).any _ && (u.external.process? tid.toProcessId).any _) =
      ((s.external.task? tid).any _ && (s.external.process? tid.toProcessId).any _)
    simp only [alive,survives,present,Option.any_some,Process.exitStatus,group,leader]
  · let marked := fun (p : Process) => p.groupExit.any isFatalKill || p.exitStatus.any isFatalKill
    change ((u.external.process? tid.toProcessId).any marked || _) =
      ((s.external.process? tid.toProcessId).any marked || _)
    simp only [survives,present,Option.any_some,marked,Process.exitStatus,group,leader]
    exact congrArg (fun a => (p.groupExit.any isFatalKill || p.exitStatus.any isFatalKill) || a) dying

private theorem alive_dying_of_exit_fields {s u : KernelState} {tid : Tid} {p old : Process}
    (survives : u.external.process? tid.toProcessId = some p)
    (present : s.external.process? tid.toProcessId = some old)
    (group : old.groupExit = p.groupExit) (leader : old.leaderExitStatus = p.leaderExitStatus)
    (views : (u.external.task? tid).map taskSignalView = (s.external.task? tid).map taskSignalView) :
    Alive tid u = Alive tid s ∧ Dying tid u = Dying tid s := by
  apply alive_dying_of_exit_work survives present group leader
  have same := congrArg (fun row => row.map (fun fields => fields.2.1)) views
  simpa only [Option.map_map,Function.comp_def,taskSignalView] using same

private theorem alive_dying_of_retained_views {s u : KernelState} {tid : Tid} {p : Process}
    (survives : u.external.process? tid.toProcessId = some p)
    (present : s.external.process? tid.toProcessId = some p)
    (views : (u.external.task? tid).map taskSignalView = (s.external.task? tid).map taskSignalView) :
    Alive tid u = Alive tid s ∧ Dying tid u = Dying tid s :=
  alive_dying_of_exit_fields survives present rfl rfl views

theorem environment_provenance {s u : KernelState} {d es} {tid : Tid} {p : Process}
    (step : Engine.step P s d = .next u es)
    (env : (∃ id ev, d = .network id ev) ∨ (∃ file a, d = .trigger file a) ∨ (∃ pid, d = .reapExternal pid))
    (survives : u.external.process? tid.toProcessId = some p) :
    Alive tid u = Alive tid s ∧ Dying tid u = Dying tid s ∧
      KillCall tid ⟨s,d,u,es⟩ = false ∧ ∀ pid st, Event.exit pid st ∉ es := by
  have present := environment_process_retained step env survives
  have views := environment_task_signalView step env tid
  obtain ⟨alive, dying⟩ := alive_dying_of_retained_views survives present views
  refine ⟨alive, dying, ?_⟩
  rcases env with ⟨id,event,rfl⟩ | ⟨file,a,rfl⟩ | ⟨pid,rfl⟩
  · refine ⟨rfl,?_⟩
    obtain ⟨sock,found,enabled⟩ := network_enabled_of_step step
    rw [(network_step found enabled step).2]
    simp
  · refine ⟨rfl,?_⟩
    rcases LinuxUserProofs.VM.engine_trigger_every P s file a with reject | ⟨_,_,_,_,_,_,_,expired,_⟩
    · rw [reject] at step; contradiction
    · rw [expired] at step; cases step; simp
  · refine ⟨rfl,?_⟩
    simp only [Engine.step] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step; simp

/-- Local facts required of one retained child on an accepted edge. The
history argument and the index of the fork are supplied by the induction. -/
structure ChildKillTransition (tid : Tid) (e : Edge) : Prop where
  alive : Alive tid e.after = true → Alive tid e.before = true ∧ KillCall tid e = false
  first : Dying tid e.after = true → Dying tid e.before = false →
    Alive tid e.before = true ∧ KillCall tid e = true ∧ Delivered tid e = true
  delivery : Delivered tid e = true → ∃ core,
    (e.after.external.process? tid.toProcessId).bind Process.groupExit = some (.killed Signal.SIGKILL core)
  persists : ∀ core, (e.before.external.process? tid.toProcessId).bind Process.groupExit =
    some (.killed Signal.SIGKILL core) → (e.after.external.process? tid.toProcessId).bind
    Process.groupExit = some (.killed Signal.SIGKILL core)

/-- Assemble the frozen SIGKILL contract from the fork edge and single-edge
facts. Continuity supplies the actual retained record to each handler. -/
theorem sigkillProvenance_of_transitions
    (forkFresh : ∀ {h : List Edge} {e : Edge} {c : Call} {tid : Tid}, Reached installed h e.before →
      Engine.step P e.before e.decision = .next e.after e.events →
      permittedCall installed e c → e.call = some c → c.tid = pid1 → c.nr = 57 →
      c.result = some (Int.ofNat tid.val) → Dying tid e.after = false)
    (transition : ∀ {h : List Edge} {e : Edge} {tid : Tid} {p : Process}, Reached installed h e.before →
      Engine.step P e.before e.decision = .next e.after e.events →
      PermittedCalls installed h → (∀ c, e.call = some c → permittedCall installed e c) →
      (∃ (i : Nat) (fork : Edge) (c : Call), h[i]? = some fork ∧ fork.call = some c ∧ c.tid = pid1 ∧
        c.nr = 57 ∧ c.result = some (Int.ofNat tid.val) ∧
        ∀ j (x : Edge), i ≤ j → h[j]? = some x →
          (x.after.external.process? tid.toProcessId).isSome = true) →
      e.after.external.process? tid.toProcessId = some p → ChildKillTransition tid e) :
    SigkillProvenance installed := by
  intro h s boot calls i fork c tid atFork call caller number result continuous p st found published
  have reach := reached_of_bootPrefix boot
  obtain ⟨prior, accepted, _, policy⟩ := localFacts_of_bootPrefix boot calls atFork
  have fresh := forkFresh prior accepted (policy c call) call caller number result
  have frames : ∀ j (e : Edge), i < j → h[j]? = some e → ChildKillTransition tid e := by
    intro j e later atEdge
    obtain ⟨q, retained⟩ := Option.isSome_iff_exists.mp (continuous j e (Nat.le_of_lt later) atEdge)
    obtain ⟨source, step, past, allowed⟩ := localFacts_of_bootPrefix boot calls atEdge
    apply transition source step past allowed _ retained
    refine ⟨i, fork, c, ?_, call, caller, number, result, ?_⟩
    · simpa [List.getElem?_take, later] using atFork
    · intro n x lower atN
      by_cases inside : n < j
      · exact continuous n x lower (by simpa [List.getElem?_take, inside] using atN)
      · simp [List.getElem?_take, inside] at atN
  constructor
  · rintro ⟨core, rfl⟩
    exact deadline_of_sigkill_of_frames reach atFork fresh
      (fun j e hj pos => (frames j e hj pos).alive)
      (fun j e hj pos => (frames j e hj pos).first) found published
  · intro cut
    exact sigkill_of_deadline_of_frames reach found published continuous cut
      (fun j e hj pos delivered _ => (frames j e hj pos).delivery delivered)
      (fun j e core hj pos _ => (frames j e hj pos).persists core)

/-- The obligation for a handler that changes the published wait status.
Retention of the same published status needs no handler-specific history. -/
def NewExitPublication (e : Edge) : Prop :=
  ∀ tid (p : Process) st, e.after.external.process? tid.toProcessId = some p →
    p.exitStatus = some st →
    (e.before.external.process? tid.toProcessId).bind Process.exitStatus ≠ some st →
    StatusRange st ∧ ((e.after.external.current = none ∧
      e.after.external.notifyingChild = some tid.toProcessId) ∨
      (Event.exit tid.toProcessId st ∈ e.events ∧ (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge) tid e = true))

theorem exitProvenance_of_new_publications
    (publication : ∀ {h s d u es}, Reached installed h s →
      (match d with | .run _ | .reply _ | .resume .. | .schedule _ => True | _ => False) →
      Engine.step P s d = .next u es → PermittedCalls installed (h ++ [⟨s,d,u,es⟩]) →
      NewExitPublication ⟨s,d,u,es⟩) : ExitProvenance installed := by
  apply exitProvenance_of_taskSteps
  intro h s d u es prior kind step calls hist tid p st found published
  have present := Option.isSome_of_eq_some found
  by_cases same : (s.external.process? tid.toProcessId).bind Process.exitStatus = some st
  · cases old : s.external.process? tid.toProcessId with
    | none => simp [old] at same
    | some prev =>
      obtain ⟨range, pending | recorded⟩ := hist tid prev st old (by simpa [old] using same)
      · obtain ⟨events, selected⟩ := pending_exit_step pending.1 pending.2 same step
        exact ⟨range, .inr (RecordedExit.last (by simp [events]) selected present)⟩
      · exact ⟨range, .inr (recorded.snoc present)⟩
  · obtain ⟨range, pending | event⟩ := publication prior kind step calls tid p st found published same
    · exact ⟨range, .inl pending⟩
    · exact ⟨range, .inr (RecordedExit.last event.1 event.2 present)⟩

/-- Distinct Linux handler numbers across the measured parent, the pre-exec
child and the installed engine. This is a coverage bound for reply proofs. -/
def processHandlerNumbers : List Nat := gateReplyNumbers

theorem processHandler_of_permitted {m : Model} {e : Edge} {c : Call}
    (allowed : permittedCall m e c) : c.nr ∈ processHandlerNumbers := by
  have row := allowed.1
  split at row
  · exact (show [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] ⊆
      processHandlerNumbers by decide) row
  · split at row
    · exact (show Llama2c.allowedNumbers ⊆ processHandlerNumbers by decide) row
    · exact (show [1,33,34,59,117,119,231,302] ⊆ processHandlerNumbers by decide) row

private theorem live_not_dying {s : KernelState} {tid : Tid} (alive : Alive tid s = true) :
    Dying tid s = false := by
  change ((s.external.task? tid).any (fun t => t.exitWork.isNone) &&
    (s.external.process? tid.toProcessId).any (fun p =>
      p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone)) = true at alive
  change ((s.external.process? tid.toProcessId).any (fun p =>
    p.groupExit.any isFatalKill || p.exitStatus.any isFatalKill) ||
    (s.external.task? tid).any (fun t => t.exitWork.any (fun w => isFatalKill w.status))) = false
  cases ht : s.external.task? tid with
  | none => simp [ht] at alive
  | some t =>
    cases hp : s.external.process? tid.toProcessId with
    | none => simp [hp] at alive
    | some p =>
      simp [ht, hp, Bool.and_eq_true] at alive
      simp [ht, hp, alive.1, alive.2.1.1, alive.2.1.2]

private theorem exits_empty_without_exit (tid : Tid) (e : Edge)
    (absent : ∀ pid st, Event.exit pid st ∉ e.events) :
    (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits) tid e = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro st mem
  obtain ⟨event, seen, selected⟩ := List.mem_filterMap.mp mem
  cases event <;> first | contradiction | exact absent _ _ seen

private theorem transition_of_exit_fields {s u : KernelState} {d es} {tid : Tid} {p prev : Process}
    (present : u.external.process? tid.toProcessId = some p)
    (old : s.external.process? tid.toProcessId = some prev) (group : prev.groupExit = p.groupExit)
    (live : Alive tid u = Alive tid s) (dying : Dying tid u = Dying tid s)
    (noCall : KillCall tid ⟨s,d,u,es⟩ = false) (noExit : ∀ pid st, Event.exit pid st ∉ es) :
    ChildKillTransition tid ⟨s,d,u,es⟩ := by
  refine ⟨fun after => ⟨live ▸ after, noCall⟩, ?_, ?_, ?_⟩
  · intro after before
    simp [dying, before] at after
  · intro delivery
    change (Alive tid s && (Dying tid u || _)) = true at delivery
    have empty := exits_empty_without_exit tid ⟨s,d,u,es⟩ noExit
    rw [empty] at delivery
    simp only [List.any_nil, Bool.or_false, Bool.and_eq_true] at delivery
    have hfalse := live_not_dying delivery.1
    simp [dying, hfalse] at delivery
  · intro core commitment
    simpa only [present, old, Option.bind_some,group] using commitment

private theorem transition_of_retained_observations {s u : KernelState} {d es} {tid : Tid} {p : Process}
    (present : u.external.process? tid.toProcessId = some p)
    (old : s.external.process? tid.toProcessId = some p)
    (live : Alive tid u = Alive tid s) (dying : Dying tid u = Dying tid s)
    (noCall : KillCall tid ⟨s,d,u,es⟩ = false) (noExit : ∀ pid st, Event.exit pid st ∉ es) :
    ChildKillTransition tid ⟨s,d,u,es⟩ :=
  transition_of_exit_fields present old rfl live dying noCall noExit

theorem environment_childKillTransition {s u : KernelState} {d es} {tid : Tid} {p : Process}
    (step : Engine.step P s d = .next u es)
    (env : (∃ id ev, d = .network id ev) ∨ (∃ file a, d = .trigger file a) ∨ (∃ pid, d = .reapExternal pid))
    (present : u.external.process? tid.toProcessId = some p) :
    ChildKillTransition tid ⟨s,d,u,es⟩ := by
  obtain ⟨live, dying, noCall, noExit⟩ := environment_provenance step env present
  have old := environment_process_retained step env present
  exact transition_of_retained_observations present old live dying noCall noExit

/-- Local handlers only need to account for the child of a still-continuous
fork. The retained final record is passed separately for reaping decisions. -/
def ContinuousFork (h : List Edge) (tid : Tid) : Prop :=
  ∃ (i : Nat) (fork : Edge) (c : Call), h[i]? = some fork ∧ fork.call = some c ∧
    c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some (Int.ofNat tid.val) ∧
    ∀ j (x : Edge), i ≤ j → h[j]? = some x →
      (x.after.external.process? tid.toProcessId).isSome = true

/-- The local obligation for one observed syscall family or one task decision
without an observed syscall. It mentions no event index or deadline prefix. -/
structure HandlerProvenance (h : List Edge) (e : Edge) : Prop where
  publication : NewExitPublication e
  child : ∀ tid p, ContinuousFork h tid → e.after.external.process? tid.toProcessId = some p →
    ChildKillTransition tid e


/-- A single transport lemma for ordinary replies and resumes. Only the
retained rows, the absence of exit events and the syscall number matter. -/
theorem handlerProvenance_of_retained_views {h : List Edge} {e : Edge}
    (retained : ∀ pid p, e.after.external.process? pid = some p → e.before.external.process? pid = some p)
    (views : ∀ q, (e.after.external.task? q).map taskSignalView = (e.before.external.task? q).map taskSignalView)
    (noExit : ∀ pid st, Event.exit pid st ∉ e.events)
    (number : ∀ c, e.call = some c → c.nr ≠ 62) : HandlerProvenance h e := by
  constructor
  · intro tid p st present reported changed
    exact (changed (by simp [retained _ _ present, reported])).elim
  · intro tid p _ present
    have old := retained _ _ present
    obtain ⟨live, dying⟩ := alive_dying_of_retained_views present old (views tid)
    obtain ⟨s,d,u,es⟩ := e
    apply transition_of_retained_observations present old live dying _ noExit
    change ((Edge.mk s d u es).call.any _) = false
    cases got : (Edge.mk s d u es).call with
    | none => rfl
    | some c => simp [number c got]

namespace CredentialFrame

private def Action {α : Type} (act : SysM α) : Prop :=
  ∀ {ctx after value}, act.run ctx = .ok (value, after) →
    processView after.kernel = processView ctx.kernel ∧
    (∀ q, (after.kernel.task? q).map taskSignalView = (ctx.kernel.task? q).map taskSignalView) ∧
    after.events = ctx.events ∧ (NoKvm ctx.kernel → NoKvm after.kernel)

private theorem ret {α} (x : α) : Action (pure x) := by
  rintro _ _ _ ⟨⟩; exact ⟨rfl, fun _ => rfl,rfl,id⟩

private theorem stop {α} (err : Stop) : Action (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

private theorem seq {α β} {act : SysM α} {f : α → SysM β} (head : Action act)
    (tail : ∀ a, Action (f a)) : Action (act >>= f) := by
  intro ctx after value ran
  obtain ⟨a, mid, first, last⟩ := run_bind_ok ran
  obtain ⟨p1,t1,e1,k1⟩ := head first
  obtain ⟨p2,t2,e2,k2⟩ := tail a last
  exact ⟨p2.trans p1, fun q => (t2 q).trans (t1 q), e2.trans e1, fun safe => k2 (k1 safe)⟩

private theorem getState : Action (get : SysM Context) := by
  rintro _ _ _ ⟨⟩; exact ⟨rfl, fun _ => rfl,rfl,id⟩

private theorem answer : Action readAnswer := by
  rintro ⟨k,answers,events,failed,cpu⟩ _ _ ran
  cases answers <;> cases ran
  exact ⟨rfl, fun _ => rfl,rfl,id⟩

local macro "credential_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

private theorem task : Action getCurrentTask := by unfold getCurrentTask; repeat' credential_step
private theorem errors (es) : Action (readErrorAnswer? es) := by unfold readErrorAnswer?; repeat' credential_step
private theorem required_fact {α} (r : Recorded α) (fact : MissingFact) : Action (r.require fact) := by
  unfold Recorded.require Syscalls.liftRequire; repeat' credential_step
private theorem process_read : Action getProcess := by unfold getProcess; repeat' credential_step
private theorem current_read : Action getCurrent := by unfold getCurrent; repeat' credential_step
private theorem peek_error : Action peekError? := by unfold peekError? peekAnswer?; repeat' credential_step

private theorem credentials (f : Task → Credentials) :
    Action (modifyCurrentTask fun t => {t with credentials := f t}) := by
  intro ctx after value ran
  unfold modifyCurrentTask at ran
  obtain ⟨tid, m1, first, rest⟩ := run_bind_ok ran
  obtain ⟨t, m2, second, last⟩ := run_bind_ok rest
  cases selected : ctx.kernel.current with
  | none => simp [getCurrent,selected,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,
      throw,throwThe,MonadExceptOf.throw,StateT.lift,StateT.run,Except.bind,Except.pure,pure] at first
  | some owner =>
    have h : owner = tid ∧ ctx = m1 := by
      simpa [getCurrent,selected,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,pure,
        StateT.pure,StateT.run,Except.bind,Except.pure] using first
    obtain ⟨who,mid⟩ := h
    subst tid
    subst m1
    obtain ⟨state,found⟩ := getCurrentTask_run second
    subst m2
    cases last
    refine ⟨rfl,fun q => ?_,rfl,fun old => ⟨old.files,old.vms⟩⟩
    change ((ctx.kernel.setTask owner _).task? q).map _ = _
    rw [LinuxUserProofs.task?_setTask]
    by_cases eq : owner = q
    · subst q
      have known : ctx.kernel.task? owner = some t := by simpa [KernelData.currentTask?,selected] using found
      simp [known,taskSignalView,Task.exitWork]
    · simp [eq]

private theorem branch (cond : Prop) [Decidable cond] {α} (yes no : SysM α)
    (left : Action yes) (right : Action no) : Action (if cond then yes else no) := by
  split <;> assumption

theorem setresid (kind : Setresid.Kind) (raw) : Action (Setresid.execute kind raw) := by
  unfold Setresid.execute
  cases kind <;> dsimp only <;> repeat' first
    | with_reducible apply branch
    | with_reducible exact task
    | with_reducible apply errors
    | with_reducible apply credentials
    | with_reducible apply required_fact
    | with_reducible exact process_read
    | with_reducible exact current_read
    | with_reducible exact peek_error
    | credential_step

/-- Both credential handlers retain the child's signal and exit fields through
the post-dispatch driver sweep. -/
theorem dispatch {k nr raw answers cpu result} (number : nr = 117 ∨ nr = 119)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    processView result.kernel = processView k ∧
    (∀ q, (result.kernel.task? q).map taskSignalView = (k.task? q).map taskSignalView) ∧
    ∃ v, result.outcome = .returns v := by
  have transport (kind : Setresid.Kind)
      (which : catalog.lookup nr = some (Handler.returning (Setresid.execute kind))) :
      processView result.kernel = processView k ∧
      (∀ q, (result.kernel.task? q).map taskSignalView = (k.task? q).map taskSignalView) ∧
      ∃ v, result.outcome = .returns v := by
    obtain ⟨v,last,space,post,ran,out,sweep,endState⟩ := Files.dispatch_return which done
    obtain ⟨proc, tasks, _, _⟩ := setresid kind raw ran
    have driver := ProcOpen.driver_process_tables sweep
    rw [endState]
    exact And.intro ((congrArg Prod.fst driver).trans proc) (And.intro (fun (q : Tid) =>
      (congrArg (fun t => (t.get? q).map taskSignalView) (congrArg Prod.snd driver)).trans
        (tasks q)) (Exists.intro v out))
  rcases number with rfl | rfl
  · exact transport .user rfl
  · exact transport .group rfl

private theorem dispatch_events_aux {k nr raw answers cpu result} (kind : Setresid.Kind)
    (which : catalog.lookup nr = some (Handler.returning (Setresid.execute kind)))
    (safe : NoKvm k) (done : Syscalls.execute k nr raw answers cpu = .ok result) : result.events = [] := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only [bind,Except.bind] at done
  split at done <;> try contradiction
  rename_i returned eq
  obtain ⟨out,ctx⟩ := returned
  split at done <;> try contradiction
  cases done
  unfold withDriverReleaseOnReturn Handler.returning at eq
  obtain ⟨middle,mid,bodyRan,rest⟩ := run_bind_ok eq
  rw [StateT.run_map] at bodyRan
  cases handler : (Setresid.execute kind raw).run ⟨k,answers,[],none,cpu⟩ with
  | error stop => rw [handler] at bodyRan; contradiction
  | ok pair =>
    obtain ⟨v,last⟩ := pair
    rw [handler] at bodyRan
    cases bodyRan
    obtain ⟨task,pre,taskRan,releaseThen⟩ := run_bind_ok rest
    obtain ⟨same,_⟩ := getCurrentTask_run taskRan
    subst pre
    obtain ⟨⟨⟩,post,actual,finish⟩ := run_bind_ok releaseThen
    obtain ⟨_,_,events,kept⟩ := setresid kind raw handler
    have skip := releaseUnheld_run_of_allKvmReferenced task.space last (kept safe).allKvmReferenced
    change Kvm.releaseUnheld task.space last = .ok ((),post) at actual
    rw [skip] at actual
    cases actual
    cases finish
    exact events

theorem dispatch_events {k nr raw answers cpu result} (number : nr = 117 ∨ nr = 119)
    (safe : NoKvm k) (done : Syscalls.execute k nr raw answers cpu = .ok result) : result.events = [] := by
  rcases number with rfl | rfl
  · exact dispatch_events_aux .user rfl safe done
  · exact dispatch_events_aux .group rfl safe done

end CredentialFrame

/-- Return-to-user with no pending signal preserves the raw event list,
including when rseq refreshes the task's registered area. -/
theorem quiet_return_events {s u : KernelState} {tid : Tid} {r : Result} {v es}
    (out : r.outcome = .returns v) (quiet : (r.kernel.task? tid).all (fun t => !t.signalPending))
    (done : Engine.completeSyscall P s tid r = .next u es) : es = r.events := by
  obtain ⟨call,_,resumed,_,delivery⟩ := completeSyscall_return_delivery out done
  have found : r.kernel.task? tid = some call.task := Option.eq_some_of_isSome call.present
  have off : call.task.signalPending = false := by simpa [found] using quiet
  let mid := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry v)
  change Engine.deliverSignals P mid tid r.events = .next u es at delivery
  change mid.external.task? tid = _ at resumed
  have off' : ({call.task with phase := .user} : Task).signalPending = false := off
  have guard : Engine.deliverSignals P mid tid r.events = Rseq.onUserReturn tid (.next mid r.events) := by
    simp only [Engine.deliverSignals,resumed,off',Bool.false_eq_true,ite_false]
    rfl
  rw [guard] at delivery
  simp only [Rseq.onUserReturn] at delivery
  cases refreshed : Rseq.refreshIfNotified mid.external tid with
  | error stop => rw [refreshed] at delivery; cases stop <;> contradiction
  | ok next => rw [refreshed] at delivery; cases delivery; rfl

/-- Limit updates may change the process record and wait4 may reap it.
For either handler only the exit fields of each retained process matter. -/
theorem handlerProvenance_of_exit_work {h : List Edge} {e : Edge}
    (retained : ∀ pid p, e.after.external.process? pid = some p →
      ∃ old, e.before.external.process? pid = some old ∧ old.groupExit = p.groupExit ∧
        old.leaderExitStatus = p.leaderExitStatus)
    (views : ∀ q, (e.after.external.task? q).map Task.exitWork =
      (e.before.external.task? q).map Task.exitWork)
    (noExit : ∀ pid st, Event.exit pid st ∉ e.events)
    (number : ∀ c, e.call = some c → c.nr ≠ 62) : HandlerProvenance h e := by
  constructor
  · intro tid p st present reported changed
    obtain ⟨old, before, group, leader⟩ := retained _ _ present
    apply False.elim
    apply changed
    simpa only [before,Option.bind_some,Process.exitStatus,group,leader] using reported
  · intro tid p _ present
    obtain ⟨old, before, group, leader⟩ := retained _ _ present
    obtain ⟨live, dying⟩ := alive_dying_of_exit_work present before group leader (views tid)
    obtain ⟨s,d,u,es⟩ := e
    apply transition_of_exit_fields present before group live dying _ noExit
    change ((Edge.mk s d u es).call.any _) = false
    cases got : (Edge.mk s d u es).call with
    | none => rfl
    | some c => simp [number c got]

theorem handlerProvenance_of_exit_fields {h : List Edge} {e : Edge}
    (retained : ∀ pid p, e.after.external.process? pid = some p →
      ∃ old, e.before.external.process? pid = some old ∧ old.groupExit = p.groupExit ∧
        old.leaderExitStatus = p.leaderExitStatus)
    (views : ∀ q, (e.after.external.task? q).map taskSignalView =
      (e.before.external.task? q).map taskSignalView)
    (noExit : ∀ pid st, Event.exit pid st ∉ e.events)
    (number : ∀ c, e.call = some c → c.nr ≠ 62) : HandlerProvenance h e := by
  apply handlerProvenance_of_exit_work retained _ noExit number
  intro q
  have same := congrArg (fun row => row.map (fun fields => fields.2.1)) (views q)
  simpa only [Option.map_map,Function.comp_def,taskSignalView] using same

private theorem off_of_signal_view {k u : KernelData} {owner : Tid} {t : Task}
    (found : k.task? owner = some t) (quiet : t.signalPending = false)
    (view : (u.task? owner).map taskSignalView = (k.task? owner).map taskSignalView) :
    (u.task? owner).all (fun task => !task.signalPending) := by
  cases after : u.task? owner with
  | none => simp [after]
  | some next =>
    have eq : taskSignalView next = taskSignalView t := by simpa [found,after] using view
    have same := congrArg (fun row => row.2.2.2.1 ||
      !(row.2.2.1.filter fun info => !Signal.member row.2.2.2.2 info.number).isEmpty) eq
    change next.signalPending = t.signalPending at same
    simp [after,same,quiet]


def processSignalView (p : Process) :=
  (p.sharedPending, p.groupExit, p.leaderExitStatus)

/-- Equality includes both private and shared queues and preserves presence of
each task and process. Composition covers handlers with multiple updates. -/
structure SetterFrame (k u : KernelData) : Prop where
  tasks : ∀ q, (u.task? q).map taskSignalView = (k.task? q).map taskSignalView
  processes : ∀ q, (u.process? q).map processSignalView = (k.process? q).map processSignalView

namespace SetterFrame

theorem refl (k : KernelData) : SetterFrame k k := ⟨fun _ => rfl, fun _ => rfl⟩

theorem trans {k mid u : KernelData} (a : SetterFrame k mid) (b : SetterFrame mid u) :
    SetterFrame k u := ⟨fun q => (b.tasks q).trans (a.tasks q),
      fun q => (b.processes q).trans (a.processes q)⟩

theorem of_tables {k u : KernelData} (tasks : u.tasks = k.tasks) (procs : u.processes = k.processes) :
    SetterFrame k u := ⟨fun q => by simp only [KernelData.task?,tasks],
      fun q => by simp only [KernelData.process?,procs]⟩

theorem offset (k : KernelData) (id file n) : SetterFrame k (k.setOpenFileOffset id file n) := of_tables rfl rfl

theorem retained {k u : KernelData} (frame : SetterFrame k u) {pid p}
    (present : u.process? pid = some p) :
    ∃ old, k.process? pid = some old ∧ old.sharedPending = p.sharedPending ∧
      old.groupExit = p.groupExit ∧ old.leaderExitStatus = p.leaderExitStatus := by
  have same := frame.processes pid
  cases before : k.process? pid with
  | none => simp [present,before] at same
  | some old =>
    have eq : processSignalView old = processSignalView p := by simpa [present,before] using same.symm
    exact ⟨old,rfl,congrArg Prod.fst eq,congrArg (fun v => v.2.1) eq,congrArg (fun v => v.2.2) eq⟩

theorem provenance {h : List Edge} {e : Edge} (frame : SetterFrame e.before.external e.after.external)
    (events : ∀ pid st, Event.exit pid st ∉ e.events) (number : ∀ c, e.call = some c → c.nr ≠ 62) :
    HandlerProvenance h e := by
  apply handlerProvenance_of_exit_fields _ frame.tasks events number
  intro pid p present
  obtain ⟨old,before,_,group,leader⟩ := frame.retained present
  exact ⟨old,before,group,leader⟩

def Action {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx next value}, op.run ctx = .ok (value,next) → SetterFrame ctx.kernel next.kernel

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β}
    (first : Action a) (rest : ∀ x, Action (f x)) : Action (a >>= f) := by
  intro ctx last value ran
  obtain ⟨x,mid,left,right⟩ := run_bind_ok ran
  exact (first left).trans (rest x right)

theorem update (f : KernelData → KernelData) (footprint : ∀ k, SetterFrame k (f k)) :
    Action (modifyKernel f) := by
  rintro ctx _ _ ⟨⟩
  exact footprint ctx.kernel

end SetterFrame

namespace SetterFrame
theorem ret {α} (x : α) : Action (pure x) := by
  rintro _ _ _ ⟨⟩; exact .refl _

theorem stop {α} (err : Stop) : Action (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem getState : Action (get : SysM Context) := by rintro _ _ _ ⟨⟩; exact .refl _

theorem answer : Action readAnswer := by
  rintro ⟨k,answers,events,failed,cpu⟩ _ _ ran
  cases answers <;> cases ran; exact .refl _

/-- Reading several answers changes no kernel state (`readAnswers`). -/
theorem answers (count : Nat) : Action (readAnswers count) := by
  intro ctx last value ran
  unfold readAnswers at ran
  obtain ⟨c, mid, left, right⟩ := run_bind_ok ran
  cases left
  dsimp only at right
  split at right
  · first
      | cases right
      | (obtain ⟨_, _, bad, _⟩ := run_bind_ok right; cases bad)
  · first
      | (cases right; exact .refl _)
      | (obtain ⟨_, _, setRun, right⟩ := run_bind_ok right
         obtain ⟨_, _, setRun', right⟩ := run_bind_ok right
         cases setRun; cases setRun'; cases right; exact .refl _)

/-- A `List.mapM` whose every step keeps the frame keeps it. -/
theorem mapM_list {α β : Type} {f : α → SysM β} (body : ∀ a, Action (f a)) :
    ∀ xs : List α, Action (xs.mapM f)
  | [] => by rw [List.mapM_nil]; exact ret _
  | a :: xs => by
    rw [List.mapM_cons]
    exact SetterFrame.bind (body a) fun _ => SetterFrame.bind (mapM_list body xs) fun _ => ret _

macro "signal_setter_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible refine SetterFrame.bind ?_ (fun _ => ?_)
  | split)

theorem current : Action getCurrent := by unfold getCurrent; repeat' signal_setter_step
theorem task : Action getCurrentTask := by unfold getCurrentTask; repeat' signal_setter_step
theorem errors (es) : Action (readErrorAnswer? es) := by unfold readErrorAnswer?; repeat' signal_setter_step


def From (origin : KernelData) {α : Type} (act : SysM α) : Prop :=
  ∀ {ctx last val}, SetterFrame origin ctx.kernel → act.run ctx = .ok (val,last) → SetterFrame origin last.kernel

namespace From
theorem of_action {k} {α} {act : SysM α} (run : Action act) : From k act :=
  fun prior result => prior.trans (run result)

theorem seq {k} {α β} {act : SysM α} {f : α → SysM β}
    (first : From k act) (next : ∀ v, From k (f v)) : From k (act >>= f) := by
  intro ctx last val prior ran
  obtain ⟨v,mid,read,rest⟩ := run_bind_ok ran
  exact next v (first prior read) rest

theorem getContext {k} {α} (f : Context → SysM α)
    (next : ∀ ctx, SetterFrame k ctx.kernel → From k (f ctx)) : From k (get >>= f) :=
  fun {ctx _ _} prior ran => next ctx prior prior (by simpa only [StateT.run_bind,StateT.run_get,pure_bind] using ran)

theorem effect {k} (e : LinuxUser.Syscalls.Effect) (frame : SetterFrame k e.kernel) : From k (applyEffect e) := by
  rintro _ _ _ _ ⟨⟩; exact frame

theorem set {k u : KernelData} (frame : SetterFrame k u) : From k (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact frame

theorem branch {k α} (c : Prop) [Decidable c] (yes no : SysM α) (left : From k yes) (right : From k no) :
    From k (if c then yes else no) := by split <;> assumption

end From


theorem growing {α} {body : SysM α} (keeps : Action body) : Action (growingStacks body) := by
  intro ctx next v ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack mapping
        apply SetterFrame.trans _ (ih _ _ ran)
        unfold StackGrowth.grow
        split <;> exact SetterFrame.of_tables rfl rfl
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keeps accepted
    · contradiction


theorem userCopy {k u : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some u) : SetterFrame k u :=
  of_tables (copyToUser_frame ok).1.tasks (copyToUser_frame ok).1.processes

theorem returning {k nr raw answers cpu result body}
    (which : catalog.lookup nr = some (Handler.returning body)) (footprint : Action (body raw))
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : SetterFrame k result.kernel ∧
      ∃ v, result.outcome = .returns v := by
  obtain ⟨v,last,space,post,ran,out,sweep,endState⟩ := Files.dispatch_return which done
  have driver := ProcOpen.driver_process_tables sweep
  rw [endState]
  exact ⟨(footprint ran).trans (of_tables (congrArg Prod.snd driver) (congrArg (fun t => t.1.1) driver)),v,out⟩

namespace LimitPacket
local macro "packet" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible exact task
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible refine SetterFrame.bind ?_ (fun _ => ?_)
  | split)

private theorem succeeds (err) : Action (readSucceedsOr err) := by unfold readSucceedsOr; repeat' packet

private theorem access (access addr count) : Action (checkUserAccess access addr count) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first | with_reducible apply succeeds | (rintro _ _ _ ⟨⟩; exact .refl _) | packet

private theorem space : Action getAddressSpace := by unfold getAddressSpace; repeat' packet
private theorem process : Action getProcess := by unfold getProcess; repeat' packet

private theorem required {α} (r : Recorded α) (fact) : Action (r.require fact) := by
  unfold Recorded.require liftRequire
  repeat' packet

private theorem fault (count reachable) : Action (checkShortCopyFault count reachable) := by
  unfold checkShortCopyFault
  repeat' packet

private theorem choose (args target newRead) : Action (Prlimit64.Choice.read args target newRead) := by
  unfold Prlimit64.Choice.read
  repeat' packet

macro "setter_from_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact From.of_action space
  | with_reducible exact From.of_action process
  | with_reducible exact From.of_action task
  | with_reducible exact From.of_action current
  | with_reducible apply From.of_action (ret _)
  | with_reducible apply From.of_action (stop _)
  | with_reducible apply From.of_action (access ..)
  | with_reducible apply From.of_action (fault ..)
  | with_reducible apply From.of_action (choose ..)
  | with_reducible apply From.of_action (required ..)
  | with_reducible refine From.getContext _ (fun _ saved => ?_)
  | with_reducible apply From.branch
  | with_reducible refine From.seq ?_ (fun _ => ?_)
  | split)

/-- A user copy (`writeUserBytesEnd`, the copy with a known count) retains the frame. -/
private theorem copy_end (addr bytes count full) : Action (writeUserBytesEnd addr bytes count full) := by
  intro ctx last v ran
  suffices go : From ctx.kernel (writeUserBytesEnd addr bytes count full) from go (.refl _) ran
  unfold writeUserBytesEnd
  repeat' first
    | (apply From.set; exact SetterFrame.trans (by assumption) (userCopy (by assumption)))
    | setter_from_step

private theorem copy_count (addr bytes count full) : Action (writeUserBytesWithCount addr bytes count full) := by
  intro ctx last v ran
  suffices go : From ctx.kernel (writeUserBytesWithCount addr bytes count full) from go (.refl _) ran
  unfold writeUserBytesWithCount
  repeat' first
    | with_reducible apply From.of_action (copy_end ..)
    | setter_from_step

private theorem store {k u} (frame : SetterFrame k u) (address pair count) :
    From k (Prlimit64.storePair u address pair count) := by
  unfold Prlimit64.storePair
  repeat' first
    | (apply From.set; exact frame)
    | with_reducible apply From.of_action (copy_count ..)
    | setter_from_step

private theorem insert_limit (k : KernelData) (pid resource limit) :
    SetterFrame k (k.modifyProcess pid (fun p => {p with limits := p.limits.insert resource limit})) :=
  ⟨fun _ => rfl,fun q => modify_read processSignalView k pid q _ (fun _ => rfl)⟩

local macro "saved_frame" : tactic => `(tactic| first
  | assumption
  | exact SetterFrame.trans (by assumption) (insert_limit ..))

set_option maxHeartbeats 800000 in
theorem body (args : Prlimit64.Arguments) : Action (Prlimit64.execute args) := by
  intro ctx last val done_
  suffices keeps : From ctx.kernel (Prlimit64.execute args) from keeps (.refl _) done_
  unfold Prlimit64.execute
  repeat' first
    | (apply From.effect; saved_frame)
    | (apply store; saved_frame)
    | setter_from_step


end LimitPacket

theorem prlimit {k raw answers cpu result} (done : Syscalls.execute k 302 raw answers cpu = .ok result) :
    SetterFrame k result.kernel ∧ ∃ v, result.outcome = .returns v :=
  returning (body := fun raw => growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw)))
    rfl (growing (LimitPacket.body _)) done

end SetterFrame

namespace SetterFrame
namespace Random
open LimitPacket

private theorem bytes (count : Nat) : Action
    ((privconst% LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes) count) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Getrandom `LinuxUser.Syscalls.Getrandom.readBytes))))
  repeat' first
    | with_reducible exact answers _
    | (with_reducible refine mapM_list (fun _ => ?_) _)
    | signal_setter_step

private theorem choice (ready args) : Action (Getrandom.Choice.read ready args) := by
  unfold Getrandom.Choice.read
  repeat' signal_setter_step

private theorem effect {k a bytes e} (chosen : Getrandom.complete k a bytes = some e) :
    SetterFrame k e.kernel := by
  unfold Getrandom.complete at chosen
  let next := if !a.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k
  have readyEq : (if !a.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k) = next := rfl
  dsimp only at chosen
  rw [readyEq] at chosen
  have ready : SetterFrame k next := by unfold next; split <;> exact of_tables rfl rfl
  by_cases amount : bytes.length ≤ a.count
  · by_cases region : AddressSpace.isUserRange a.address.toNat a.count = true
    · cases stored : next.copyToUser a.address.toNat bytes with
      | none => simp [guard,amount,region,stored] at chosen
      | some u =>
        have same : e.kernel = u := by
          simp [guard,amount,region,stored] at chosen
          cases chosen; rfl
        rw [same]
        exact ready.trans (userCopy stored)
    · have no : AddressSpace.isUserRange a.address.toNat a.count = false := by simpa using region
      cases bytes with
      | nil => simp [guard,no] at chosen; cases chosen; exact ready
      | cons x xs =>
        have size : xs.length + 1 ≤ a.count := amount
        simp [guard,size,no] at chosen
        cases chosen
  · simp [guard,amount] at chosen
    cases chosen

private theorem body (args : Getrandom.Arguments) : Action (Getrandom.execute args) := by
  intro ctx last val done_
  suffices keeps : From ctx.kernel (Getrandom.execute args) from keeps (.refl _) done_
  unfold Getrandom.execute
  repeat' first
    | (apply From.effect; exact SetterFrame.trans (by assumption) (effect (by assumption)))
    | with_reducible exact From.of_action answer
    | with_reducible apply From.of_action (bytes _)
    | with_reducible apply From.of_action (choice ..)
    | setter_from_step

theorem dispatch {k raw answers cpu result} (done : Syscalls.execute k 318 raw answers cpu = .ok result) :
    SetterFrame k result.kernel ∧ ∃ v, result.outcome = .returns v :=
  returning (body := fun raw => growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw)))
    rfl (growing (body _)) done

end Random
end SetterFrame

namespace SetterFrame
/-- Discarding or replacing the result of an operation keeps its frame. -/
private theorem mapped {α β : Type} (v : β) {op : SysM α} (ok : Action op) :
    Action (Functor.mapConst v op) := by
  intro ctx last val ran
  cases result : op.run ctx with
  | error e =>
    change op ctx = .error e at result
    simp [Functor.mapConst,Functor.map,StateT.map,StateT.run,result,Except.map] at ran
  | ok pair =>
    obtain ⟨x,next⟩ := pair
    have atCtx : op ctx = .ok (x,next) := result
    simp [Functor.mapConst,Functor.map,StateT.map,StateT.run,atCtx] at ran
    obtain ⟨_,rfl⟩ := ran
    exact ok result

private theorem discarded : Action (discard readAnswer) := by
  rintro ⟨k,answers,es,growth,cpu⟩ last v ran
  cases answers <;> cases ran; exact .refl _

/-- An optional leading error answer, taken or left unread. -/
private theorem leading (takes : Errno → Prop) [DecidablePred takes] (strict : Bool) :
    Action (readLeadingError? takes strict) := by
  unfold readLeadingError? peekError? peekAnswer?
  repeat' first | with_reducible exact discarded | signal_setter_step

namespace ClockRead
open LinuxUser.Syscalls.Time

private theorem time (clock : Clock) : Action (readTime clock) := by
  have set (ts : TimeState) : Action (setTime ts) :=
    update (fun k => {k with time := ts}) (fun _ => of_tables rfl rfl)
  unfold readTime
  repeat' first
    | with_reducible apply set
    | signal_setter_step

private theorem copy_count (addr bytes count full) : Action (writeUserBytesWithCount addr bytes count full) :=
  LimitPacket.copy_count addr bytes count full

private theorem write (addr bytes full) : Action (writeUserBytes addr bytes full) := by
  unfold writeUserBytes
  repeat' first | with_reducible apply copy_count | signal_setter_step

/-- Timer expiry and both interrupt paths preserve signal and exit fields,
including a partial or faulting write of the remaining relative time. -/
theorem sleep_resume (s : Sleep) : Action (Nanosleep.resume s) := by
  unfold Nanosleep.resume readExpiry readAtOrAfter discard
  have mapped {α β : Type} (op : SysM α) (v : β) (ok : Action op) :
      Action (Functor.mapConst v op) := by
    intro ctx last val ran
    cases result : op.run ctx with
    | error e =>
      change op ctx = .error e at result
      simp [Functor.mapConst,Functor.map,StateT.map,StateT.run,result,Except.map] at ran
    | ok pair =>
      obtain ⟨x,next⟩ := pair
      have atCtx : op ctx = .ok (x,next) := result
      simp [Functor.mapConst,Functor.map,StateT.map,StateT.run,atCtx] at ran
      obtain ⟨_,rfl⟩ := ran
      exact ok result
  repeat' first | apply mapped | with_reducible apply time | signal_setter_step

theorem sleep_interrupt (s : Sleep) : Action (Nanosleep.interrupt s) := by
  unfold Nanosleep.interrupt
  repeat' first | with_reducible apply time | with_reducible apply write | signal_setter_step

end ClockRead
end SetterFrame

namespace SetterFrame.SocketCreate
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket.Create

private theorem create (a : Arguments) : Action (sockCreate a) := by
  unfold sockCreate
  repeat' first
    | with_reducible apply errors
    | signal_setter_step

private theorem reserve (table : FileTable) (lim : Nat) (ceiling : Option Nat) :
    Action (DescriptorReservationChoice.read table lim ceiling 0) := by
  unfold DescriptorReservationChoice.read
  repeat' signal_setter_step

private theorem table : Action getFileTable := by unfold getFileTable; repeat' signal_setter_step

private theorem limit (n : Nat) : Action (resourceLimit n) := by
  unfold resourceLimit
  repeat' first | with_reducible exact LimitPacket.process | with_reducible apply LimitPacket.required | signal_setter_step

private theorem allocation (errors uncovered gap) : Action (readErrorAnswerOrGap? errors uncovered gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft
  repeat' signal_setter_step

/-- The new socket and its open file leave the task and process tables alone. -/
private theorem install {k u : KernelData} (prior : SetterFrame k u) (sockets table fd file closeOnExec) :
    From k (setKernel ({u with sockets := sockets}.installOpenFile table fd file closeOnExec)) := by
  apply From.set
  exact prior.trans (of_tables rfl rfl)

private theorem body (a : Arguments) : Action (LinuxUser.Syscalls.Socket.Create.execute a) := by
  intro ctx last v done_
  suffices keeps : From ctx.kernel (LinuxUser.Syscalls.Socket.Create.execute a) from keeps (.refl _) done_
  unfold LinuxUser.Syscalls.Socket.Create.execute discard
  repeat' first
    | (apply install; assumption)
    | with_reducible apply From.of_action (create _)
    | with_reducible exact From.of_action table
    | with_reducible apply From.of_action (limit _)
    | with_reducible apply From.of_action (reserve ..)
    | with_reducible apply From.of_action (mapped _ (allocation ..))
    | setter_from_step

theorem dispatch {k} {raw : RawArguments} {answers cpu result} (_family : raw.arg1 = 40)
    (_kind : raw.arg2 = 0x80001) (_protocol : raw.arg3 = 0)
    (done : Syscalls.execute k 41 raw answers cpu = .ok result) :
    SetterFrame k result.kernel ∧ ∃ v, result.outcome = .returns v :=
  returning (body := fun raw => LinuxUser.Syscalls.Socket.Create.execute (Arguments.decode raw)) rfl (body _) done

end SetterFrame.SocketCreate

namespace SetterFrame.VirtualMemory
open LinuxUser.Syscalls.Memory

private theorem rangeChoice (n errors) : Action (RangeChoice.read n errors) := by
  unfold RangeChoice.read
  repeat' signal_setter_step

private theorem unmapChoice (space args) : Action (Munmap.Choice.read space args) := by
  unfold Munmap.Choice.read
  repeat' signal_setter_step

private theorem protectEffect (k sid space args choice) :
    SetterFrame k (Mprotect.effect k sid space args choice).kernel := by
  unfold Mprotect.effect
  repeat' first | exact of_tables rfl rfl | split

private theorem unmapEffect {space} (k sid args) (choice : Munmap.Choice space args) :
    SetterFrame k (Munmap.effect k sid args choice).kernel := by
  cases choice <;> cases valid : Munmap.valid args <;> simp only [Munmap.effect,valid,Bool.false_eq_true,ite_false,ite_true] <;> exact of_tables rfl rfl

private theorem protectBody (args) : Action (Mprotect.execute args) := by
  intro ctx last v done_
  suffices keeps : From ctx.kernel (Mprotect.execute args) from keeps (.refl _) done_
  unfold Mprotect.execute
  repeat' first
    | (apply From.effect; exact SetterFrame.trans (by assumption) (protectEffect ..))
    | with_reducible apply From.of_action (rangeChoice ..)
    | setter_from_step

private theorem unmapBody (args) : Action (Munmap.execute args) := by
  intro ctx last v done_
  suffices keeps : From ctx.kernel (Munmap.execute args) from keeps (.refl _) done_
  unfold Munmap.execute
  repeat' first
    | (apply From.effect; exact SetterFrame.trans (by assumption) (unmapEffect ..))
    | with_reducible apply From.of_action (unmapChoice ..)
    | setter_from_step

/-- Linux's answer to a break change the state does not decide. -/
private theorem brkChoice (unresolved crosses) : Action (Brk.Choice.read unresolved crosses) := by
  unfold Brk.Choice.read
  repeat' signal_setter_step

private theorem branchA {α} (c : Prop) [Decidable c] (yes no : SysM α)
    (l : Action yes) (r : Action no) : Action (if c then yes else no) := by split <;> assumption

set_option maxHeartbeats 2000000 in
private theorem brkBody (args) : Action (Brk.execute args) := by
  unfold Brk.execute
  repeat' first
    | with_reducible apply branchA
    | with_reducible exact task
    | with_reducible exact LimitPacket.space
    | with_reducible exact LimitPacket.process
    | with_reducible apply brkChoice
    | (apply update; intro k; exact of_tables rfl rfl)
    | signal_setter_step

theorem dispatch {k nr raw answers cpu result} (family : nr = 10 ∨ nr = 11 ∨ nr = 12)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : SetterFrame k result.kernel ∧
      ∃ v, result.outcome = .returns v := by
  rcases family with rfl | rfl | rfl
  · exact returning (body := fun a => Mprotect.execute (Mprotect.Arguments.decode a)) rfl (protectBody _) done
  · exact returning (body := fun a => Munmap.execute (Munmap.Arguments.decode a)) rfl (unmapBody _) done
  · exact returning (body := fun a => Brk.execute (Brk.Arguments.decode a)) rfl (brkBody _) done

end SetterFrame.VirtualMemory

/-- Private signal queues can gain I/O signals. Only SIGKILL origins,
exit work and the process's committed statuses matter here. -/
structure WeakSignalFrame (k u : KernelData) : Prop where
  work : ∀ q, (u.task? q).map Task.exitWork = (k.task? q).map Task.exitWork
  retained : ∀ q p, u.process? q = some p → ∃ old, k.process? q = some old ∧
    old.groupExit = p.groupExit ∧ old.leaderExitStatus = p.leaderExitStatus
  privateKill : ∀ q t, u.task? q = some t → ∀ i ∈ t.pendingSignals, i.number = Signal.SIGKILL →
    ∃ old, k.task? q = some old ∧ i ∈ old.pendingSignals
  sharedKill : ∀ q p, u.process? q = some p → ∀ i ∈ p.sharedPending, i.number = Signal.SIGKILL →
    ∃ old, k.process? q = some old ∧ i ∈ old.sharedPending

theorem SetterFrame.weak {k u} (f : SetterFrame k u) : WeakSignalFrame k u := by
  constructor
  · intro q
    have same := congrArg (fun row => row.map (fun fields => fields.2.1)) (f.tasks q)
    simpa only [Option.map_map,Function.comp_def,taskSignalView] using same
  · intro q p found
    obtain ⟨old,lookup,_,g,l⟩ := f.retained found
    exact ⟨old,lookup,g,l⟩
  · intro q t found i mem _
    have same := f.tasks q
    cases prev : k.task? q with
    | none => simp [found,prev] at same
    | some old =>
      have eq : taskSignalView t = taskSignalView old := by simpa [found,prev] using same
      have queue : t.pendingSignals = old.pendingSignals := congrArg (fun row => row.2.2.1) eq
      exact ⟨old,rfl,queue ▸ mem⟩
  · intro q p found i mem _
    obtain ⟨old,lookup,queue,_,_⟩ := f.retained found
    exact ⟨old,lookup,queue.symm ▸ mem⟩

theorem run_cases_of_task_views {s u : KernelState} {i : StepInputs} {es : List Event}
    (Q : KernelState → List Event → Prop) (frame : Files.GeneratedPlatformFrame)
    (ordinary : ∀ {v : KernelState}, s.external.processes = v.external.processes →
      (∀ q, (v.external.task? q).map taskSignalView = (s.external.task? q).map taskSignalView) → Q v [])
    (traps : ∀ (mid : KernelState) (tid : Tid) (ref : KernelData.TaskAt mid.external tid) trap,
      processView s.external = processView mid.external →
      (∀ q, (s.external.task? q).map taskSignalView = (mid.external.task? q).map taskSignalView) →
      Engine.trapped P mid ref trap i.failingFrameGrowths = .next u es →
      Q u es)
    (step : Engine.step P s (.run i) = .next u es) : Q u es := by
  cases current : s.external.current with
  | none =>
    simp only [Engine.step,current,Option.isNone_none,Bool.true_and] at step
    split at step <;> contradiction
  | some tid =>
    simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
    cases active : s.external.userExecution? tid with
    | none => simp [active] at step
    | some task =>
      simp only [active] at step
      cases ran : Attempt.run P s task i with
      | reject | gap => simp [ran] at step
      | completed x =>
        simp only [ran] at step
        cases step
        exact ordinary (congrArg Prod.fst (attempt_processFrame frame.signalFrame.processFrame i task (.inl ran)))
          (fun q => (attempt_signalFrame frame.signalFrame q i task (.inl ran)).symm)
      | syscall x =>
        simp only [ran] at step
        cases caller : x.external.userExecution? tid with
        | none => simp [caller] at step
        | some ref =>
          simp only [caller] at step
          cases step
          apply ordinary
          · exact congrArg Prod.fst (attempt_processFrame frame.signalFrame.processFrame i task (.inr (.inl ran)))
          intro q
          apply Eq.trans _ (attempt_signalFrame frame.signalFrame q i task (.inr (.inl ran))).symm
          change ((x.external.setTask tid _).task? q).map taskSignalView = _
          rw [LinuxUserProofs.task?_setTask]
          by_cases same : tid = q
          · subst q
            have f : x.external.task? tid = some ref.task := Option.eq_some_of_isSome ref.present
            have user : ref.task.phase.isUser = true := ref.user
            cases ph : ref.task.phase <;> simp [ph,Task.Phase.isUser] at user
            all_goals simp [f,taskSignalView,Task.exitWork,ph]
          · simp [same]
      | trap t x =>
        simp only [ran] at step
        cases ref : x.external.taskAt? tid with
        | none => simp [ref] at step
        | some who =>
          simp only [ref] at step
          exact traps x tid who t (attempt_processFrame frame.signalFrame.processFrame i task (.inr (.inr ⟨t,ran⟩)))
            (fun q => attempt_signalFrame frame.signalFrame q i task (.inr (.inr ⟨t,ran⟩))) step


theorem run_provenance_of_traps {h : List Edge} {s u i es}
    (frame : Files.GeneratedPlatformFrame)
    (traps : ∀ (mid : KernelState) (tid : Tid) (ref : KernelData.TaskAt mid.external tid) trap,
      processView s.external = processView mid.external →
      (∀ q, (s.external.task? q).map taskSignalView = (mid.external.task? q).map taskSignalView) →
      Engine.trapped P mid ref trap i.failingFrameGrowths = .next u es →
      HandlerProvenance h ⟨s,.run i,u,es⟩)
    (step : Engine.step P s (.run i) = .next u es) : HandlerProvenance h ⟨s,.run i,u,es⟩ := by
  have ordinary {v : KernelState} (groups : s.external.processes = v.external.processes)
      (tasks : ∀ q, (v.external.task? q).map taskSignalView = (s.external.task? q).map taskSignalView) :
      HandlerProvenance h ⟨s,.run i,v,[]⟩ := by
    apply handlerProvenance_of_retained_views _ tasks (by simp) (by intro c call; contradiction)
    intro pid p found
    change s.external.processes.get? pid = some p
    rwa [groups]
  exact run_cases_of_task_views (fun v log => HandlerProvenance h ⟨s,.run i,v,log⟩) frame (fun g ts => ordinary g ts) traps step

theorem schedule_current_provenance {h : List Edge} {s u tid es}
    (current : s.external.current = some tid) (step : Engine.step P s (.schedule tid) = .next u es) :
    HandlerProvenance h ⟨s,.schedule tid,u,es⟩ := by
  have same : HandlerProvenance h ⟨s,.schedule tid,s,[]⟩ :=
    (SetterFrame.refl s.external).provenance (by simp) (by intro c obs; contradiction)
  simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
  cases got : s.external.taskAt? tid with
  | none => simp [Engine.schedule,got] at step
  | some target =>
    cases phase : target.task.phase <;>
      simp only [Engine.schedule,got,current,BEq.rfl,↓reduceIte,Id.run,phase] at step <;>
      first | contradiction | (cases step; exact same)

private theorem set_task_from_source {k u : KernelData} (base : SetterFrame k u)
    {tid : Tid} {old next : Task} (found : k.task? tid = some old)
    (same : taskSignalView next = taskSignalView old) : SetterFrame k (u.setTask tid next) := by
  refine ⟨?_,base.processes⟩
  intro q
  rw [LinuxUserProofs.task?_setTask]
  by_cases eq : tid = q
  · subst q; simp [found,same]
  · simpa [eq] using base.tasks q

theorem schedule_quiet_frame {s u tid es}
    (quiet : (s.external.task? tid).all (fun t => !t.signalPending))
    (ready : ScheduleReady s tid) (step : Engine.step P s (.schedule tid) = .next u es) :
    SetterFrame s.external u.external ∧ es = [] := by
  obtain ⟨rfl,unchanged | ⟨target,k,found,_,outgoing,stage⟩⟩ := schedule_next quiet ready step
  · rw [unchanged.2]
    exact ⟨SetterFrame.refl _,rfl⟩
  · have saved : SetterFrame s.external k := by
      cases outgoing with
      | none | starting => exact .refl _
      | user _ task phase _ =>
        apply set_task_from_source (.refl _) task
        simp [taskSignalView,Task.exitWork,phase]
    have selected : SetterFrame s.external {k with current := some tid} := saved.trans (.of_tables rfl rfl)
    rcases stage with ⟨_,_,_,rfl⟩ | ⟨_,parked,rfl⟩
    · exact ⟨selected,rfl⟩
    · have loaded := set_task_from_source selected (next := {target with phase := .user}) found
          (by simp [taskSignalView,Task.exitWork,parked])
      exact ⟨loaded,rfl⟩

namespace SetterFrame.Seek
open LinuxUser.Syscalls.Files

private theorem seekOffset {origin k : KernelData} {table : FileTable} (desc : DescriptorContext k table)
    (n : Nat) (saved : SetterFrame origin k) : From origin (applyEffect
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekResult) k desc n)) :=
  From.effect _ (saved.trans (offset ..))

private theorem basic {origin k : KernelData} {table : FileTable} (desc : DescriptorContext k table)
    (bounds base displacement) (saved : SetterFrame origin k) : From origin
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekBasic) k desc bounds base displacement) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic))))
  repeat' first | exact seekOffset desc _ saved | exact From.effect _ saved | setter_from_step

private theorem route {k : KernelData} {table : FileTable} (desc : DescriptorContext k table) {op}
    (method : FileOperations.llseekRoute desc = .method op) : Action op := by
  unfold FileOperations.llseekRoute at method
  split at method <;> try contradiction
  · cases method
    unfold DriverFile.llseek
    repeat' signal_setter_step
  · split at method <;> contradiction

private theorem desc (k : KernelData) (table : FileTable) (n : Nat) : Action (descriptorContext? k table n) := by
  unfold descriptorContext?
  repeat' signal_setter_step

private theorem table : Action getFileTable := by unfold getFileTable; repeat' signal_setter_step

private theorem metadata (file : FileMetadata) : Action (gapOnDeviceNodeOrDevtmpfsFile "lseek" file) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' signal_setter_step

private theorem choice {table} (k : KernelData) (ctx : Lseek.SearchContext k table) (w) :
    Action (Lseek.Choice.read k ctx w) := by
  cases w <;> unfold Lseek.Choice.read
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readData))))
    repeat' signal_setter_step
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readHole))))
    repeat' signal_setter_step

private theorem searchEffect {origin k : KernelData} {table} (ctx : Lseek.SearchContext k table) {w}
    (c : Lseek.Choice k ctx w) (saved : SetterFrame origin k) : From origin (applyEffect (Lseek.effect k ctx c)) := by
  cases c <;> first | exact From.effect _ saved | exact seekOffset ctx.toFileContext.toDescriptorContext _ saved

private theorem search {origin k : KernelData} {table} (file : FileContext k table) (args w)
    (saved : SetterFrame origin k) : From origin
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.executeSearch) k file args w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.executeSearch))))
  unfold deviceNodeGap
  repeat' first
    | with_reducible apply From.of_action (choice _ _ _)
    | exact searchEffect _ _ saved
    | setter_from_step

set_option maxHeartbeats 2000000 in
private theorem body (args : Lseek.Arguments) : Action (Lseek.execute args) := by
  intro ctx last v done_
  suffices go : From ctx.kernel (Lseek.execute args) from go (.refl _) done_
  unfold Lseek.execute deviceNodeGap
  repeat' first
    | (rename_i method; exact From.of_action (route _ method))
    | with_reducible exact From.of_action table
    | with_reducible apply From.of_action (desc _ _ _)
    | with_reducible apply From.of_action (metadata _)
    | with_reducible apply search _ _ _ (by assumption)
    | with_reducible apply basic _ _ _ _ (by assumption)
    | with_reducible apply seekOffset _ _ (by assumption)
    | exact From.effect _ (by assumption)
    | setter_from_step

theorem dispatch_all {k raw answers cpu r} (ran : Syscalls.execute k 8 raw answers cpu = .ok r) :
    SetterFrame k r.kernel ∧ ∃ v, r.outcome = .returns v :=
  returning (body := fun raw => Lseek.execute (Lseek.Arguments.decode raw)) rfl (body _) ran

end SetterFrame.Seek
namespace SetterFrame.PipeCreate

private theorem body (addr flags) : Action (LinuxUser.Syscalls.Pipe.create addr flags) := by
  have install (table fd file clo) : Action (modifyKernel (·.installOpenFile table fd file clo)) :=
    update (fun k => k.installOpenFile table fd file clo) (fun _ => of_tables rfl rfl)
  have record (id : PipeId) : Action (modifyKernel fun k => {k with pipes := k.pipes.insert id {}}) :=
    update (fun k => {k with pipes := k.pipes.insert id {}}) (fun _ => of_tables rfl rfl)
  have allocation : Action LinuxUser.Syscalls.Pipe.Allocation.read := by
    unfold LinuxUser.Syscalls.Pipe.Allocation.read
    repeat' first | with_reducible apply leading | signal_setter_step
  unfold LinuxUser.Syscalls.Pipe.create
  simp only [List.forIn_cons,List.forIn_nil,pure_bind,bind_assoc]
  repeat' first
    | with_reducible apply install
    | with_reducible apply record
    | with_reducible exact SocketCreate.table
    | with_reducible apply SocketCreate.limit
    | with_reducible apply SocketCreate.reserve
    | with_reducible apply ClockRead.write
    | with_reducible exact task
    | with_reducible exact allocation
    | signal_setter_step

theorem dispatch {k raw answers cpu r} (ran : Syscalls.execute k 293 raw answers cpu = .ok r) :
    SetterFrame k r.kernel ∧ ∃ v, r.outcome = .returns v :=
  returning (body := fun raw => growingStacks (LinuxUser.Syscalls.Pipe.create raw.arg1 (raw.arg2.setWidth 32)))
    rfl (growing (body raw.arg1 (raw.arg2.setWidth 32))) ran

end SetterFrame.PipeCreate

/-- Staging a non-SIGKILL exit preserves a prior group commitment and
cannot publish a new status while the leader has no reported exit. -/
theorem staged_provenance {h : List Edge} {e : Edge} {tid : Tid} {proc : Process} {status : ExitStatus}
    (found : e.before.external.process? tid.toProcessId = some proc) (leader : proc.leaderExitStatus = none)
    (staged : e.after.external = startGroupExitMembers e.before.external tid.toProcessId proc status
        (e.before.external.threadsInOrder tid.toProcessId))
    (nonkill : isFatalKill status = false)
    (onlyChild : ∀ q, ContinuousFork h q → (e.after.external.process? q.toProcessId).isSome = true → q = tid)
    (clean : ∀ q st, Event.exit q st ∉ e.events) : HandlerProvenance h e := by
  constructor
  · intro q p st present reported changed
    apply False.elim ∘ changed
    apply staged_keeps_published _ _ _ _ found leader
    rw [← staged,present]; exact reported
  · intro q p fork present
    have eq := onlyChild q fork (by simp [present])
    subst q
    have committed := startGroupExit_commits _ found status (e.before.external.threadsInOrder tid.toProcessId)
    rw [← staged] at committed
    have group : p.groupExit = some (proc.groupExit.getD status) := by simpa [present] using committed
    have inherit := staged_no_first_sigkill tid found status _ staged
    constructor
    · intro alive
      change ((e.after.external.task? tid).any _ && (e.after.external.process? tid.toProcessId).any _) = true at alive
      simp [present,group] at alive
    · intro marked fresh
      rw [inherit fresh nonkill] at marked
      contradiction
    · intro delivered
      change (Alive tid e.before && (Dying tid e.after || _)) = true at delivered
      rw [exits_empty_without_exit tid e clean] at delivered
      simp only [List.any_nil,Bool.or_false,Bool.and_eq_true] at delivered
      have cleared := inherit (live_not_dying delivered.1) nonkill
      rw [cleared] at delivered
      simp at delivered
    · intro core old
      have prev : proc.groupExit = some (.killed Signal.SIGKILL core) := by simpa [found] using old
      simpa [prev] using committed

/-- The single raw premise is `Files.Dup.body`.
An overwritten VSOCK description may be released, including its driver
resources, before the common return-time sweep. -/
theorem dup2_dispatch_from_placement {k raw answers cpu r}
    (placement : ∀ {ctx next : Context} {v}, (LinuxUser.Syscalls.Files.Dup2.execute
      (LinuxUser.Syscalls.Files.Dup2.Arguments.decode raw)).run ctx = .ok (v,next) →
      next.kernel = ctx.kernel ∨ ∃ table fd entry,
        let installed := ctx.kernel.modifyFileTable table (·.insert fd entry)
        next.kernel = installed ∨ ∃ old es, installed.releaseOpenFileCheckedE old = .ok (next.kernel,es))
    (sockets : OnlyVsockSockets k) (ran : Syscalls.execute k 33 raw answers cpu = .ok r) :
    SetterFrame k r.kernel ∧ ∃ v, r.outcome = .returns v := by
  have catalogued : catalog.lookup 33 = some (Handler.returning (fun raw =>
      LinuxUser.Syscalls.Files.Dup2.execute (LinuxUser.Syscalls.Files.Dup2.Arguments.decode raw))) := rfl
  obtain ⟨v,last,_,_,handler,out,sweep,eq⟩ := Files.dispatch_return catalogued ran
  have kept : SetterFrame k last.kernel := by
    rcases placement handler with same | ⟨table,fd,entry,place⟩
    · rw [same]; exact .refl _
    let installed := k.modifyFileTable table (·.insert fd entry)
    have update : SetterFrame k installed := .of_tables rfl rfl
    rcases place with same | ⟨old,events,release⟩
    · rw [same]; exact update
    · have tables := ProcOpen.release_checked_tables (k := installed) sockets release
      exact update.trans (.of_tables (congrArg Prod.snd tables) (congrArg (fun t => t.1.1) tables))
  rw [eq]
  have released := ProcOpen.driver_process_tables sweep
  exact ⟨kept.trans (.of_tables (congrArg Prod.snd released) (congrArg (fun t => t.1.1) released)),v,out⟩

namespace SetterFrame
theorem modify_current (f : Task → Task) (same : ∀ t, taskSignalView (f t) = taskSignalView t) :
    Action (modifyCurrentTask f) := by
  intro ctx after value ran
  unfold modifyCurrentTask at ran
  obtain ⟨tid,m1,first,rest⟩ := run_bind_ok ran
  obtain ⟨t,m2,second,last⟩ := run_bind_ok rest
  cases selected : ctx.kernel.current with
  | none => simp [getCurrent,selected,get,getThe,MonadStateOf.get,StateT.get,Bind.bind,StateT.bind,
      throw,throwThe,MonadExceptOf.throw,StateT.lift,StateT.run,Except.bind,Except.pure,pure] at first
  | some owner =>
    have h : owner = tid ∧ ctx = m1 := by
      simpa [getCurrent,selected,get,getThe,MonadStateOf.get,StateT.get,Bind.bind,StateT.bind,pure,
        StateT.pure,StateT.run,Except.bind,Except.pure] using first
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨rfl,found⟩ := getCurrentTask_run second
    cases last
    exact set_task_from_source (.refl _) (by simpa [KernelData.currentTask?,selected] using found) (same t)

theorem blocking (w : Wait) : Action (block w) := by
  intro ctx last v ran
  obtain ⟨_,tid,t,entry,_,found,phase,kernel⟩ := block_run_frame ran
  rw [kernel]
  exact set_task_from_source (.refl _) found (by simp [taskSignalView,Task.exitWork,phase])

private theorem driver (space : AddressSpaceId) : Action (Driver.releaseUnheld space) := by
  intro ctx last val ran
  cases val
  have view := ProcOpen.driver_process_tables ran
  exact of_tables (congrArg Prod.snd view) (congrArg (fun x => x.1.1) view)

theorem outcome_dispatch {k nr raw answers cpu r handler} (which : catalog.lookup nr = some handler)
    (keep : Action (handler raw)) (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SetterFrame k r.kernel := by
  have wrapped : Action (withDriverReleaseOnReturn (handler raw)) := by
    unfold withDriverReleaseOnReturn
    apply SetterFrame.bind keep
    intro outcome
    cases outcome <;> dsimp only <;> repeat' first
      | with_reducible apply driver
      | with_reducible exact task
      | signal_setter_step
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [Bind.bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair tested
  obtain ⟨out,ctx⟩ := pair
  split at ran <;> try contradiction
  cases ran
  exact wrapped tested

namespace SleepCall
open LinuxUser.Syscalls.Time
private theorem timer (id : Int) (abs : Bool) : Action
    ((privconst% LinuxUser.Syscalls.Time.Nanosleep LinuxUser.Syscalls.Time.Nanosleep.timerClock) id abs) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
  repeat' signal_setter_step
private theorem read (addr) : Action (readUserTimeSpec addr) := by
  unfold readUserTimeSpec readUserBytes
  repeat' first
    | with_reducible apply LimitPacket.access
    | with_reducible apply LimitPacket.succeeds
    | with_reducible exact LimitPacket.space
    | signal_setter_step
private theorem deadline (clock n) : Action (deadlineIn clock n) := by
  unfold deadlineIn
  repeat' first | with_reducible apply ClockRead.time | signal_setter_step

theorem body (a) : Action (Nanosleep.execute a) := by
  unfold Nanosleep.execute
  repeat' first
    | with_reducible apply timer
    | with_reducible apply read
    | with_reducible apply deadline
    | with_reducible apply blocking
    | with_reducible exact task
    | (apply modify_current; intro t; rfl)
    | signal_setter_step
theorem dispatch {k raw answers cpu r} (ran : Syscalls.execute k 230 raw answers cpu = .ok r) : SetterFrame k r.kernel :=
  outcome_dispatch (handler := fun raw => growingStacks (Nanosleep.execute (Nanosleep.Arguments.decode raw)))
    rfl (growing (body _)) ran
end SleepCall
end SetterFrame
namespace SetterFrame.VsockCall
open LinuxUser.Syscalls.Socket
private theorem setState (id st) : Action ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.setState) id st) :=
  update (fun k => k.modifySocket id ({· with protocolState := .vsock st})) (fun _ => of_tables rfl rfl)
private theorem emit (id out) : Action (Socket.Network.emit id out) := by rintro _ _ _ ⟨⟩; exact .refl _
theorem held (fd) : Action ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.held) fd) := by
  change Action (do
    let (id,sock) ← heldSocket fd
    let .vsock state := sock.protocolState
    return (id,sock,state))
  unfold heldSocket
  repeat' signal_setter_step
  all_goals rintro _ _ _ ⟨⟩

private theorem awaiting (fd) : Action ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.awaitConnection) fd) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' first | with_reducible exact task | with_reducible apply blocking | signal_setter_step

local macro "vsock_frame_step" : tactic => `(tactic|
  (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;> first
  | with_reducible apply setState | with_reducible apply emit
  | with_reducible apply awaiting | with_reducible apply SocketCreate.allocation
  | with_reducible apply held | with_reducible apply errors | with_reducible exact task
  | with_reducible apply blocking | signal_setter_step)

set_option maxHeartbeats 1800000 in
theorem connect (fd id sock st bytes nonblocking) : Action (Vsock.connect fd id sock st bytes nonblocking) := by
  unfold Vsock.connect
  repeat' vsock_frame_step

theorem resume (fd interrupt) : Action (Vsock.resumeConnect fd interrupt) := by
  unfold Vsock.resumeConnect
  repeat' vsock_frame_step

end SetterFrame.VsockCall
namespace SetterFrame.VsockCall
open LinuxUser.Syscalls.Socket

private def OnVsock {α : Type} (body : SysM α) : Prop := ∀ {ctx last v}, OnlyVsockSockets ctx.kernel →
  body.run ctx = .ok (v,last) → SetterFrame ctx.kernel last.kernel
private theorem always {α} {op : SysM α} (frame : Action op) : OnVsock op := fun _ ran => frame ran
private theorem before {α β} {op : SysM α} {f : α → SysM β} (frame : Action op)
    (protocol : Files.PreservesProtocols op) (rest : ∀ x, OnVsock (f x)) : OnVsock (op >>= f) := by
  intro ctx last v old ran
  obtain ⟨x,mid,read,ending⟩ := run_bind_ok ran
  exact (frame read).trans (rest x (protocol old read) ending)
private theorem from_file (file : OpenFile) : Action (socketFromFile file) := by
  unfold socketFromFile
  repeat' signal_setter_step

/-- Every socket in the model is AF_VSOCK, so the socket a description names has a vsock state. -/
private theorem socket_case {α} (file : OpenFile) {f : Except Errno (SocketId × LinuxUser.Socket) → SysM α}
    (bad : ∀ err, OnVsock (f (.error err)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → OnVsock (f (.ok (id,sock)))) :
    OnVsock (socketFromFile file >>= f) := by
  intro ctx last value _ ran
  obtain ⟨r,mid,read,rest⟩ := run_bind_ok ran
  have keep := from_file file read
  rcases r with err | ⟨id,sock⟩
  · exact keep.trans (bad err (Files.only_vsock_sockets _) rest)
  · cases kind : sock.protocolState with
    | vsock st => exact keep.trans (good id sock st kind (Files.only_vsock_sockets _) rest)

private theorem description (fd) : Action (LinuxUser.Syscalls.Files.openDescription? fd) := by
  unfold LinuxUser.Syscalls.Files.openDescription?
  repeat' first | with_reducible exact Seek.table | with_reducible apply Seek.desc | signal_setter_step

private theorem description_protocol (fd) : Files.PreservesProtocols (LinuxUser.Syscalls.Files.openDescription? fd) :=
  (privconst% ProvableZdr.Gate.Proof.Files.Connect ProvableZdr.Gate.Proof.Files.open_description) fd

private theorem bytes (addr n) : Action (readUserBytes addr n) := by
  unfold readUserBytes
  repeat' first | with_reducible apply LimitPacket.access | with_reducible exact LimitPacket.space
                | with_reducible apply LimitPacket.succeeds | signal_setter_step
private theorem optional_bytes (c : Prop) [Decidable c] (addr n) :
    Action (if c then pure (some []) else readUserBytes addr n) ∧
    Files.PreservesProtocols (if c then pure (some []) else readUserBytes addr n) := by
  split <;> first | exact ⟨ret _,Files.PreservesProtocols.pure _⟩ | exact ⟨bytes _ _,Files.read_bytes _ _⟩

set_option maxHeartbeats 1900000 in
private theorem body (args : Connect.Arguments) : OnVsock (Connect.execute args) := by
  unfold Connect.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind,Bool.false_eq_true,ite_false,ite_true]) <;> first
    | with_reducible exact always (connect ..)
    | with_reducible apply always (ret _)
    | with_reducible apply always (stop _)
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | with_reducible refine socket_case _ (fun _ => ?_) (fun _ _ _ kind => ?_)
    | with_reducible refine before (description _) (description_protocol _) (fun _ => ?_)
    | with_reducible refine before (bytes _ _) (Files.read_bytes _ _) (fun _ => ?_)
    | with_reducible refine before (optional_bytes _ _ _).1 (optional_bytes _ _ _).2 (fun _ => ?_)
    | with_reducible refine before (errors _) (Files.PreservesProtocols.readError _) (fun _ => ?_)
    | split

private theorem retry {α} {act : SysM α} (keep : OnVsock act) : OnVsock (growingStacks act) := by
  intro ctx next v old ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran old ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · apply SetterFrame.trans _ (ih _ _ _ ran)
        · unfold StackGrowth.grow
          split <;> exact SetterFrame.of_tables rfl rfl
        · unfold StackGrowth.grow
          split <;> exact old
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keep old accepted
    · contradiction

theorem dispatch {k raw answers cpu r} (prior : OnlyVsockSockets k)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) : SetterFrame k r.kernel := by
  have which : catalog.lookup 42 = some (fun raw => growingStacks (Connect.execute (Connect.Arguments.decode raw))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [Bind.bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair tested
  obtain ⟨out,ctx⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at tested
  obtain ⟨outcome,mid,rawRan,rest⟩ := run_bind_ok tested
  have framed := retry (body _) prior rawRan
  apply framed.trans
  have finish (o : Outcome) : Action (do
      if o matches .returns _ then Driver.releaseUnheld (← getCurrentTask).space
      return o) := by
    cases o <;> dsimp only <;> repeat' first | with_reducible apply driver | with_reducible exact task | signal_setter_step
  exact finish outcome rest

end SetterFrame.VsockCall
theorem fatal_run_with_peer {ctx : Context} {pid : ProcessId} {proc : Process} (st : ExitStatus)
    (found : ctx.kernel.process? pid = some proc)
    (peer : (ctx.kernel.threadsInOrder pid).length ≠ ctx.kernel.tasks.size)
    (init : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace = .ok ()) :
    (Exit.fatal pid st).run ctx = .ok (.exits,
      {ctx with kernel := startGroupExitMembers ctx.kernel pid proc st (ctx.kernel.threadsInOrder pid)}) := by
  obtain ⟨k,answers,events,growths,cpu⟩ := ctx
  dsimp only at found peer init ⊢
  simp only [Syscalls.Exit.fatal, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.run, Except.bind, Except.pure]
  conv => lhs; arg 2; whnf
  generalize hb : ProcessId.requireNotGlobalInit _ _ = checked
  rw [init] at hb
  subst checked
  conv => lhs; arg 2; whnf
  dsimp only
  conv => lhs; arg 2; whnf
  simp only [found]
  simp only [modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  split
  · rename_i immediate
    have count := beq_iff_eq.mp (Bool.and_eq_true_iff.mp immediate).1
    exact False.elim (peer (count.trans (group_taskCount k pid proc st _)))
  · rfl

namespace SetterFrame
/-- The NSM ioctl can record a request and copy a response back twice,
including overlapping destinations; all successful and short copies
preserve the signal and exit fields. -/
theorem nsm_ioctl (command address) : Action (LinuxUser.Nsm.ioctl command address) := by
  have observe (request : List UInt8) : Action (modifyKernel fun k => {k with drivers.nsmRequests := k.drivers.nsmRequests.push request}) :=
    update (fun k => {k with drivers.nsmRequests := k.drivers.nsmRequests.push request}) (fun _ => of_tables rfl rfl)
  have choice (capacity) : Action (LinuxUser.Nsm.Choice.read capacity) := by
    unfold LinuxUser.Nsm.Choice.read
    repeat' signal_setter_step
  unfold LinuxUser.Nsm.ioctl
  repeat' first
    | with_reducible apply choice
    | with_reducible apply VsockCall.bytes
    | with_reducible apply ClockRead.write
    | with_reducible apply observe
    | signal_setter_step

end SetterFrame
private def ReturnsOrBlocks (o : Outcome) : Prop := (∃ v, o = .returns v) ∨ o = .blocked
private def Outcomes {α : Type} (act : SysM α) (ok : α → Prop) : Prop :=
  ∀ {ctx last v}, act.run ctx = .ok (v,last) → ok v
private theorem outcomes_tail {α β} {act : SysM α} {f : α → SysM β} {ok : β → Prop}
    (tail : ∀ x, Outcomes (f x) ok) : Outcomes (act >>= f) ok := by
  intro ctx last v ran
  obtain ⟨x,mid,_,rest⟩ := run_bind_ok ran
  exact tail x rest
private theorem outcomes_pure {α} {ok : α → Prop} (v) (good : ok v) : Outcomes (pure v) ok := by
  rintro _ _ _ ⟨⟩; exact good
private theorem outcomes_block (w : Wait) : Outcomes (block w) ReturnsOrBlocks :=
  fun ran => .inr (block_run_frame ran).1

private theorem outcomes_growing {α} {op : SysM α} {ok : α → Prop} (body : Outcomes op ok) :
    Outcomes (growingStacks op) ok := by
  intro ctx last v ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact body accepted
    · contradiction

private theorem outcome_catalog {k nr raw answers cpu r body} {ok : Outcome → Prop}
    (which : catalog.lookup nr = some body) (typed : Outcomes (body raw) ok)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ok r.outcome := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [Bind.bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair tested
  obtain ⟨out,ctx⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at tested
  obtain ⟨o,mid,bodyRan,finish⟩ := run_bind_ok tested
  have good := typed bodyRan
  cases o <;> dsimp only at finish <;> first
    | (cases finish; exact good)
    | (obtain ⟨_,_,_,rest⟩ := run_bind_ok finish
       obtain ⟨_,_,_,last⟩ := run_bind_ok rest
       cases last; exact good)

private theorem sleep_outcomes (args) : Outcomes (Time.Nanosleep.execute args) ReturnsOrBlocks := by
  unfold Time.Nanosleep.execute
  repeat' first
    | with_reducible apply outcomes_block
    | apply outcomes_pure; exact Or.inl ⟨_,rfl⟩
    | with_reducible refine outcomes_tail (fun _ => ?_)
    | (try dsimp only) <;> split

/-- A parent-notification reply can emit an existing status or reap the
child. Every surviving published status was already present on entry. -/
theorem notify_reply_publication {s u : KernelState} {answers es} {pid : ProcessId}
    (idle : s.external.current = none) (pending : s.external.notifyingChild = some pid)
    (step : Engine.step P s (.reply answers) = .next u es) :
    NewExitPublication ⟨s,.reply answers,u,es⟩ := by
  simp only [Engine.step, idle, pending, Option.isNone_none, Option.isSome_some, Bool.and_self, ↓reduceIte] at step
  split at step <;> try contradiction
  rename_i next events got
  cases step
  unfold KernelData.notifyParent at got
  simp only [pending, Option.bind_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at got
  obtain ⟨status, statusAt, got⟩ := got
  cases answers <;> try contradiction
  rename_i answer tail
  change ((answer.succeedsOr? Errno.EAGAIN).bind _) = _ at got
  obtain ⟨allocation, _, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨pair, queued, done⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨next, rest⟩ := pair
  cases rest <;> try contradiction
  cases done
  intro tid p st found pub fresh
  exact False.elim (fresh (keeps_queueNotification queued _ _
    (Option.bind_eq_some_iff.mpr ⟨p,found,pub⟩)))

private theorem live_has_no_group_exit {s : KernelState} {tid : Tid} (live : Alive tid s = true) :
    (s.external.process? tid.toProcessId).bind Process.groupExit = none := by
  change ((s.external.task? tid).any (fun t => t.exitWork.isNone) &&
    (s.external.process? tid.toProcessId).any (fun p =>
      p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone)) = true at live
  cases hp : s.external.process? tid.toProcessId with
  | none => rfl
  | some p =>
    simp [hp,Bool.and_eq_true] at live
    exact live.2.1.1

/-- An observed successful SIGKILL of a live child discharges every field
of the child transition, including persistence for the current incarnation. -/
theorem child_transition_of_live_kill {e : Edge} {tid : Tid} {core}
    (live : Alive tid e.before = true) (sent : KillCall tid e = true) (delivered : Delivered tid e = true)
    (commit : (e.after.external.process? tid.toProcessId).bind Process.groupExit = some (.killed Signal.SIGKILL core)) :
    ChildKillTransition tid e := by
  constructor
  · intro after
    rw [live_has_no_group_exit after] at commit
    contradiction
  · exact fun _ _ => ⟨live,sent,delivered⟩
  · exact fun _ => ⟨core,commit⟩
  · intro c old
    rw [live_has_no_group_exit live] at old
    contradiction

namespace SetterFrame.PipeIO
private theorem listLoop {α β} (items : List α) (initial : β) (f : α → β → SysM (ForInStep β))
    (body : ∀ a b, Action (f a b)) : Action (forIn items initial f) := by
  induction items generalizing initial with
  | nil => simp only [List.forIn_nil]; apply ret
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply SetterFrame.bind (body a initial)
    rintro (b | b)
    · apply ret
    · apply ih

theorem scatter (buffers bytes count) :
    Action (LinuxUser.Syscalls.Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first
    | with_reducible apply LimitPacket.copy_end
    | with_reducible refine listLoop _ _ _ (fun _ _ => ?_)
    | signal_setter_step

private theorem lookup (id) : Action ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' signal_setter_step

theorem read_pass (file opened id buffers count first) :
    Action ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers count first) := by
  have scattered (b y c) : Action (discard (LinuxUser.Syscalls.Files.scatterWithCount b y c)) :=
    mapped _ (scatter b y c)
  have counted : Action readCount := by unfold readCount; repeat' signal_setter_step
  have chosen (available n) : Action (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available n) := by
    unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount; repeat' signal_setter_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' first
    | with_reducible apply lookup
    | with_reducible apply scattered
    | with_reducible exact counted
    | with_reducible apply chosen
    | with_reducible apply scatter
    | with_reducible apply blocking
    | (apply update; exact fun _ => of_tables rfl rfl)
    | signal_setter_step

theorem read_iter (file opened id buffers count) :
    Action ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) file opened id buffers count) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first
    | with_reducible apply read_pass
    | with_reducible apply lookup
    | signal_setter_step

theorem read (file opened id addr count) : Action (LinuxUser.Syscalls.Pipe.read file opened id addr count) :=
  fun ran => read_iter _ _ _ _ _ ran

open LinuxUser.Syscalls.Files in
theorem import_vectors (addr count) : Action (importUserIovecs addr count) := by
  have allocation : Action (IovecAllocationChoice.read count) := by
    unfold IovecAllocationChoice.read peekError? peekAnswer?
    repeat' signal_setter_step
  have loop (n : Nat) (xs : List Iovec) : Action (copyIovecs.loop addr.toNat n xs) := by
    induction n generalizing xs with
    | zero => apply ret
    | succ n ih =>
      simp only [copyIovecs.loop]
      repeat' first
        | with_reducible apply LimitPacket.access
        | with_reducible exact LimitPacket.space
        | with_reducible apply VsockCall.bytes
        | with_reducible apply ih
        | signal_setter_step
  have copied : Action (copyIovecs addr.toNat count) := by
    unfold copyIovecs
    repeat' first | with_reducible apply loop | signal_setter_step
  unfold importUserIovecs
  repeat' first | with_reducible exact allocation | with_reducible exact copied | signal_setter_step

theorem read_vector (file opened id addr count) : Action (LinuxUser.Syscalls.Pipe.vector file opened id addr count false) := by
  unfold LinuxUser.Syscalls.Pipe.vector
  repeat' first | with_reducible apply import_vectors | with_reducible apply read_iter | contradiction | signal_setter_step

private theorem held (fd) : Action ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) fd) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' signal_setter_step

theorem resume_read (fd buffers count) : Action (LinuxUser.Syscalls.Pipe.resumeRead fd buffers count) := by
  unfold LinuxUser.Syscalls.Pipe.resumeRead
  repeat' first | with_reducible apply held | with_reducible apply read_pass | signal_setter_step

theorem interrupt_read (fd) : Action (LinuxUser.Syscalls.Pipe.interruptRead fd) := by
  unfold LinuxUser.Syscalls.Pipe.interruptRead
  repeat' first | with_reducible apply held | with_reducible apply lookup | signal_setter_step

private theorem notify_after_write (id first) :
    Action ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | (apply update; exact fun _ => of_tables rfl rfl) | signal_setter_step

theorem interrupt_write (fd n) : Action (LinuxUser.Syscalls.Pipe.interruptWrite fd n) := by
  unfold LinuxUser.Syscalls.Pipe.interruptWrite
  repeat' first | with_reducible apply held | with_reducible apply lookup
                | with_reducible apply notify_after_write | signal_setter_step

theorem gather (buffers count fault) : Action (LinuxUser.Syscalls.Files.readBuffers buffers count fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first
    | with_reducible apply LimitPacket.access
    | with_reducible exact LimitPacket.space
    | with_reducible refine listLoop _ _ _ (fun _ _ => ?_)
    | signal_setter_step

private theorem discard_answer : Action (discard readAnswer) := by
  rintro ⟨k,answers,es,growth,cpu⟩ last v ran
  cases answers <;> cases ran; exact .refl _

private theorem branch_action {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (a : Action yes) (b : Action no) : Action (if c then yes else no) := by
  split <;> assumption

set_option maxHeartbeats 3000000 in
/-- The shared pipe write loop for scalar writes, vector writes, and resumes.
The reader witness is consumed precisely at the SIGPIPE branch. -/
theorem write_pass {ctx last : Context} {out : Outcome} (file opened id buffers count written first)
    (reader : ctx.kernel.pipeHasReader id = true)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first).run ctx = .ok (out,last)) : SetterFrame ctx.kernel last.kernel := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  intro ran
  obtain ⟨pipe,mid,hp,tail⟩ := run_bind_ok ran
  have before := lookup id hp
  have openEnd := pipe_write_pass_reader reader hp
  obtain ⟨k,next,got,rest⟩ := run_bind_ok tail
  cases got
  simp only [openEnd,Bool.false_eq_true,ite_false] at rest
  apply before.trans
  let finish {α} {op : SysM α} {v} (ran : op.run mid = .ok (v,last)) (body : Action op) :=
    body ran
  apply finish rest
  clear ran tail rest
  have choice (n) : Action (LinuxUser.Syscalls.Pipe.WriteChoice.read n) := by
    unfold LinuxUser.Syscalls.Pipe.WriteChoice.read peekAnswers
    repeat' first | with_reducible exact discard_answer | signal_setter_step
  try simp only [pure_bind,bind_assoc]
  repeat' first
    | with_reducible exact discard_answer
    | with_reducible apply choice
    | with_reducible apply branch_action
    | with_reducible apply gather
    | with_reducible exact task
    | with_reducible apply notify_after_write
    | with_reducible apply blocking
    | (apply update; exact fun _ => of_tables rfl rfl)
    | with_reducible refine listLoop _ _ _ (fun _ _ => ?_)
    | signal_setter_step

theorem write {ctx last : Context} {out : Outcome} (file opened id addr count)
    (reader : ctx.kernel.pipeHasReader id = true)
    (ran : (LinuxUser.Syscalls.Pipe.write file opened id addr count).run ctx = .ok (out,last)) :
    SetterFrame ctx.kernel last.kernel := by
  unfold LinuxUser.Syscalls.Pipe.write at ran
  dsimp only at ran
  split at ran
  · cases ran; exact .refl _
  · exact write_pass _ _ _ _ _ _ _ reader ran

theorem write_vector {ctx last : Context} {out : Outcome} (file opened id addr) (count : BitVec 32)
    (reader : ∀ {iter mid}, (LinuxUser.Syscalls.Files.importUserIovecs addr count.toNat).run ctx =
      .ok (.imported iter,mid) → mid.kernel.pipeHasReader id = true)
    (ran : (LinuxUser.Syscalls.Pipe.vector file opened id addr count true).run ctx = .ok (out,last)) :
    SetterFrame ctx.kernel last.kernel := by
  unfold LinuxUser.Syscalls.Pipe.vector at ran
  obtain ⟨result,mid,imported,pass⟩ := run_bind_ok ran
  have before := import_vectors addr count.toNat imported
  cases result with
  | failed err => cases pass; exact before
  | empty => cases pass; exact before
  | imported iter => exact before.trans (write_pass _ _ _ _ _ _ _ (reader imported) pass)

private def KeepsKernel {α : Type} (op : SysM α) := ∀ {ctx last : Context} {v : α},
  op.run ctx = .ok (v,last) → last.kernel = ctx.kernel
private theorem kernel_bind {α β} {op : SysM α} {tail : α → SysM β}
    (one : KeepsKernel op) (two : ∀ x, KeepsKernel (tail x)) : KeepsKernel (op >>= tail) := by
  intro ctx last v ran
  obtain ⟨x,mid,left,right⟩ := run_bind_ok ran
  exact (two x right).trans (one left)
private theorem kernel_answer : KeepsKernel readAnswer := by
  rintro ⟨k,answers,es,growth,cpu⟩ last v ran
  cases answers <;> cases ran; rfl

local macro "reader_kernel_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact kernel_answer
  | (rintro _ _ _ ⟨⟩ <;> rfl)
  | with_reducible refine kernel_bind ?_ (fun _ => ?_)
  | split)

private theorem space_kernel : KeepsKernel getAddressSpace := by
  unfold getAddressSpace; repeat' reader_kernel_step

private theorem access_kernel (access addr n) : KeepsKernel (checkUserAccess access addr n) := by
  have answerOK (err) : KeepsKernel (readSucceedsOr err) := by
    unfold readSucceedsOr; repeat' reader_kernel_step
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first | with_reducible apply answerOK | reader_kernel_step

private theorem bytes_kernel (addr n) : KeepsKernel (readUserBytes addr n) := by
  have answerOK (err) : KeepsKernel (readSucceedsOr err) := by
    unfold readSucceedsOr; repeat' reader_kernel_step
  unfold readUserBytes checkUserAccess checkUserAccessFor getAddressSpace
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first | with_reducible apply answerOK | reader_kernel_step

open LinuxUser.Syscalls.Files in
private theorem iovec_kernel (addr : BitVec 64) (count : Nat) : KeepsKernel (importUserIovecs addr count) := by
  have alloc : KeepsKernel (IovecAllocationChoice.read count) := by
    unfold IovecAllocationChoice.read peekError? peekAnswer?; repeat' reader_kernel_step
  have loop (n : Nat) (xs : List Iovec) : KeepsKernel (copyIovecs.loop addr.toNat n xs) := by
    induction n generalizing xs with
    | zero => rintro _ _ _ ⟨⟩; rfl
    | succ n ih =>
      simp only [copyIovecs.loop]
      repeat' first
        | with_reducible apply bytes_kernel
        | with_reducible apply access_kernel
        | with_reducible exact space_kernel
        | with_reducible apply ih
        | reader_kernel_step
  have copied : KeepsKernel (copyIovecs addr.toNat count) := by
    unfold copyIovecs; repeat' first | with_reducible apply loop | reader_kernel_step
  unfold importUserIovecs
  repeat' first | with_reducible exact alloc | with_reducible exact copied | reader_kernel_step

theorem write_vector_of_reader {ctx last : Context} {out : Outcome} (file opened id addr count)
    (reader : ctx.kernel.pipeHasReader id = true)
    (ran : (LinuxUser.Syscalls.Pipe.vector file opened id addr count true).run ctx = .ok (out,last)) :
    SetterFrame ctx.kernel last.kernel := by
  apply write_vector file opened id addr count _ ran
  intro iter mid imported
  rw [iovec_kernel addr count.toNat imported]
  exact reader

end SetterFrame.PipeIO
namespace SetterFrame.MmapCall
open LinuxUser.Syscalls.Memory.Mmap
theorem anonymous_effect (k sid space args) (ch : Choice space k.placementFloor args (Form.ofAnonymous args)) :
    SetterFrame k (effect k sid space args ch).kernel := by
  unfold effect
  split
  · exact .refl _
  · cases ch <;> simp only [Choice.resolve,install,Effect.returning] <;>
      repeat' first | exact of_tables rfl rfl | split

theorem file_install (k sid args file addr writable populated) :
    SetterFrame k (installFile k sid args file addr writable populated).kernel := by
  have finish (mid : KernelData) (a n : Nat) (prior : SetterFrame k mid) :
      SetterFrame k ((mid.syncFile file).copyFilePages sid a n) := by
    have synced := ProcOpen.sync mid file
    have copied := filePages_tables (mid.syncFile file) sid a n
    exact (prior.trans (of_tables (congrArg Prod.snd synced) (congrArg (fun t => t.1.1) synced))).trans
      (of_tables (congrArg Prod.snd copied) (congrArg (fun t => t.1.1) copied))
  apply finish
  exact of_tables rfl rfl

private theorem choice (sp minAddr args form) : Action (Choice.read sp minAddr args form) := by
  unfold Choice.read
  repeat' signal_setter_step

private theorem failed_selection (k : KernelData) (sid : AddressSpaceId) (sp : AddressSpace)
    (args : Arguments) (src : Source) :
    ∀ (ch : Choice sp k.placementFloor args
        (Form.ofFile args src.waits (src.preUnmapRefused sp k.capMmapFloor args))) {failure},
      selectFile k sid sp args src ch = .error failure → SetterFrame k failure.kernel := by
  intro ch failure bad
  cases src <;> cases ch <;> simp only [selectFile,Choice.resolve] at bad
  all_goals repeat' first | contradiction | (cases bad; exact of_tables rfl rfl) | split at bad | split

private theorem source (k tab args) : Action (Source.resolve k tab args) := by
  unfold Source.resolve
  repeat' first
    | with_reducible apply Seek.desc
    | (rintro _ _ _ ⟨⟩ <;> exact .refl _)
    | signal_setter_step

private theorem population (args limit) : Action (PopulatedCount.read args limit) := by
  intro ctx last v ran
  unfold PopulatedCount.read at ran
  cases pop : populatesCopies args <;> simp only [pop,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at ran
  · cases ran; exact .refl _
  · obtain ⟨a,mid,got,tail⟩ := run_bind_ok ran
    have kept := answer got
    cases a <;> try (cases tail; done)
    rename_i pages
    simp only [PopulatedCount] at tail
    try dsimp only at tail
    by_cases ok : pages ≤ limit
    · with_unfolding_all rw [dif_pos ok] at tail
      cases tail; exact kept
    · with_unfolding_all rw [dif_neg ok] at tail; cases tail

set_option maxHeartbeats 2000000 in
theorem file_body (args) : Action (executeFile args) := by
  intro ctx last v ran
  suffices frame : From ctx.kernel (executeFile args) from frame (.refl _) ran
  unfold executeFile
  repeat' first
    | (apply From.effect; assumption)
    | (apply From.effect; exact SetterFrame.trans (by assumption) (file_install ..))
    | (apply From.effect; exact SetterFrame.trans (by assumption) (failed_selection _ _ _ _ _ _ (by assumption)))
    | with_reducible apply From.of_action (source ..)
    | with_reducible apply From.of_action (population ..)
    | with_reducible apply From.of_action (choice ..)
    | with_reducible exact From.of_action Seek.table
    | setter_from_step

private theorem failed_driver (k sid sp args) {minimum} (ch : Choice sp minimum args .driver)
    (test : Nat → Option Errno) {e} (bad : ch.resolve k sid test Except.error Except.ok = .error e) :
    SetterFrame k e.kernel := by
  cases ch <;> simp only [Choice.resolve] at bad
  all_goals repeat' first | contradiction | (cases bad; exact of_tables rfl rfl) | split at bad | split

private theorem without_driver {k tab} (args) (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) :
    From k (executeDriverWithoutMmap args d) := by
  have result (sid sp) {minimum} (ch : Choice sp minimum args .driver) (test : Nat → Option Errno) :
      SetterFrame k (ch.resolve k sid test id (fun _ => .returning Errno.ENODEV.result k)).kernel := by
    cases ch <;> simp only [Choice.resolve,id_eq] <;> repeat' first | exact of_tables rfl rfl | split
  unfold executeDriverWithoutMmap
  repeat' first
    | (apply From.effect; exact .refl _)
    | (apply From.effect; apply result)
    | with_reducible apply From.of_action (choice ..)
    | setter_from_step

private theorem driver_map (args opened noExec mapping) : Action (executeDriverMapping args opened noExec mapping) := by
  intro ctx last v ran
  suffices frame : From ctx.kernel (executeDriverMapping args opened noExec mapping) from frame (.refl _) ran
  have install (k : KernelData) (sid : AddressSpaceId) (addr : Nat) :
      SetterFrame k (installDriverMapping k sid mapping args addr).kernel := of_tables rfl rfl
  unfold executeDriverMapping
  repeat' first
    | (apply From.effect; assumption)
    | (apply From.effect; exact SetterFrame.trans (by assumption) (install _ _ _))
    | (apply From.effect; exact SetterFrame.trans (by assumption) (failed_driver _ _ _ _ _ _ (by assumption)))
    | with_reducible apply From.of_action (choice ..)
    | setter_from_step

private theorem route {k tab} (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) {method}
    (routed : LinuxUser.Syscalls.Files.FileOperations.mmapRoute d = .method method) (req) : Action (method req) := by
  unfold LinuxUser.Syscalls.Files.FileOperations.mmapRoute at routed
  generalize eq : d.openFile.target = target at routed
  cases target <;> try contradiction
  case driver file =>
    injection routed with same
    subst method
    cases file with
    | null _ | nsm _ => apply ret
    | kvm object =>
      cases object <;> try apply ret
      simp only [DriverFile.mapping]
      rename_i vcpu
      have read : Action (Kvm.vcpuMapping vcpu req) := by
        unfold Kvm.vcpuMapping; repeat' signal_setter_step
      intro ctx last val ran
      rw [StateT.run_map] at ran
      cases seen : (Kvm.vcpuMapping vcpu req).run ctx with
      | error err => rw [seen] at ran; contradiction
      | ok pair => obtain ⟨v,m⟩ := pair; rw [seen] at ran; cases ran; exact read seen

private theorem from_saved {a k : KernelData} (prior : SetterFrame a k) {α} {body : SysM α}
    (frame : From k body) : From a body := by
  intro ctx last v before ran
  have reverse : SetterFrame k a := ⟨fun q => (prior.tasks q).symm,fun q => (prior.processes q).symm⟩
  exact prior.trans (frame (reverse.trans before) ran)

set_option maxHeartbeats 2500000 in
theorem body (args) : Action (Memory.Mmap.execute args) := by
  intro ctx last v ran
  suffices frame : From ctx.kernel (Memory.Mmap.execute args) from frame (.refl _) ran
  unfold Memory.Mmap.execute
  repeat' first
    | (apply From.effect; exact SetterFrame.trans (by assumption) (anonymous_effect ..))
    | with_reducible apply from_saved (by assumption) (without_driver _ _)
    | with_reducible apply From.of_action (driver_map ..)
    | with_reducible apply From.of_action (file_body _)
    | with_reducible apply From.of_action (route _ (by assumption) _)
    | with_reducible apply From.of_action (Seek.desc ..)
    | with_reducible exact From.of_action Seek.table
    | with_reducible apply From.of_action (choice ..)
    | setter_from_step

theorem dispatch {k raw answers cpu r} (ran : Syscalls.execute k 9 raw answers cpu = .ok r) :
    SetterFrame k r.kernel ∧ ∃ v, r.outcome = .returns v :=
  returning (body := fun raw => Memory.Mmap.execute (Arguments.decode raw)) rfl (body _) ran

end SetterFrame.MmapCall

/-- A retained child of a positive PID-1 fork is the unique non-init
process in the post-state domain, irrespective of its exit status. -/
theorem continuous_child_of_domain {h : List Edge} {k : KernelData} {tid : Tid}
    (domain : ProcessDomain k (some tid))
    (bounds : ∀ q, ContinuousFork h q → 1 < q.val) :
    ∀ q, ContinuousFork h q → (k.process? q.toProcessId).isSome = true → q = tid := by
  intro q fork retained
  have mem : q.toProcessId ∈ k.processes := by
    change (k.processes.get? q.toProcessId).isSome = true at retained
    simpa using retained
  rcases domain.group _ mem with init | child
  · have val := congrArg ProcessId.val init
    change q.val = 1 at val
    exact False.elim ((Nat.ne_of_gt (bounds q fork)) val)
  · have eq : q.toProcessId = tid.toProcessId := by simpa using child
    cases q; cases tid; exact congrArg Tid.mk (congrArg ProcessId.val eq)

namespace SetterFrame

end SetterFrame

open LinuxUser.Syscalls.Files in
theorem write_pipe_handler_frame (ctx : Context) {table space} (d : DescriptorContext ctx.kernel table)
    (args : Write.Arguments) (fd : args.descriptor.toNat = d.descriptor)
    (files : ctx.kernel.currentFileTable? = some table)
    (mapped : ctx.kernel.currentSpace? = some space) {id : PipeId}
    (pipe : d.openFile.target = .pipe id) (writable : d.openFile.Writable)
    (reader : ctx.kernel.pipeHasReader id = true)
    {v last} (ran : (Write.execute args).run ctx = .ok (v,last)) : SetterFrame ctx.kernel last.kernel :=
  write_pipe_handler_apply ctx d args fd files mapped pipe writable reader (fun _ last => SetterFrame ctx.kernel last.kernel) (.refl _)
    (fun _ _ _ _ _ => SetterFrame.PipeIO.write _ _ _ _ _) ran

theorem fork_nonpositive_keeps_kernel {k : KernelData} {ans : List Answer} {cpu : CpuInfo}
    {v : BitVec 64} {last : Context} {owner : Tid} (cur : k.current = some owner)
    (nonpositive : v.toInt ≤ 0) (ran : Fork.execute.run {kernel := k,answers := ans,cpu} = .ok (v,last)) :
    last.kernel = k := by
  obtain ⟨parent,entry,proc,space,files,fs,task,phase,process,vm,table,context,spec⟩ := fork_success_lookups ran
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change (Clone.execute args).run _ = _ at ran
  have fork : args.isFork = true := by decide +kernel
  have flag (f : BitVec 32) (member : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide +kernel
  have stack : (args.stack != 0) = false := by decide +kernel
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute, fork, flag, flags, stack,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at ran
  simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,
    getFsContext,getCurrent,setKernel,
    task,phase,process,vm,table,context,cur,spec,pure,StateT.pure,Except.pure,
    bind,StateT.bind,Except.bind,StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,
    StateT.get,StateT.set,StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,
    throw,MonadExceptOf.throw] at ran
  split at ran
  · contradiction
  · rename_i r read
    obtain ⟨choice, ctx⟩ := r
    obtain ⟨same, -⟩ := clone_choice_read read
    obtain ⟨kc, ac, ec, gc, cc⟩ := ctx
    cases (congrArg Context.kernel same : kc = k)
    cases choice with
    | failed error allowed =>
      simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨-, rfl⟩ := ran
      rfl
    | created tid valid unused copied =>
      -- A created task returns its TID, which is above 1.
      obtain ⟨tv⟩ := tid
      simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,cur,
        getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
        StateT.set,set,MonadStateOf.set] at ran
      obtain ⟨rfl, -⟩ := ran
      have bounds : 1 < tv ∧ tv < pidMaxLimit := valid
      have signed : (BitVec.ofNat 64 tv).toInt = (tv : Int) := by
        obtain ⟨blo, bhi⟩ := bounds
        unfold pidMaxLimit at bhi
        rw [← BitVec.ofInt_natCast,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
      rw [signed] at nonpositive
      omega



theorem SetterFrame.quiet_completion {s u : KernelState} {owner : Tid} {r : Result} {v es}
    (frame : SetterFrame s.external r.kernel) (out : r.outcome = .returns v)
    (quiet : (r.kernel.task? owner).all (fun t => !t.signalPending))
    (done : Engine.completeSyscall P s owner r = .next u es) : SetterFrame s.external u.external := by
  have diff : compare owner (⟨owner.val+1⟩ : Tid) ≠ .eq := by
    intro eq
    have bad := congrArg Tid.val ((LinuxUserProofs.tid_compare_eq _ _).mp eq)
    change owner.val = owner.val+1 at bad
    omega
  have procs := (completeSyscall_signalQuiet_other out diff quiet done).1
  exact frame.trans ⟨fun q => completeSyscall_return_signalView out quiet done q,
    fun q => by simp only [KernelData.process?,procs]⟩

private def notificationFields (p : Process) := (p.groupExit,p.leaderExitStatus)

private theorem notify_wake_fields (k : KernelData) (pid : ProcessId) (tid q : Tid) :
    let u := (k.wakeForSignal pid tid Signal.SIGCHLD).1
    (u.process? q.toProcessId).map notificationFields = (k.process? q.toProcessId).map notificationFields ∧
    (u.task? q).map Task.exitWork = (k.task? q).map Task.exitWork := by
  have wake (v : KernelData) (t : Tid) :
      ((v.modifyTask t (fun x => {x with sharedSignalWake := true})).task? q).map Task.exitWork =
        (v.task? q).map Task.exitWork := by
    rw [LinuxUserProofs.task?_modifyTask]
    split <;> first | rfl | (subst q; cases v.task? t <;> rfl)
  simp only [KernelData.wakeForSignal,Id.run,pure]
  repeat' split
  all_goals constructor
  all_goals first | rfl | exact wake _ _ | exact modify_read notificationFields _ _ _ _ (fun _ => rfl)

private theorem notify_queue_fields {k u : KernelData} {pid flag answers rest}
    (done : k.queueParentNotification pid flag answers = some (u, rest)) (q : Tid) :
    (∀ p, u.process? q.toProcessId = some p →
      (k.process? q.toProcessId).map notificationFields = some (notificationFields p)) ∧
    (u.task? q).map Task.exitWork = (k.task? q).map Task.exitWork := by
  unfold KernelData.queueParentNotification at done
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at done
  obtain ⟨child,hc,notify,hn,owner,ho,task,ht,parent,hp,leader,hl,result⟩ := done
  have finish (info : Signal.Info) (dump : Option Bool) (auto : Bool) :
      let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
      let n := w.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending ++ [info]}
      let m := n.modifyProcess pid fun p => {p with coreDumped := dump}
      let v := if auto then m.reapProcess pid else m
      (∀ p, v.process? q.toProcessId = some p →
        (k.process? q.toProcessId).map notificationFields = some (notificationFields p)) ∧
      (v.task? q).map Task.exitWork = (k.task? q).map Task.exitWork := by
    dsimp only
    let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
    let n := w.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending ++ [info]}
    let m := n.modifyProcess pid fun p => {p with coreDumped := dump}
    have kept := notify_wake_fields k task.process owner q
    have eq : (m.process? q.toProcessId).map notificationFields = (k.process? q.toProcessId).map notificationFields :=
      (modify_read notificationFields n pid q.toProcessId (fun p => {p with coreDumped := dump}) (fun _ => rfl)).trans
        ((modify_read notificationFields w task.process q.toProcessId (fun p => {p with sharedPending := p.sharedPending ++ [info]}) (fun _ => rfl)).trans kept.1)
    constructor
    · intro p found
      have retain : m.process? q.toProcessId = some p := by
        cases auto with
        | false => exact found
        | true =>
          change (m.processes.erase pid)[q.toProcessId]? = some p at found
          rw [Std.TreeMap.getElem?_erase] at found
          split at found <;> first | contradiction | exact found
      rw [← eq,retain]; rfl
    · cases auto with
      | false => exact kept.2
      | true =>
        have r := congrArg (fun x => x.map (fun v => v.2.1)) (reap_task_signalView m pid q)
        exact (by simpa only [Option.map_map,Function.comp_def,taskSignalView] using r :
          ((m.reapProcess pid).task? q).map Task.exitWork = (m.task? q).map Task.exitWork) |>.trans kept.2
  split at result <;> simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at result
  all_goals repeat' first | obtain ⟨_, _, result⟩ := result | split at result
  all_goals first | exact finish _ _ _ | contradiction | (cases result; exact finish _ _ _)

/-- The notification publishes an already recorded exit. Its SIGCHLD wakeup
and optional autoreap preserve the commitment of every retained child. -/
theorem notify_reply_provenance {h : List Edge} {s u : KernelState} {answers es} {pid : ProcessId}
    (idle : s.external.current = none) (pending : s.external.notifyingChild = some pid)
    (step : Engine.step P s (.reply answers) = .next u es) :
    HandlerProvenance h ⟨s,.reply answers,u,es⟩ := by
  refine ⟨notify_reply_publication idle pending step,?_⟩
  intro tid p fork found
  simp only [Engine.step,idle,pending,Option.isNone_none,Option.isSome_some,Bool.and_self,↓reduceIte] at step
  split at step <;> try contradiction
  rename_i next events got
  cases step
  unfold KernelData.notifyParent at got
  simp only [pending,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at got
  obtain ⟨status,statusAt,got⟩ := got
  cases answers <;> try contradiction
  rename_i answer tail
  change ((answer.succeedsOr? Errno.EAGAIN).bind _) = _ at got
  obtain ⟨allocation,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨pair,queued,done⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨next,rest⟩ := pair
  cases rest <;> try contradiction
  cases done
  obtain ⟨retain,work⟩ := notify_queue_fields queued tid
  obtain ⟨old,lookup,eq⟩ := Option.map_eq_some_iff.mp (retain p found)
  have group : old.groupExit = p.groupExit := congrArg Prod.fst eq
  have leader : old.leaderExitStatus = p.leaderExitStatus := congrArg Prod.snd eq
  constructor
  · intro after
    refine ⟨(alive_dying_of_exit_work found lookup group leader work).1 ▸ after,?_⟩
    change ((Edge.mk _ _ _ _).call.any _) = false
    simp [Edge.call,idle]
  · intro after before
    have dying := (alive_dying_of_exit_work found lookup group leader work).2
    rw [dying,before] at after; contradiction
  · intro delivered
    change (Alive tid s && (Dying tid _ || _)) = true at delivered
    simp only [Bool.and_eq_true] at delivered
    obtain ⟨live,hit⟩ := delivered
    have dying := (alive_dying_of_exit_work found lookup group leader work).2
    rw [dying,live_not_dying live] at hit
    by_cases same : pid = tid.toProcessId
    · have published : old.exitStatus = some status := by simpa [same,lookup] using statusAt
      change ((s.external.task? tid).any (fun t => t.exitWork.isNone) &&
        (s.external.process? tid.toProcessId).any (fun p =>
          p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone)) = true at live
      simp [lookup,published] at live
    · change (false || (([Event.exit pid status].filterMap (fun
          | .exit id st => if id == tid.toProcessId then some st else none
          | _ => none)).any fun
          | .killed sig _ => sig == Signal.SIGKILL
          | _ => false)) = true at hit
      simp [same] at hit
  · intro core prior
    simpa only [found,lookup,Option.bind_some,group] using prior


section ConnectResults
open LinuxUser.Syscalls.Socket

private theorem outcomes_stop (e : Stop) : Outcomes (throw e : SysM Outcome) ReturnsOrBlocks := by
  rintro _ _ _ ⟨⟩

local macro "connect_result_step" : tactic => `(tactic| (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;> (try dsimp only) <;> first
  | with_reducible apply outcomes_block
  | with_reducible apply outcomes_stop
  | (apply outcomes_pure; exact Or.inl ⟨_,rfl⟩)
  | with_reducible refine outcomes_tail (fun _ => ?_)
  | split)

private theorem await_results (fd) : Outcomes ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.awaitConnection) fd) ReturnsOrBlocks := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' connect_result_step

private theorem vsock_connect_results (fd id sock state bytes nonblock) :
    Outcomes (Vsock.connect fd id sock state bytes nonblock) ReturnsOrBlocks := by
  unfold Vsock.connect
  repeat' first | with_reducible apply await_results | connect_result_step

private theorem connect_results (a) : Outcomes (Connect.execute a) ReturnsOrBlocks := by
  unfold Connect.execute
  repeat' first | with_reducible apply vsock_connect_results | connect_result_step

end ConnectResults

namespace SetterFrame

/-- A retry changes only the mapping of the faulting stack. The site predicate
identifies facts such as descriptor lookup that survive each individual growth. -/
private theorem site_retry {site : KernelData → Prop} {op : SysM Outcome} {ok : Outcome → Prop}
    (stable : ∀ k id start count perms kind, site k → site (StackGrowth.grow k id start count perms kind))
    (body : ∀ {ctx last v}, site ctx.kernel → op.run ctx = .ok (v,last) →
      SetterFrame ctx.kernel last.kernel ∧ ok v)
    {ctx last v} (old : site ctx.kernel) (ran : (growingStacks op).run ctx = .ok (v,last)) :
    SetterFrame ctx.kernel last.kernel ∧ ok v := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran old ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · obtain ⟨frame,typed⟩ := ih _ (stable _ _ _ _ _ _ old) _ ran
        refine ⟨SetterFrame.trans ?_ frame,typed⟩
        unfold StackGrowth.grow
        split <;> exact SetterFrame.of_tables rfl rfl
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact body old accepted
    · contradiction

private theorem site_dispatch {site : KernelData → Prop} {op : RawArguments → SysM Outcome}
    {ok : Outcome → Prop} {k nr raw answers cpu r}
    (which : catalog.lookup nr = some (fun a => growingStacks (op a)))
    (stable : ∀ k id start count perms kind, site k → site (StackGrowth.grow k id start count perms kind))
    (body : ∀ {ctx last v}, site ctx.kernel → (op raw).run ctx = .ok (v,last) →
      SetterFrame ctx.kernel last.kernel ∧ ok v) (prior : site k)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SetterFrame k r.kernel ∧ ok r.outcome := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  unfold runOutcome at ran
  dsimp only [Bind.bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair tested
  obtain ⟨out,ctx⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at tested
  obtain ⟨o,mid,rawRan,rest⟩ := run_bind_ok tested
  obtain ⟨frame,typed⟩ := site_retry stable body prior rawRan
  have finish (o : Outcome) : Action (do
      if o matches .returns _ then Driver.releaseUnheld (← getCurrentTask).space
      return o) := by
    cases o <;> dsimp only <;> repeat' first | with_reducible apply driver | with_reducible exact task | signal_setter_step
  refine ⟨frame.trans (finish o rest),?_⟩
  cases o <;> dsimp only at rest <;> first
    | (cases rest; exact typed)
    | (obtain ⟨_,_,_,rest⟩ := run_bind_ok rest
       obtain ⟨_,_,_,last⟩ := run_bind_ok rest
       cases last; exact typed)

end SetterFrame

section IoctlSite
open LinuxUser.Syscalls.Files

def NsmDescriptorAt (raw : RawArguments) (k : KernelData) : Prop :=
  ∃ (table : FileTable) (d : DescriptorContext k table) (node : FileId),
    k.currentFileTable? = some table ∧ (raw.arg1.setWidth 32).toNat = d.descriptor ∧
    d.openFile.target = .driver (.nsm node)

private theorem nsm_grow (raw : RawArguments) (k : KernelData) (id start count perms kind)
    (site : NsmDescriptorAt raw k) : NsmDescriptorAt raw (StackGrowth.grow k id start count perms kind) := by
  obtain ⟨table,⟨fd,entry,file,seen,opened⟩,node,files,num,target⟩ := site
  unfold StackGrowth.grow
  split <;> exact ⟨table,⟨fd,entry,file,seen,opened⟩,node,files,num,target⟩

private theorem nsm_handler {ctx last : Context} {v} (raw : RawArguments) (site : NsmDescriptorAt raw ctx.kernel)
    (ran : (Ioctl.execute (Ioctl.Arguments.decode raw)).run ctx = .ok (v,last)) :
    SetterFrame ctx.kernel last.kernel ∧ ∃ n, v = .returns n := by
  obtain ⟨table,d,node,files,num,target⟩ := site
  have tables : getFileTable.run ctx = .ok (table,ctx) := by simp [getFileTable,StateT.run_bind,files]; rfl
  have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d,ctx) := by
    cases d with
    | mk n entry opened fdFound fileFound => exact LinuxUserProofs.VM.descriptorContext_run _ _ n entry opened ctx fdFound fileFound
  simp only [Ioctl.execute, Ioctl.Arguments.decode,StateT.run_bind,StateT.run_get,pure_bind,tables,ok_bind_step,
    num,lookup,FileOperations.ioctl,target,DriverFile.ioctl] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; exact ⟨.refl _,_,rfl⟩)
    | (rw [StateT.run_map] at ran
       dsimp only [Functor.map,Except.map] at ran
       split at ran <;> try contradiction
       rename_i pair tested
       obtain ⟨x,after⟩ := pair
       cases ran
       exact ⟨SetterFrame.nsm_ioctl _ _ tested,_,rfl⟩)

theorem nsm_dispatch {k nrArgs answers cpu r} (site : NsmDescriptorAt nrArgs k)
    (ran : Syscalls.execute k 16 nrArgs answers cpu = .ok r) :
    SetterFrame k r.kernel ∧ ∃ n, r.outcome = .returns n :=
  SetterFrame.site_dispatch (op := fun a => Ioctl.execute (Ioctl.Arguments.decode a)) rfl
    (nsm_grow nrArgs) (nsm_handler nrArgs) site ran

end IoctlSite

namespace SetterFrame.PipeIO
open LinuxUser.Syscalls.Pipe

private theorem pipe_outcomes_if {c : Prop} [Decidable c] {a b : SysM Outcome}
    (yes : Outcomes a ReturnsOrBlocks) (no : Outcomes b ReturnsOrBlocks) :
    Outcomes (if c then a else b) ReturnsOrBlocks := by split <;> assumption

private theorem pipe_throw_bind {α} (err : Stop) (f : α → SysM Outcome) :
    Outcomes ((throw err : SysM α) >>= f) ReturnsOrBlocks := by rintro _ _ _ ⟨⟩

local macro "pipe_result_step" : tactic => `(tactic| (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;> (try dsimp only) <;> first
  | with_reducible apply pipe_outcomes_if
  | with_reducible apply pipe_throw_bind
  | with_reducible apply outcomes_block
  | with_reducible apply outcomes_stop
  | (apply outcomes_pure; exact Or.inl ⟨_,rfl⟩)
  | with_reducible refine outcomes_tail (fun _ => ?_)
  | split)

private theorem read_pass_results (file opened id buffers count first) :
    Outcomes ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id buffers count first) ReturnsOrBlocks := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' pipe_result_step

private theorem read_iter_results (file opened id buffers count) :
    Outcomes ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
      file opened id buffers count) ReturnsOrBlocks := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' first | with_reducible apply read_pass_results | pipe_result_step

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem write_pass_results {ctx last : Context} {out : Outcome} (file opened id buffers count written first)
    (reader : ctx.kernel.pipeHasReader id = true)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first).run ctx = .ok (out,last)) : ReturnsOrBlocks out := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  intro ran
  obtain ⟨pipe,mid,hp,tail⟩ := run_bind_ok ran
  have openEnd := pipe_write_pass_reader reader hp
  obtain ⟨k,next,got,rest⟩ := run_bind_ok tail
  cases got
  simp only [openEnd,Bool.false_eq_true,ite_false] at rest
  let finish {op : SysM Outcome} {v} (ran : op.run mid = .ok (v,last)) (body : Outcomes op ReturnsOrBlocks) :=
    body ran
  apply finish rest
  clear ran tail rest
  repeat' pipe_result_step

theorem write_results {ctx last : Context} {out : Outcome} (file opened id addr count)
    (reader : ctx.kernel.pipeHasReader id = true)
    (ran : (LinuxUser.Syscalls.Pipe.write file opened id addr count).run ctx = .ok (out,last)) : ReturnsOrBlocks out := by
  unfold LinuxUser.Syscalls.Pipe.write at ran
  dsimp only at ran
  split at ran
  · cases ran; exact .inl ⟨_,rfl⟩
  · exact write_pass_results _ _ _ _ _ _ _ reader ran

theorem vector_results {ctx last : Context} {out : Outcome} (file opened id addr count writing)
    (reader : writing = true → ctx.kernel.pipeHasReader id = true)
    (ran : (LinuxUser.Syscalls.Pipe.vector file opened id addr count writing).run ctx = .ok (out,last)) : ReturnsOrBlocks out := by
  unfold LinuxUser.Syscalls.Pipe.vector at ran
  obtain ⟨iter,mid,imported,rest⟩ := run_bind_ok ran
  cases iter <;> dsimp only at rest
  all_goals first | (cases rest; exact .inl ⟨_,rfl⟩) | skip
  cases writing with
  | false => exact read_iter_results _ _ _ _ _ rest
  | true =>
    exact write_pass_results _ _ _ _ _ _ _ (by rw [iovec_kernel addr count.toNat imported]; exact reader rfl) rest

end SetterFrame.PipeIO

section PipeCatalog
open LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection.PipeVector

private theorem writev_pipe_site {ctx last : Context} {v} (a : Writev.Arguments)
    (site : PipeDescriptorAt true a.descriptor.toNat ctx.kernel) (ran : (Writev.execute a).run ctx = .ok (v,last)) :
    SetterFrame ctx.kernel last.kernel ∧ ReturnsOrBlocks v := by
  obtain ⟨table,d,id,files,fd,target,rights⟩ := site
  cases mapped : ctx.kernel.currentSpace? with
  | none =>
    have tbl : getFileTable.run ctx = .ok (table,ctx) := by simp [getFileTable,StateT.run_bind,files]; rfl
    have missing : getAddressSpace.run ctx = .error .currentSpaceMissing := by
      simp [getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,mapped]; rfl
    simp only [Writev.execute,StateT.run_bind,StateT.run_get,pure_bind,tbl,ok_bind_step,missing] at ran
    contradiction
  | some space =>
    rw [writev_pipe ctx d a fd files mapped target rights.1] at ran
    exact ⟨SetterFrame.PipeIO.write_vector_of_reader _ _ _ _ _ rights.2 ran,
      SetterFrame.PipeIO.vector_results _ _ _ _ _ _ (fun _ => rights.2) ran⟩

theorem writev_pipe_dispatch {k raw answers cpu r} (site : PipeDescriptorAt true (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 20 raw answers cpu = .ok r) :
    SetterFrame k r.kernel ∧ ReturnsOrBlocks r.outcome :=
  SetterFrame.site_dispatch (op := fun a => Writev.execute (Writev.Arguments.decode a)) rfl
    (pipe_site_grow true _) (writev_pipe_site _) site ran

private theorem write_pipe_site {ctx last : Context} {v} (a : Write.Arguments)
    (site : PipeDescriptorAt true a.descriptor.toNat ctx.kernel) (ran : (Write.execute a).run ctx = .ok (v,last)) :
    SetterFrame ctx.kernel last.kernel ∧ ReturnsOrBlocks v := by
  obtain ⟨table,d,id,files,fd,target,rights⟩ := site
  cases mapped : ctx.kernel.currentSpace? with
  | none =>
    have tbl : getFileTable.run ctx = .ok (table,ctx) := by simp [getFileTable,StateT.run_bind,files]; rfl
    have missing : getAddressSpace.run ctx = .error .currentSpaceMissing := by
      simp [getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,mapped]; rfl
    simp only [Write.execute,StateT.run_bind,StateT.run_get,pure_bind,tbl,ok_bind_step,missing] at ran
    contradiction
  | some space =>
    refine ⟨write_pipe_handler_frame ctx d a fd files mapped target rights.1 rights.2 ran,?_⟩
    apply write_pipe_handler_apply ctx d a fd files mapped target rights.1 rights.2 (fun out _ => ReturnsOrBlocks out) (.inl ⟨_,rfl⟩) _ ran
    exact fun _ _ _ _ _ => SetterFrame.PipeIO.write_results _ _ _ _ _

theorem write_pipe_dispatch {k raw answers cpu r} (site : PipeDescriptorAt true (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) :
    SetterFrame k r.kernel ∧ ReturnsOrBlocks r.outcome :=
  SetterFrame.site_dispatch (op := fun a => Write.execute (Write.Arguments.decode a)) rfl
    (pipe_site_grow true _) (write_pipe_site _) site ran

end PipeCatalog

namespace SetterFrame.RegularRead
open LinuxUser.Syscalls.Files

theorem copy_iovecs {k u : KernelData} {buffers bytes} (copied : writeIovecBytes k buffers bytes = some u) :
    SetterFrame k u := by
  induction buffers generalizing k bytes with
  | nil => cases copied; exact .refl _
  | cons buffer rest ih =>
    cases bytes with
    | nil => cases copied; exact .refl _
    | cons b bs =>
      simp only [writeIovecBytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at copied
      obtain ⟨mid,first,tail⟩ := copied
      exact (userCopy first).trans (ih tail)

private theorem offset (k : KernelData) (fd file n) : SetterFrame k (k.setOpenFileOffset fd file n) :=
  of_tables rfl rfl

theorem read_effect {k : KernelData} {table : FileTable} (c : Read.FileTarget.Context k table)
    (choice : Read.FileTarget.Choice k c) : From k (Read.effect k (.file c) choice) := by
  dsimp only [Read.effect]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  cases choice <;> repeat' (try dsimp only) <;> first
    | contradiction
    | (apply From.effect; exact (SetterFrame.trans (userCopy (by assumption)) (offset _ _ _ _)))
    | (apply From.effect; exact userCopy (by assumption))
    | with_reducible apply From.of_action (ret _)
    | with_reducible apply From.of_action (stop _)
    | split

theorem readv_effect {k : KernelData} {table : FileTable} (c : Readv.Context k table)
    (choice : Readv.Choice k c) : From k (Readv.effect k c choice) := by
  unfold Readv.effect
  cases choice <;> repeat' (try dsimp only) <;> first
    | contradiction
    | (apply From.effect; exact (SetterFrame.trans (copy_iovecs (by assumption)) (offset _ _ _ _)))
    | (apply From.effect; exact copy_iovecs (by assumption))
    | with_reducible apply From.of_action (ret _)
    | with_reducible apply From.of_action (stop _)
    | split

end SetterFrame.RegularRead

namespace SetterFrame.RegularWrite
open LinuxUser.Syscalls.Files

private theorem write_tables (k : KernelData) (file pos bytes) :
    exitTables (k.writeFile file pos bytes) = exitTables k := by
  unfold KernelData.writeFile
  split <;> first | rfl | skip
  split <;> first | rfl | exact ProcOpen.sync _ _

private theorem tracked (k : KernelData) (file pos bytes) :
    SetterFrame k (k.writeFile file pos bytes) := by
  have kept := write_tables k file pos bytes
  exact of_tables (congrArg Prod.snd kept) (congrArg (fun t => t.1.1) kept)

theorem write_effect {k : KernelData} {table : FileTable} (c : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k c) : SetterFrame k (Write.effect k (.file c) choice).kernel := by
  dsimp only [Write.effect]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  cases choice <;> repeat' (try dsimp only) <;> first
    | contradiction
    | exact .refl _
    | exact of_tables rfl rfl
    | (apply SetterFrame.trans (tracked k _ _ _); exact of_tables rfl rfl)
    | split

theorem writev_effect {k : KernelData} {table : FileTable} (c : Writev.FileTarget.Context k table)
    (choice : Writev.FileTarget.Choice k c) : SetterFrame k (Writev.effect k (.file c) choice).kernel := by
  dsimp only [Writev.effect]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  cases choice <;> repeat' (try dsimp only) <;> first
    | contradiction
    | exact .refl _
    | exact of_tables rfl rfl
    | (apply SetterFrame.trans (tracked k _ _ _); exact of_tables rfl rfl)
    | split

end SetterFrame.RegularWrite

section RegularFileSite
open LinuxUser.Syscalls.Files LinuxUserProofs.VM

end RegularFileSite


section MissingTransferDescriptor
open LinuxUser.Syscalls.Files LinuxUserProofs.VM

end MissingTransferDescriptor

theorem unhandled_child_trap_provenance {h : List Edge} {s u : KernelState} {tid : Tid} {d es}
    (ref : KernelData.TaskAt s.external tid) (trap : Trap) (growths : List Nat)
    (parent : Pid1ProcessFacts s.external) (child : tid.toProcessId ≠ .namespaceInit)
    (leader : ref.task.process = tid.toProcessId) {proc : Process}
    (found : s.external.process? ref.task.process = some proc) (live : proc.leaderExitStatus = none)
    (covered : Signal.pastEndGap s.external ref.task trap = false) {sig : Nat}
    (signal : (if Signal.pastEndFault s.external ref.task trap then some Signal.SIGBUS
               else Signal.trapSignal trap s) = some sig)
    (unhandled : Engine.forcedHandler proc ref.task sig = none)
    (onlyChild : ∀ q, ContinuousFork h q → (u.external.process? q.toProcessId).isSome = true → q = tid)
    (done : Engine.trapped P s ref trap growths = .next u es) :
    HandlerProvenance h ⟨s,d,u,es⟩ := by
  have other : ref.task.process ≠ .namespaceInit := by simpa [leader] using child
  obtain ⟨model,_,_,different⟩ := unhandled_child_trap ref trap growths found other
    (child_fatal_has_peer parent other) (by simp [ProcessId.requireNotGlobalInit,other]) covered signal unhandled
  rw [model] at done
  cases done
  apply staged_provenance (tid := tid) (proc := proc) (status := .killed sig true)
  · simpa [leader] using found
  · exact live
  · simp [leader]
  · simp [isFatalKill,different]
  · exact onlyChild
  · simp

theorem child_delivery_provenance {h : List Edge} {s u : KernelState} {d es tid task proc events interrupted growths}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (leader : task.process = tid.toProcessId) (other : tid ≠ pid1) (child : tid.toProcessId ≠ .namespaceInit)
    (parent : Pid1ProcessFacts s.external) (live : proc.leaderExitStatus = none)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    (queues : ∀ info : Signal.Info, info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending →
      info.number = Signal.SIGKILL → Dying tid s = true)
    (onlyChild : ∀ q, ContinuousFork h q → (u.external.process? q.toProcessId).isSome = true → q = tid)
    (noRevive : Alive tid u = true → Alive tid s = true)
    (noSend : KillCall tid ⟨s,d,u,es⟩ = false)
    (clean : ∀ q st, Event.exit q st ∉ es)
    (done : Engine.deliverSignals P s tid events interrupted growths = .next u es) :
    HandlerProvenance h ⟨s,d,u,es⟩ := by
  have kept := deliverSignals_keeps_published found group other (by simpa [leader] using child) parent defaults live done
  have fresh := delivery_no_first_commitment found group leader other child parent defaults queues done
  constructor
  · intro q p st after status changed
    exact (changed (kept _ _ (Option.bind_eq_some_iff.mpr ⟨p,after,status⟩))).elim
  · intro q p fork after
    obtain rfl := onlyChild q fork (Option.isSome_of_eq_some after)
    constructor
    · exact fun alive => ⟨noRevive alive,noSend⟩
    · intro marked unmarked
      rw [fresh unmarked] at marked
      contradiction
    · intro hit
      change (Alive q s && (Dying q u || _)) = true at hit
      rw [exits_empty_without_exit q ⟨s,d,u,es⟩ clean] at hit
      simp only [List.any_nil,Bool.or_false,Bool.and_eq_true] at hit
      have off := fresh (live_not_dying hit.1)
      simp [off] at hit
    · intro core prev
      have prior : proc.groupExit = some (.killed Signal.SIGKILL core) := by
        change (s.external.process? q.toProcessId).bind Process.groupExit = _ at prev
        simpa [← leader,group] using prev
      exact deliverSignals_keeps_commitment found group leader other child parent defaults prior done

/-- A queued SIGKILL of a process leader has an observable death commitment. -/
def SigkillQueuedDying (s : KernelState) : Prop :=
  ∀ tid task proc, s.external.task? tid = some task →
    s.external.process? tid.toProcessId = some proc →
    ∀ info : Signal.Info, info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending →
      info.number = Signal.SIGKILL → Dying tid s = true

theorem sigkillQueuedDying_boot {b s} (loaded : sBoot installed gateElf b = some s) :
    SigkillQueuedDying s := by
  intro tid task proc found group info queued _
  have mem : tid ∈ s.external.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  rcases (ProcessDomain.boot loaded).task tid mem with rfl | impossible
  · have quiet := Cleanup.boot_pid1_signals_quiet loaded
    simp [(quiet.task _ found).1,quiet.group _ group] at queued
  · contradiction


/-- Queue provenance restricted to tasks without exit work in uncommitted groups. -/
def ActiveSigkillQueuedDying (s : KernelState) : Prop :=
  ∀ tid task proc, s.external.task? tid = some task → s.external.process? tid.toProcessId = some proc →
    task.exitWork = none → proc.groupExit = none →
    ∀ info : Signal.Info, info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending →
      info.number = Signal.SIGKILL → Dying tid s = true

theorem activeSigkillQueuedDying_boot {b s} (loaded : sBoot installed gateElf b = some s) :
    ActiveSigkillQueuedDying s := fun tid t p atT atP _ _ => sigkillQueuedDying_boot loaded tid t p atT atP

theorem WeakSignalFrame.activeSigkillQueuedDying {s u : KernelState}
    (frame : WeakSignalFrame s.external u.external) (prior : ActiveSigkillQueuedDying s) :
    ActiveSigkillQueuedDying u := by
  intro tid task proc atT atP running undecided info queued num
  obtain ⟨old,oldAt,groupExit,leader⟩ := frame.retained _ _ atP
  have views := frame.work tid
  obtain ⟨_,dying⟩ := alive_dying_of_exit_work atP oldAt groupExit leader views
  rw [dying]
  cases lookup : s.external.task? tid with
  | none => simp [lookup,atT] at views
  | some t =>
    have work : t.exitWork = none := by simpa [lookup,atT,running,eq_comm] using views
    apply prior tid t old lookup oldAt work (groupExit.trans undecided) info _ num
    rcases queued with priv | shared
    · obtain ⟨x,seen,mem⟩ := frame.privateKill _ _ atT _ priv num
      rw [lookup] at seen
      cases seen
      exact .inl mem
    · obtain ⟨x,seen,mem⟩ := frame.sharedKill _ _ atP _ shared num
      rw [oldAt] at seen
      cases seen
      exact .inr mem

theorem active_child_delivery_provenance {h : List Edge} {s u : KernelState} {d es tid task proc events interrupted growths}
    (prior : ActiveSigkillQueuedDying s)
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (leader : task.process = tid.toProcessId) (other : tid ≠ pid1) (child : tid.toProcessId ≠ .namespaceInit)
    (parent : Pid1ProcessFacts s.external) (live : proc.leaderExitStatus = none)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    (running : task.exitWork = none) (uncommitted : proc.groupExit = none)
    (onlyChild : ∀ q, ContinuousFork h q → (u.external.process? q.toProcessId).isSome = true → q = tid)
    (noRevive : Alive tid u = true → Alive tid s = true) (noSend : KillCall tid ⟨s,d,u,es⟩ = false)
    (clean : ∀ q st, Event.exit q st ∉ es)
    (done : Engine.deliverSignals P s tid events interrupted growths = .next u es) :
    HandlerProvenance h ⟨s,d,u,es⟩ :=
  child_delivery_provenance found group leader other child parent live defaults
    (prior tid task proc found (leader ▸ group) running uncommitted) onlyChild noRevive noSend clean done

theorem sigkill_recipient_of_active_leader {k : KernelData} {tid : Tid} {task : Task} {proc : Process}
    (taskAt : k.task? tid = some task) (procAt : k.process? tid.toProcessId = some proc)
    (leader : task.process = tid.toProcessId) (unblocked : Signal.member task.blockedSignals Signal.SIGKILL = false)
    (running : task.exitWork = none) : (k.wakeForSignal tid.toProcessId tid Signal.SIGKILL).2 = some tid := by
  rw [(privconst% LinuxUserProofs.Process.KillFrame LinuxUserProofs.TwoProcessFrame.wake_child)
    k tid task proc taskAt procAt leader running unblocked]

theorem activeSigkillQueuedDying_of_retained_views {s u : KernelState} (prior : ActiveSigkillQueuedDying s)
    (tasks : ∀ tid, (u.external.task? tid).map taskSignalView = (s.external.task? tid).map taskSignalView)
    (groups : ∀ pid p, u.external.process? pid = some p → s.external.process? pid = some p) :
    ActiveSigkillQueuedDying u := by
  intro tid task proc after group active undecided info mem number
  obtain ⟨_,dying⟩ := alive_dying_of_retained_views group (groups _ _ group) (tasks tid)
  rw [dying]
  have same := tasks tid
  cases before : s.external.task? tid with
  | none => simp [after,before] at same
  | some old =>
    have fields : taskSignalView task = taskSignalView old := by simpa [after,before] using same
    have queue := congrArg (fun t => t.2.2.1) fields
    change task.pendingSignals = old.pendingSignals at queue
    have work := congrArg (fun t => t.2.1) fields
    change task.exitWork = old.exitWork at work
    exact prior _ _ _ before (groups _ _ group) (work ▸ active) undecided _ (by simpa only [← queue] using mem) number

theorem activeSigkillQueuedDying_environment {s u : KernelState} {d es} (prior : ActiveSigkillQueuedDying s)
    (step : Engine.step P s d = .next u es)
    (env : (∃ id ev, d = .network id ev) ∨ (∃ file a, d = .trigger file a) ∨ (∃ pid, d = .reapExternal pid)) :
    ActiveSigkillQueuedDying u := activeSigkillQueuedDying_of_retained_views prior (environment_task_signalView step env)
      (fun _ _ found => environment_process_retained step env found)

theorem activeSigkillQueuedDying_of_views {s u : KernelState} (prior : ActiveSigkillQueuedDying s)
    (groups : processView u.external = processView s.external)
    (views : ∀ q, (u.external.task? q).map taskSignalView = (s.external.task? q).map taskSignalView) :
    ActiveSigkillQueuedDying u := by
  have tables := congrArg Prod.fst groups
  change u.external.processes = s.external.processes at tables
  exact activeSigkillQueuedDying_of_retained_views prior views
    (fun _ _ found => by simpa only [KernelData.process?,tables] using found)

theorem activeSigkillQueuedDying_pause_resume {s u : KernelState} {tid task entry answers es}
    (prior : ActiveSigkillQueuedDying s) (noKvm : NoKvm s.external)
    (found : s.external.task? tid = some task) (phase : task.phase = .blocked entry .pause)
    (step : Engine.step P s (.resume tid answers) = .next u es) : ActiveSigkillQueuedDying u := by
  obtain ⟨groups,_,views⟩ := pause_resume_frames noKvm found phase step
  exact activeSigkillQueuedDying_of_views prior groups views

theorem activeSigkillQueuedDying_quiet_schedule {s u tid es}
    (prior : ActiveSigkillQueuedDying s) (quiet : (s.external.task? tid).all (fun t => !t.signalPending))
    (ready : ScheduleReady s tid) (step : Engine.step P s (.schedule tid) = .next u es) :
    ActiveSigkillQueuedDying u :=
  (schedule_quiet_frame quiet ready step).1.weak.activeSigkillQueuedDying prior

def NoTaskBlocksSigkill (s : KernelState) : Prop :=
  ∀ tid task, s.external.task? tid = some task → Signal.member task.blockedSignals Signal.SIGKILL = false

theorem noTaskBlocksSigkill_boot {b s} (loaded : sBoot installed gateElf b = some s) : NoTaskBlocksSigkill s := by
  intro tid task found
  have member : tid ∈ s.external.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  rcases (ProcessDomain.boot loaded).task tid member with rfl | impossible
  · rw [((Cleanup.boot_pid1_signals_quiet loaded).task _ found).2.2]
    decide
  · contradiction

theorem sigkill_mask_of_signal_view {s u : KernelState} (prior : NoTaskBlocksSigkill s)
    (views : ∀ q, (u.external.task? q).map taskSignalView = (s.external.task? q).map taskSignalView) :
    NoTaskBlocksSigkill u := by
  intro q t found
  have same := views q
  cases old : s.external.task? q with
  | none => simp [found,old] at same
  | some v =>
    have fields : taskSignalView t = taskSignalView v := by simpa [found,old] using same
    have eq := congrArg (fun x => x.2.2.2.2) fields
    change t.blockedSignals = v.blockedSignals at eq
    rw [eq]
    exact prior _ _ old

private theorem sigkill_mask_loop {α β γ : Type} (read : β → γ)
    (step : α → β → Id (ForInStep β))
    (kept : ∀ a b, (match step a b with | .done b' | .yield b' => read b') = read b)
    (xs : List α) (b : β) : read (forIn xs b step : Id β) = read b := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih =>
    have h := kept a b
    simp only [List.forIn_cons]
    cases e : step a b with
    | done v => change read v = read b; simpa only [e] using h
    | yield v => exact (ih v).trans (by simpa only [e] using h)

theorem retarget_blocked_mask (k : KernelData) (tid q : Tid) (task : Task) (mask : BitVec 64) :
    ((k.retargetSignals tid task mask).task? q).map Task.blockedSignals = (k.task? q).map Task.blockedSignals := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply sigkill_mask_loop (fun (b : BitVec 64 × KernelData) => (b.2.task? q).map Task.blockedSignals)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]
        change ((b.2.modifyTask a.1 _).task? q).map Task.blockedSignals = _
        rw [LinuxUserProofs.task?_modifyTask]
        split
        · subst q; cases b.2.task? a.1 <;> rfl
        · rfl
      · simp only [ite_eq_right wake]; rfl

theorem noTaskBlocksSigkill_environment {s u : KernelState} {d es} (prior : NoTaskBlocksSigkill s)
    (step : Engine.step P s d = .next u es)
    (env : (∃ id ev, d = .network id ev) ∨ (∃ file a, d = .trigger file a) ∨ (∃ pid, d = .reapExternal pid)) :
    NoTaskBlocksSigkill u := sigkill_mask_of_signal_view prior (environment_task_signalView step env)

theorem noTaskBlocksSigkill_pause_resume {s u : KernelState} {tid task entry answers es}
    (prior : NoTaskBlocksSigkill s) (noKvm : NoKvm s.external)
    (found : s.external.task? tid = some task) (phase : task.phase = .blocked entry .pause)
    (step : Engine.step P s (.resume tid answers) = .next u es) : NoTaskBlocksSigkill u := by
  obtain ⟨_,_,views⟩ := pause_resume_frames noKvm found phase step
  exact sigkill_mask_of_signal_view prior views

theorem noTaskBlocksSigkill_quiet_schedule {s u tid es}
    (prior : NoTaskBlocksSigkill s) (quiet : (s.external.task? tid).all (fun t => !t.signalPending))
    (ready : ScheduleReady s tid) (step : Engine.step P s (.schedule tid) = .next u es) :
    NoTaskBlocksSigkill u :=
  sigkill_mask_of_signal_view prior (schedule_quiet_frame quiet ready step).1.tasks



theorem masks_boot {b s} (loaded : sBoot installed gateElf b = some s) :
    NoTaskBlocksSigkill s ∧ ActiveSigkillQueuedDying s :=
  ⟨noTaskBlocksSigkill_boot loaded,activeSigkillQueuedDying_boot loaded⟩

theorem MachineMasks.masks_step_network {s u : KernelState} {id event es}
    (prior : NoTaskBlocksSigkill s ∧ ActiveSigkillQueuedDying s)
    (step : Engine.step P s (.network id event) = .next u es) :
    NoTaskBlocksSigkill u ∧ ActiveSigkillQueuedDying u :=
  ⟨noTaskBlocksSigkill_environment prior.1 step (.inl ⟨_,_,rfl⟩),
    activeSigkillQueuedDying_environment prior.2 step (.inl ⟨_,_,rfl⟩)⟩

theorem MachineMasks.masks_step_reapExternal {s u : KernelState} {pid es}
    (prior : NoTaskBlocksSigkill s ∧ ActiveSigkillQueuedDying s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    NoTaskBlocksSigkill u ∧ ActiveSigkillQueuedDying u :=
  ⟨noTaskBlocksSigkill_environment prior.1 step (.inr (.inr ⟨_,rfl⟩)),
    activeSigkillQueuedDying_environment prior.2 step (.inr (.inr ⟨_,rfl⟩))⟩
namespace MaskWriters
open LinuxUser.Syscalls

end MaskWriters

namespace MaskWriters
open LinuxUser.Syscalls

end MaskWriters

theorem masks_quiet_schedule {s u tid es}
    (prior : NoTaskBlocksSigkill s ∧ ActiveSigkillQueuedDying s) (quiet : (s.external.task? tid).all (fun t => !t.signalPending))
    (ready : ScheduleReady s tid) (step : Engine.step P s (.schedule tid) = .next u es) :
    NoTaskBlocksSigkill u ∧ ActiveSigkillQueuedDying u :=
  ⟨noTaskBlocksSigkill_quiet_schedule prior.1 quiet ready step,
    activeSigkillQueuedDying_quiet_schedule prior.2 quiet ready step⟩

theorem masks_pause_resume {s u : KernelState} {tid task entry answers es}
    (prior : NoTaskBlocksSigkill s ∧ ActiveSigkillQueuedDying s) (noKvm : NoKvm s.external)
    (found : s.external.task? tid = some task) (phase : task.phase = .blocked entry .pause)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    NoTaskBlocksSigkill u ∧ ActiveSigkillQueuedDying u :=
  ⟨noTaskBlocksSigkill_pause_resume prior.1 noKvm found phase step,
    activeSigkillQueuedDying_pause_resume prior.2 noKvm found phase step⟩


theorem beginThread_blocked_mask (k : KernelData) (tid q : Tid) (task : Task) (st : ExitStatus) (entered : Bool) :
    ((Exit.beginThread k tid task st entered).task? q).map Task.blockedSignals =
      (k.task? q).map Task.blockedSignals := by
  unfold Exit.beginThread
  simp only [Id.run]
  split
  · rfl
  · try dsimp only
    have changed (mid : KernelData) (work : Task.ExitWork) :
        ((mid.modifyTask tid (fun t => Rseq.clear {t with phase := .exiting work, pendingSignals := []})).task? q).map
          Task.blockedSignals = (mid.task? q).map Task.blockedSignals := by
      rw [LinuxUserProofs.task?_modifyTask]
      split
      · subst q; cases mid.task? tid <;> rfl
      · rfl
    repeat' split
    all_goals exact (changed _ _).trans (retarget_blocked_mask k tid q task _)

theorem groupExit_blocked_mask (k : KernelData) (pid : ProcessId) (proc : Process) (status : ExitStatus)
    (members : List (Tid × Task)) (q : Tid) :
    ((startGroupExitMembers k pid proc status members).task? q).map Task.blockedSignals =
      (k.task? q).map Task.blockedSignals := by
  let requested := proc.groupExit.getD status
  have fold (xs : List (Tid × Task)) (u : KernelData) :
      (((xs.foldl (fun v (id,t) => Exit.beginThread v id t requested false) u).task? q).map Task.blockedSignals)
        = (u.task? q).map Task.blockedSignals := by
    induction xs generalizing u with
    | nil => rfl
    | cons x xs ih => exact (ih _).trans (beginThread_blocked_mask u x.1 q x.2 requested false)
  exact fold members _

theorem noTaskBlocksSigkill_groupExit {s : KernelState} (pid : ProcessId) (proc : Process) (status : ExitStatus)
    (members : List (Tid × Task)) (prior : NoTaskBlocksSigkill s) :
    NoTaskBlocksSigkill {s with external := startGroupExitMembers s.external pid proc status members} := by
  intro q t found
  have same := groupExit_blocked_mask s.external pid proc status members q
  change (startGroupExitMembers s.external pid proc status members).task? q = some t at found
  cases old : s.external.task? q with
  | none => simp [old,found] at same
  | some task =>
    have eq : t.blockedSignals = task.blockedSignals := by simpa [old,found] using same
    rw [eq]; exact prior _ _ old

theorem masks_fork_of_tables {s u : KernelState} (child : Tid) (parent : Task)
    (prior : NoTaskBlocksSigkill s ∧ ActiveSigkillQueuedDying s)
    (parentFound : ∃ owner, s.external.task? owner = some parent)
    (created : ∀ task, u.external.task? child = some task →
      task.pendingSignals = [] ∧ task.blockedSignals = parent.blockedSignals)
    (group : ∀ proc, u.external.process? child.toProcessId = some proc → proc.sharedPending = [])
    (others : ∀ q, child ≠ q → u.external.task? q = s.external.task? q)
    (groups : ∀ q : Tid, child ≠ q → u.external.process? q.toProcessId = s.external.process? q.toProcessId) :
    NoTaskBlocksSigkill u ∧ ActiveSigkillQueuedDying u := by
  constructor
  · intro q task found
    by_cases same : child = q
    · subst q
      obtain ⟨owner,atOwner⟩ := parentFound
      rw [(created task found).2]
      exact prior.1 _ _ atOwner
    · exact prior.1 q task ((others q same).symm.trans found)
  · intro q task proc found present active undecided info queued num
    by_cases same : child = q
    · subst q
      simp [(created task found).1,group proc present] at queued
    · have old := (groups q same).symm.trans present
      let killed := fun (st : ExitStatus) => match st with
        | .killed sig _ => sig == Signal.SIGKILL
        | _ => false
      change ((u.external.process? q.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
        (u.external.task? q).any (fun t => t.exitWork.any (fun w => killed w.status))) = true
      rw [groups q same,others q same]
      exact prior.2 q task proc ((others q same).symm.trans found) old active undecided info queued num

end ProvableZdr.Gate.Proof
