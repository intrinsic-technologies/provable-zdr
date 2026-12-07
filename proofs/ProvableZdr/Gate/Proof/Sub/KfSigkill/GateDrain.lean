import ProvableZdr.Gate.Proof.Machine.Extra.ChildSignal
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigStep

/-! # Delivery on the return to user mode drains the deliverable signals

`Engine.deliverSignals` runs the scan with fuel equal to the private and shared queue lengths, and
each pass removes one entry (`Files.dequeueSignal`). With default and ignored dispositions
(`Files.DeliveryReady`) a pass drops the signal, or ends the group (a child stages its own exit,
`ChildTrack.fatal_child`). So a returning child that keeps running has no private deliverable
signal and a clear shared-signal wake: `signalPending = false`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.ChildTrack

/-- Queue entries a task can still be handed. -/
def queued (k : KernelData) (t : Task) : Nat := t.pendingSignals.length + (k.sharedPending t).length

/-- No candidate means no unblocked entry. -/
theorem nextSignal_none {task : Task} {queue : List Signal.Info} (none_ : task.nextSignal? queue = none) :
    task.unblockedSignals queue = [] := by
  let choose := fun (best : Option Signal.Info) (i : Signal.Info) => match best with
    | some lowest => if i.number < lowest.number then some i else some lowest
    | none => some i
  have scan (xs : List Signal.Info) (b : Signal.Info) : xs.foldl choose (some b) ≠ none := by
    induction xs generalizing b with
    | nil => exact Option.some_ne_none b
    | cons i tail ih =>
      by_cases lt : i.number < b.number
      · have step : choose (some b) i = some i := by simp only [choose, if_pos lt]
        simp only [List.foldl_cons, step]
        exact ih i
      · have step : choose (some b) i = some b := by simp only [choose, if_neg lt]
        simp only [List.foldl_cons, step]
        exact ih b
  have pick (ys : List Signal.Info) (h : ys.foldl choose none = none) : ys = [] := by
    cases ys with
    | nil => rfl
    | cons y ys => exact absurd h (scan ys y)
  unfold Task.nextSignal? at none_
  dsimp only at none_
  have empty := pick _ none_
  split at empty
  · exact empty
  · rename_i nonempty
    simp [empty] at nonempty

/-- A dequeue removes one entry from the task's queues and keeps its group and phase. -/
theorem dequeue_queued {k : KernelData} {tid : Tid} {t : Task} {info : Signal.Info}
    (found : k.task? tid = some t)
    (origin : info ∈ t.pendingSignals ∨ ∃ p, k.process? t.process = some p ∧ info ∈ p.sharedPending) :
    ∃ t', (Files.dequeueSignal k tid t info).task? tid = some t' ∧ t'.process = t.process ∧
      t'.phase = t.phase ∧ t'.rseqNotify = t.rseqNotify ∧ t'.space = t.space ∧ t'.rseq = t.rseq ∧
      queued (Files.dequeueSignal k tid t info) t' + 1 ≤ queued k t := by
  unfold Files.dequeueSignal
  split
  · rename_i has
    have mem : info ∈ t.pendingSignals := List.contains_iff_mem.mp has
    let t0 : Task := {t with pendingSignals := t.pendingSignals.erase info}
    let k0 := k.setTask tid t0
    have at0 : k0.task? tid = some t0 := by simp only [k0, task?_setTask, if_pos]
    refine ⟨{t0 with sharedSignalWake := !(t0.unblockedSignals (k0.sharedPending t0)).isEmpty},
      by rw [task?_modifyTask, if_pos rfl, at0]; rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    unfold queued
    show t0.pendingSignals.length + (k.sharedPending t).length + 1 ≤
      t.pendingSignals.length + (k.sharedPending t).length
    simp only [t0]
    rw [List.length_erase_of_mem mem]
    have pos : 0 < t.pendingSignals.length := List.length_pos_of_mem mem
    omega
  · rename_i hasNot
    have notMem : info ∉ t.pendingSignals := fun mem => hasNot (List.contains_iff_mem.mpr mem)
    obtain ⟨p, group, mem⟩ := origin.resolve_left notMem
    let k0 := k.modifyProcess t.process fun p => {p with sharedPending := p.sharedPending.erase info}
    have at0 : k0.task? tid = some t := found
    refine ⟨{t with sharedSignalWake := !(t.unblockedSignals (k0.sharedPending t)).isEmpty},
      by rw [task?_modifyTask, if_pos rfl, at0]; rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    unfold queued
    show t.pendingSignals.length + (k0.sharedPending t).length + 1 ≤
      t.pendingSignals.length + (k.sharedPending t).length
    have shared0 : k0.sharedPending t = p.sharedPending.erase info := by
      unfold KernelData.sharedPending
      rw [SigStep.process?_modifyProcess', if_pos rfl, group]
      rfl
    have shared1 : k.sharedPending t = p.sharedPending := by
      unfold KernelData.sharedPending
      rw [group]
      rfl
    rw [shared0, shared1, List.length_erase_of_mem mem]
    have pos : 0 < p.sharedPending.length := List.length_pos_of_mem mem
    omega

private theorem quiet_of {t : Task} (wake : t.sharedSignalWake = false) (calm : t.unblockedSignals = []) :
    t.signalPending = false := by
  simp [Task.signalPending, wake, calm]

/-- A dequeue keeps the selected task, the address spaces and every committed group exit. -/
theorem dequeue_frame {k : KernelData} {tid : Tid} {t : Task} (info : Signal.Info) :
    (Files.dequeueSignal k tid t info).current = k.current ∧
    (Files.dequeueSignal k tid t info).spaces = k.spaces ∧
    ∀ pid, ((Files.dequeueSignal k tid t info).process? pid).map Process.groupExit =
      (k.process? pid).map Process.groupExit := by
  unfold Files.dequeueSignal
  split
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  · refine ⟨rfl, rfl, fun pid => ?_⟩
    show ((k.modifyProcess t.process _).process? pid).map Process.groupExit = _
    rw [SigStep.process?_modifyProcess']
    split
    · rename_i same
      subst same
      cases k.process? t.process <;> rfl
    · rfl

/-- What delivery on the return to user mode leaves of task `tid`, found as `task` before it:
nothing is selected (a fatal default action staged the group's exit), or the selected task, the
address spaces and the committed group exits are kept and `tid` has nothing pending. -/
def Delivered (k u : KernelData) (tid : Tid) (task : Task) : Prop :=
  u.current = none ∨
    (u.current = k.current ∧ u.spaces = k.spaces ∧
      (∀ pid, (u.process? pid).map Process.groupExit = (k.process? pid).map Process.groupExit) ∧
      ∃ t, u.task? tid = some t ∧ t.signalPending = false ∧ t.phase = task.phase ∧
        t.space = task.space ∧ t.process = task.process ∧ t.rseq = task.rseq)

private theorem finish_live {s u : KernelState} {tid : Tid} {task : Task} {es out intr}
    (found : s.external.task? tid = some task) (calm : task.unblockedSignals = [])
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? tid).any (·.sharedSignalWake) then
        s.external.modifyTask tid (fun t => {t with sharedSignalWake := false}) else s.external}
      es intr = .next u out) :
    Delivered s.external u.external tid task := by
  rw [Files.finish_signal_eq] at ran
  have ext : u.external = (if (s.external.task? tid).any (·.sharedSignalWake) then
      s.external.modifyTask tid (fun t => {t with sharedSignalWake := false}) else s.external) := by
    split at ran <;> cases ran <;> rfl
  rw [ext]
  refine .inr ?_
  simp only [found, Option.any_some]
  split
  · exact ⟨rfl, rfl, fun _ => rfl, {task with sharedSignalWake := false},
      by rw [task?_modifyTask, if_pos rfl, found]; rfl, quiet_of rfl calm, rfl, rfl, rfl, rfl⟩
  · rename_i noWake
    exact ⟨rfl, rfl, fun _ => rfl, task, found, quiet_of (by simpa using noWake) calm, rfl, rfl, rfl, rfl⟩

/-- The scan with enough fuel for every queued entry, without the leader and refresh facts. -/
theorem scan_live (fuel : Nat) {s u : KernelState} {tid : Tid} {task : Task} {es out intr}
    (ready : Files.DeliveryReady s.external) (found : s.external.task? tid = some task)
    (count : queued s.external task ≤ fuel)
    (ran : Engine.deliverSignalsUpTo P fuel s tid es intr = .next u out) :
    Delivered s.external u.external tid task := by
  induction fuel generalizing s task with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    have empty : task.pendingSignals = [] := by
      unfold queued at count
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact finish_live found (by simp [Task.unblockedSignals, empty]) ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran
    · rename_i absent
      rw [found] at absent
      cases absent
    rename_i active atTask
    cases Option.some.inj (found.symm.trans atTask)
    split at ran
    · rename_i none_
      have privateNone : task.nextSignal? = none := by
        cases h : task.nextSignal? with
        | none => rfl
        | some x => rw [h] at none_; cases none_
      exact finish_live found (nextSignal_none privateNone) ran
    rename_i info picked
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external tid task info
    have next := (Files.dequeue_signal_frame (info := info) ready found).2
    obtain ⟨t, hit, group, phase, _, space, rseq, fewer⟩ :=
      dequeue_queued (k := s.external) found (delivery_queue_origin s.external task picked)
    obtain ⟨cur, spaces, groups⟩ := dequeue_frame (k := s.external) (tid := tid) (t := task) info
    have lift (d : Delivered k u.external tid t) : Delivered s.external u.external tid task := by
      rcases d with none | ⟨c, sp, g, t', at', q, ph, spc, pr, rs⟩
      · exact .inl none
      · exact .inr ⟨c.trans cur, sp.trans spaces, fun pid => (g pid).trans (groups pid), t', at', q,
          ph.trans phase, spc.trans space, pr.trans group, rs.trans rseq⟩
    have fewer' : queued k t + 1 ≤ queued s.external task := fewer
    have retry (run : Engine.deliverSignalsUpTo P fuel {s with external := k} tid es intr = .next u out) :
        Delivered s.external u.external tid task :=
      lift (ih (s := {s with external := k}) next hit (show queued k t ≤ fuel by omega) run)
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have dfl : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with dfl | ign
        · exact dfl
        · simp [Signal.Action.ignores, ign] at notIgnored
      simp only [dfl, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
        Step.Result.next u out at ran
      split at ran
      · exact retry ran
      · cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        obtain ⟨_, _, _, done_⟩ := KernelFrame.fatal_group (s := {s with external := k}) next ran
        exact .inl (by rw [done_]; rfl)

/-- `deliverSignals` of a task with no rseq registration. -/
theorem deliverSignals_live {s u : KernelState} {tid : Tid} {task : Task} {es out intr}
    (ready : Files.DeliveryReady s.external) (found : s.external.task? tid = some task)
    (unregistered : task.rseq = none)
    (ran : Engine.deliverSignals P s tid es intr = .next u out) :
    Delivered s.external u.external tid task := by
  have back {v : KernelState} {events} (d : Delivered s.external v.external tid task)
      (ret : Rseq.onUserReturn tid (.next v events) = .next u out) :
      Delivered s.external u.external tid task := by
    rcases d with none | ⟨c, sp, g, t, at_, q, ph, spc, pr, rs⟩
    · have same : u.external = v.external := by
        simp only [Rseq.onUserReturn, Rseq.refreshIfNotified, none] at ret
        cases ret
        rfl
      exact .inl (same ▸ none)
    · rcases Files.unregistered_user_return at_ (rs.trans unregistered) ret with same | cleared
      · exact .inr (same ▸ ⟨c, sp, g, t, at_, q, ph, spc, pr, rs⟩)
      · refine .inr ⟨?_, ?_, fun pid => ?_, Rseq.clear t, ?_, q, ph, spc, pr, ?_⟩
        · rw [cleared]; exact c
        · rw [cleared]; exact sp
        · rw [cleared]; exact g pid
        · rw [cleared, task?_modifyTask, if_pos rfl, at_]; rfl
        · exact unregistered.symm
  unfold Engine.deliverSignals at ran
  simp only [found] at ran
  split at ran
  · generalize outcome : Engine.deliverSignalsUpTo P _ s tid es intr _ = result at ran
    cases result with
    | next v events => exact back (scan_live _ ready found (Nat.le_refl _) outcome) ran
    | _ => cases ran
  · rename_i quiet
    rw [Files.finish_signal_eq] at ran
    have here : Delivered s.external s.external tid task :=
      .inr ⟨rfl, rfl, fun _ => rfl, task, found, by simpa using quiet, rfl, rfl, rfl, rfl⟩
    split at ran
    · exact back (v := Engine.settleInterrupted s _ _ none) here ran
    · exact back here ran

end ProvableZdr.Gate.Proof.KfSigkill
