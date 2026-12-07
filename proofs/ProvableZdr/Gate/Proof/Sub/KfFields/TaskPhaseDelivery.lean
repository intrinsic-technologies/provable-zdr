import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseGroup
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSignal

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Files Extra.ChildTrack Sub.ChildExecPath

private theorem frame {k u} (f : ReturnFrame k u) (old : Rows k.current k) : Rows u.current u := by
  rw [f.current]
  intro q t found
  obtain ⟨b, hit, kept⟩ := Option.map_eq_some_iff.mp ((f.rows q).symm.trans (by rw [found]; rfl))
  have same : b.phase = t.phase := congrArg ReturnTask.phase kept
  exact same ▸ old q b hit

private theorem finish_wake {s u : KernelState} {t es out intr} (old : Rows s.external.current s.external)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es intr = .next u out) : Rows u.external.current u.external := by
  split at ran <;> rw [finish_external ran]
  · exact frame (.modifyTask _ _ _ (fun _ => rfl)) old
  · exact old

/-- A fatal scan targets the delivering task's own process. Keep that
connection when consuming the raw kill result, which clears current. -/
private theorem scan {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external) (sel : s.external.current = some t)
    (old : Rows s.external.current s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) :
    Rows u.external.current u.external := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake old ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake old ran
    rename_i task row
    split at ran <;> try exact finish_wake old ran
    rename_i info signal
    split at ran <;> try contradiction
    rename_i proc group
    let k := dequeueSignal s.external t task info
    have ready' := (dequeue_signal_frame (info := info) ready row).2
    have kept := ReturnFrame.dequeue row info
    have selected : k.current = some t := kept.current.trans sel
    have rows : Rows k.current k := frame kept old
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth = .next u out) :=
      ih ready' selected rows later
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ group _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores, ignored] at notIgnored
      simp only [isDefault, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      split at ran
      · exact retry ran
      · cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        obtain ⟨g, _, _, endAt⟩ := fatal_group (s := {s with external := k}) ready' ran
        obtain ⟨a, hit, same⟩ := kept.row row
        have owner : a.process = task.process := congrArg ReturnTask.process same
        rw [endAt, ← owner]
        exact fatal (Rows.peers (selected ▸ rows)) hit _

private theorem refresh {v u : KernelState} {t events out} (old : Rows v.external.current v.external)
    (ran : Rseq.onUserReturn t (.next v events) = .next u out) : Rows u.external.current u.external := by
  simp only [Rseq.onUserReturn] at ran
  cases check : Rseq.refreshIfNotified v.external t with
  | error stop => rw [check] at ran; cases stop <;> contradiction
  | ok after_ =>
    rw [check] at ran
    cases ran
    unfold Rseq.refreshIfNotified at check
    split at check
    · apply Files.refresh_relation (fun k u => Rows k.current k → Rows u.current u)
        (fun _ => id) (fun a b => b ∘ a) _ _ _ check old
      · intro k u addr bs copied rows
        cases Procs.MemoryFrame.of_stores (.copy copied)
        exact rows
      · intro k id rows
        exact rows.phaseFrame (.modify k id _ (fun _ _ => rfl))
      · intro k id rows
        exact rows.phaseFrame (.modify k id _ (fun _ _ => rfl))
    · cases check; exact old

theorem delivery {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external) (sel : s.external.current = some t)
    (old : Rows s.external.current s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) :
    Rows u.external.current u.external := by
  unfold Engine.deliverSignals at ran
  have finish (res : Step.Result) (done_ : Rseq.onUserReturn t res = .next u out)
      (before : ∀ v events, res = .next v events → Rows v.external.current v.external) :
      Rows u.external.current u.external := by
    cases res with
    | next v events => exact refresh (before v events rfl) done_
    | _ => cases done_
  apply finish _ ran
  intro v events body
  split at body
  · split at body
    · exact scan _ ready sel old body
    · rw [finish_external body]; exact old
  · rw [finish_external body]; exact old

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
