import ProvableZdr.Gate.Proof.Machine.Extra.DeliveryDebug
import ProvableZdr.Gate.Proof.Machine.Extra.RunResources
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule

/-! Saved contexts, blocked waits and signal queues through a scheduler's
default delivery scan and the return-to-user refresh. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs SavedDebug

structure ScheduleState (base k : KernelData) : Prop where
  resources : Resources base k
  saved : SavedDebug.saved k

namespace ScheduleState

theorem current {b k} (old : ScheduleState b k) (cur) : ScheduleState b {k with current := cur} :=
  ⟨old.resources.tables rfl rfl rfl rfl rfl rfl, saved_tables old.saved rfl⟩

private theorem wake {b k} (old : ScheduleState b k) (tid : Tid) (f : Task → Bool) :
    ScheduleState b (k.modifyTask tid fun t => {t with sharedSignalWake := f t}) :=
  ⟨old.resources.modify _ _ (fun _ r => ⟨r.held, r.robust, r.store, r.start, r.blocked⟩)
    (fun _ => rfl) (fun _ _ mem => mem), saved_modify old.saved _ _ (fun _ h => h)⟩

theorem park {b k tid t} {s : KernelState} (old : ScheduleState b k) (found : k.task? tid = some t)
    (clear : Machine.debugPending s = false) :
    ScheduleState b (k.setTask tid {Rseq.scheduleRefresh t with phase := .parked (Machine.ThreadContext.capture s)}) := by
  refine ⟨old.resources.set tid found ?_ rfl (fun _ mem => mem), saved_set old.saved _ _ clear⟩
  refine ⟨?_, (old.resources.rows _ _ found).robust, ?_, ?_, ?_⟩ <;> intros <;>
    first | contradiction | (intro eq; cases eq)

theorem install {b k tid t} (old : ScheduleState b k) (found : k.task? tid = some t) :
    ScheduleState b (k.setTask tid {t with phase := .user}) :=
  ⟨old.resources.set tid found ((old.resources.rows _ _ found).active _ (.inl rfl)) rfl (fun _ mem => mem),
    saved_set old.saved _ _ True.intro⟩

theorem fatal {b s u pid status es out} (old : ScheduleState b s.external)
    (ready : Files.DeliveryReady s.external)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    ScheduleState b u.external ∧ u.external.current = none := by
  obtain ⟨proc, _, _, eq⟩ := KernelFrame.fatal_group ready step
  rw [eq]
  exact ⟨⟨old.resources.groupExit _ _ _, group_saved _ _ _ _ _ old.saved⟩, rfl⟩

theorem scan {b k u} (old : ScheduleState b k) (edit : KernelFrame.Scan k u) : ScheduleState b u := by
  induction edit with
  | refl => exact old
  | clearWake => exact old.wake _ _
  | @dequeue k id t _ row info =>
    unfold Files.dequeueSignal
    split
    · apply wake
      have good := old.resources.rows id t row
      exact ⟨old.resources.set id row ⟨good.held, good.robust, good.store, good.start, good.blocked⟩ rfl List.erase_subset,
        saved_set old.saved _ _ (old.saved id t row)⟩
    · apply wake
      exact ⟨old.resources.group _ _ (fun _ => List.erase_subset), saved_tables old.saved rfl⟩
  | fatal ready ran => exact (old.fatal ready ran).1
  | trans _ _ a c => exact c (a old)

theorem delivery {b s u t es out intr} (old : ScheduleState b s.external)
    (ready : Files.DeliveryReady s.external) (inactive : ∀ task, s.external.task? t = some task → task.rseq = none)
    (edge : Engine.deliverSignals P s t es intr = .next u out) : ScheduleState b u.external := by
  obtain ⟨v, events, scan, ret⟩ := KernelFrame.delivery_end ready edge
  have after := old.scan scan
  cases row : v.external.task? t with
  | some task =>
    rcases Files.unregistered_user_return row (scan.unregistered t inactive task row) ret with eq | eq
    · rw [eq]; exact after
    · rw [eq]
      exact ⟨after.resources.modify _ _ (fun _ r => ⟨r.held,r.robust,r.store,r.start,r.blocked⟩)
        (fun _ => rfl) (fun _ _ mem => mem), saved_modify after.saved _ _ (fun _ h => h)⟩
  | none =>
    simp [Rseq.onUserReturn, Rseq.refreshIfNotified, row] at ret
    obtain ⟨rfl, _⟩ := ret
    exact after

end ScheduleState
end ProvableZdr.Gate.Proof.Extra.KernelStop
