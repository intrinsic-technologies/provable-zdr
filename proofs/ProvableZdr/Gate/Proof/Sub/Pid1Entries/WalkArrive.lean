import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkDef

/-! # The read-section walk: what it delivers

`WalkGoal` (`Parts.lean`) from the forward invariant `Walk` (`WalkDef.lean`) at every reached
state: the arrivals at the LOAD and WEIGHTS entries are the invariant's clauses at PID 1's live
context there, and the facts at a pending wire read are its clause for the saved entry. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Contracts.Wire

/-- The clause at the selected state's own context. -/
theorem Walk.live {h : List Edge} {s : KernelState} (walk : Walk h s)
    (active : Control.selected s) : Vis s.RIP.toNat h s (Machine.ThreadContext.capture s) :=
  walk.visible _ (Control.activeContext active.1 active.2)

/-- `ArrivalAt` on the live context is `Arrival`. -/
theorem ArrivalAt.live {tag state : UInt8} {h : List Edge} {s : KernelState}
    (at_ : ArrivalAt tag state h s (Machine.ThreadContext.capture s)) : Arrival tag state h s := by
  obtain ⟨h0, s0, w0, body, since, ok, fed, bytes, len, st⟩ := at_
  exact ⟨h0, s0, w0, body, since, ok, fed.1, bytes, len, st⟩

/-- A LOAD frame arrives at `0x400fb8` in state 1. -/
theorem loadArrival_of_walk (walk : ∀ {h s w}, Invariant installed h s w → Walk h s) :
    LoadArrival := by
  intro h s w inv active pc
  have vis := (walk inv).live active
  have at_ : s.RIP.toNat = 0x400fb8 := by rw [pc]; rfl
  rw [at_] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400fb8 = some .load from by decide] at vis
  exact vis.1.live

/-- A WEIGHTS frame arrives at `0x400da8` in state 2. -/
theorem weightsArrival_of_walk (walk : ∀ {h s w}, Invariant installed h s w → Walk h s) :
    WeightsArrival := by
  intro h s w inv active pc
  have vis := (walk inv).live active
  have at_ : s.RIP.toNat = 0x400da8 := by rw [pc]; rfl
  rw [at_] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400da8 = some .weights from by decide] at vis
  exact vis.1.live

/-- The facts at a pending wire read. -/
theorem pendingRead_of_walk (walk : ∀ {h s w}, Invariant installed h s w → Walk h s) :
    PendingRead :=
  fun inv found carries => (walk inv).carried _ _ found carries

/-- The walk's three deliveries, from the forward invariant at every reached state. -/
theorem walkGoal_of_walk
    (walk : IdleFrame → ReadEdge → ∀ {h s w}, Invariant installed h s w → Walk h s) : WalkGoal :=
  fun idle read => ⟨loadArrival_of_walk (walk idle read), weightsArrival_of_walk (walk idle read),
    pendingRead_of_walk (walk idle read)⟩

end ProvableZdr.Gate.Proof.Pid1Entries
