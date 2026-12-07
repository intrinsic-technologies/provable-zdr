import ProvableZdr.Gate.Contracts.Boot.EmissionSources
import ProvableZdr.Gate.Contracts.Boot.EmissionMonitor
import ProvableZdr.Gate.Contracts.Wire.SocketRoute

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private def LiveWhenConnected (h : SocketHistory) : Prop :=
  h.valid = true → h.connected = true → h.live.isSome = true

local macro "acquire" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Contracts.Wire.SocketRoute `ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquire))
local macro "emitOp" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Contracts.Wire.SocketRoute `ProvableZdr.Gate.Contracts.Wire.SocketRoute.emit))
expose_eqn ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquire as boot_acquire_eq
expose_eqn ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.emit as boot_emit_eq

private theorem acquire_live (m : Model) (h : SocketHistory) (e : Edge) (old : LiveWhenConnected h) :
    LiveWhenConnected (acquire m h e) := by
  unfold LiveWhenConnected at *
  rw [boot_acquire_eq]
  simp only [Id.run,bind,pure]
  repeat' split
  all_goals simp_all [Bool.and_eq_true]
  all_goals
    intro valid _ _ _ _ absent _
    cases connected : h.connected with
    | false => rfl
    | true =>
      have present := old valid connected
      simp [absent] at present

private theorem emit_live (e : Edge) (h : SocketHistory) (op : SocketOp) (old : LiveWhenConnected h) :
    LiveWhenConnected (emitOp e h op) := by
  unfold LiveWhenConnected at *
  rw [boot_emit_eq]
  cases op <;> simp only [Id.run,bind,pure]
  all_goals repeat' split
  all_goals simp_all [Bool.and_eq_true]
  all_goals grind

/-- A valid recorded connection always has a live socket ID. In particular,
the absent socket ID of a regular file cannot match a heartbeat descriptor. -/
theorem connected_has_live (m : Model) (h : List Edge) : LiveWhenConnected (socketHistory m (history h)) := by
  suffices all : ∀ xs : List Edge, LiveWhenConnected (socketHistory m (history xs.reverse)) by
    simpa using all h.reverse
  intro xs
  induction xs with
  | nil => simp [LiveWhenConnected,socketHistory,history]
  | cons e xs ih =>
    rw [List.reverse_cons]
    rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append)]
    apply List.foldlRecOn (motive := LiveWhenConnected) _ _ (acquire_live m _ _ ih)
    exact fun u prior op _ => emit_live e u op prior

end ProvableZdr.Gate.Proof.Boot
