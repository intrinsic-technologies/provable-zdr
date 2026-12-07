import ProvableZdr.Gate.Proof.Machine.KernelFrame.Switch

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Scheduling any task can save a context, deliver pending signals or
queue group-exit work. With a live global init and default or ignored
signal dispositions, it preserves the launch file metadata and sockets. -/
theorem schedule_default_frame {s u : KernelState} {tid es} (ready : DeliveryReady s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : CopyFrame s.external u.external := by
  have h := KernelFrame.switch_end step
  generalize endEq : u.external = last at h ⊢
  cases h with
  | switched h => exact h.resources
  | delivered h ran => exact h.resources.trans (default_delivery_frame (h.ready ready) ran)
  | killed h ran sel =>
    have safe := h.ready ready
    have exit_ := fatal_delivery_frame safe.root (Option.map_eq_some_iff.mp safe.init) ran
    exact (h.resources.trans exit_).trans
      ⟨rfl,rfl,fun b => ⟨b.tree,b.cwd,b.opened,b.spaces,b.execs⟩⟩

end ProvableZdr.Gate.Proof.Files
