import ProvableZdr.Gate.Proof.Machine.KernelFrame.Bytes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Start
import ProvableZdr.Gate.Proof.Machine.StartFields

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A child starting without a child-TID store leaves every PID-1 byte in place,
including through the subsequent default signal delivery. -/
theorem start_zero_gateByte {s u : KernelState} {ctx : Machine.ThreadContext} {tid answers r es}
    (mi : MachineInv s) (current : s.external.current = some tid)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start 0) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es)
    (addr : Nat) : Control.gateByte u addr = Control.gateByte s addr := by
  have exactKernel := start_zero current ran
  let v : KernelState := {ctx.installUser s with external := r.kernel.modifyTask tid fun t => {t with phase := .user}}
  have old := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have ready := ((Walk.run_action (Walk.cloneStart 0) ran).started tid).2 old
  have store : Stored v.external u.external := delivery_storage ready (by
    intro t hit
    change (r.kernel.modifyTask tid _).task? tid = some t at hit
    rw [task?_modifyTask, ite_eq_left rfl] at hit
    obtain ⟨b, source, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact mi.childCalls.rseq tid b (exactKernel ▸ source)) done_
  calc
    Control.gateByte u addr = Control.gateByte v addr :=
      store.gateByte (ScheduleRows.delivery ready done_) (ChildKept.default_delivery ready done_) addr
    _ = Control.gateByte s addr := by
      apply gateByte_of_view _ (by change r.kernel.spaces = _; rw [exactKernel])
        (by change r.kernel.backing = _; rw [exactKernel]) addr
      change ((r.kernel.modifyTask tid _).task? pid1).map Task.space = _
      rw [exactKernel, task?_modifyTask]
      split
      · rename_i same
        simp only [same, Option.map_map, Function.comp_def]
      · rfl

end ProvableZdr.Gate.Proof.KernelFrame
