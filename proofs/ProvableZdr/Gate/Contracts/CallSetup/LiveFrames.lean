import ProvableZdr.Gate.Contracts.CallSetup.LivePush
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- Current PID-1 observations for all outstanding calls, including callers
below the active frame and the outer caller across the record_phase pivot. -/
def LiveFrames (h : List Edge) (s : KernelState) : Prop :=
  ∀ f ∈ callStack h, SlotSaved s f

theorem LiveFrames.boot (s : KernelState) : LiveFrames [] s := by simp [LiveFrames, callStack]

/-- Only the top frame needs initialization on a push. A pop needs the
surviving callers, and a stack retirement discards the previous frames. -/
theorem liveFrames_snoc {h e} :
    LiveFrames (h ++ [e]) e.after ↔
      match stackChange e with
      | .push f => SlotSaved e.after f ∧ ∀ g ∈ callStack h, SlotSaved e.after g
      | .pop => ∀ g ∈ (callStack h).tail, SlotSaved e.after g
      | .retire => True
      | .keep => ∀ g ∈ callStack h, SlotSaved e.after g := by
  unfold LiveFrames
  rw [callStack_snoc]
  cases stackChange e <;> simp [adjustStack]

/-- Every network decision preserves the whole live stack, including while
PID 1 is parked, and preserves its current or parked CPU context. -/
theorem LiveFrames.network {h s u id event es} (old : LiveFrames h s)
    (step : Engine.step P s (.network id event) = .next u es) :
    LiveFrames (h ++ [⟨s,.network id event,u,es⟩]) u ∧
      Control.scrubContext u = Control.scrubContext s := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  have ctx := congrArg Control.scrubContext view
  refine ⟨?_,ctx⟩
  unfold LiveFrames
  rw [callStack_snoc]
  change ∀ f ∈ callStack h, SlotSaved u f
  intro f member j hj
  have byte := congrArg (fun x => Control.gateByte x (f.slot + BitVec.ofNat 64 j).toNat) view
  have same : Control.gateByte u _ = Control.gateByte s _ := byte
  exact same.trans (old f member j hj)

end ProvableZdr.Gate.Proof.CallSetup
