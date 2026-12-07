import ProvableZdr.Gate.Contracts.CallSetup.WrapperPrelude
import ProvableZdr.Gate.Contracts.CallSetup.ExternalReap

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Network delivery, a timer trigger and external reaping each preserve
the captured parent context and every saved word, even with a child present. -/
theorem wrapper_peer_of_external {s u d es} (step : Engine.step P s d = .next u es)
    (external : (∃ id a, d = .network id a) ∨ (∃ file answers, d = .trigger file answers) ∨
      (∃ pid, d = .reapExternal pid)) (f : CallFrame) : WrapperPeer f ⟨s,d,u,es⟩ := by
  intro _
  change Control.scrubContext u = Control.scrubContext s ∧ (SlotSaved s f → SlotSaved u f)
  rcases external with ⟨id,a,rfl⟩ | ⟨file,answers,rfl⟩ | ⟨pid,rfl⟩
  · have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    have ctx := congrArg Control.scrubContext view
    change Control.scrubContext u = Control.scrubContext s at ctx
    refine ⟨ctx,fun saved j hj => ?_⟩
    have byte := congrArg (fun st : KernelState => Control.gateByte st (f.slot + BitVec.ofNat 64 j).toNat) view
    exact byte.trans (saved j hj)
  · rcases VM.engine_trigger_every P s file answers with fail | ⟨_,_,_,_,_,_,_,actual,_⟩
    · rw [fail] at step; contradiction
    · cases (Step.Result.next.inj (step.symm.trans actual)).1
      exact ⟨rfl,fun old => old⟩
  · obtain ⟨ctx,bytes⟩ := external_reap_frame step
    exact ⟨ctx,fun saved j hj => (bytes _).trans (saved j hj)⟩

end ProvableZdr.Gate.Proof.CallSetup
