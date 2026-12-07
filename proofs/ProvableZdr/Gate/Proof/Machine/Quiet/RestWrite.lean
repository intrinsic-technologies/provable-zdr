import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedWriteReturn
import ProvableZdr.Gate.Contracts.Reply.Classified

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Wire

/-- A quiet session write either waits for credit or returns a short result.
Both handler proofs retain the source cursor. Every other classified write
emits a stream packet on this edge. -/
theorem write_effect_of_outcome {h s w d u es c pre issued old ch f next b j}
    (inv : Invariant installed h s w)
    (p : PendingSend installed h ⟨s,d,u,es⟩ c w pre issued old ch f next b j)
    (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (outcome : WriteOutcome h pre issued ⟨s,d,u,es⟩ c ch f) : Effect installed h w ⟨s,d,u,es⟩ w := by
  let e : Edge := ⟨s,d,u,es⟩
  have noPacket {bs} (packet : e.events = [.socketOutput ch.socket (.stream bs)]) : False := by
    have empty := quiet.1
    change es = _ at packet
    rw [packet] at empty
    cases empty
  obtain ⟨issue,kernel,handler⟩ := Contracts.Reply.classified_outcome inv p.pc step outcome
  cases handler with
  | wait empty blocked => exact (ready_stalled_effect inv p call pid nr empty blocked issue kernel).1
  | failed ret short machine =>
    obtain ⟨cut,empty⟩ := returning_handler_cut ret step
    exact (frame_error_effect inv p issue call pid nr cut short empty kernel machine).1
  | prefixPacket packet _ _ _ _ => exact (noPacket packet).elim
  | returned ret _ _ _ _ _ => exact (noPacket (returning_handler_cut ret step).2).elim

/-- The credit retry identifies the originating measured write using the
saved-entry interval and the machine facts of its issuing edge. -/
theorem write_effect_resume {h s w a u es c}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (hist : h ≠ [])
    (step : Engine.step P s (.resume pid1 a) = .next u es) (quiet : NoEmission h s (.resume pid1 a) u es)
    (call : (Edge.mk s (.resume pid1 a) u es).call = some c) (pid : c.tid = pid1)
    (writes : (siteAt h s).writes) (nr : c.nr = 1) : Effect installed h w ⟨s,.resume pid1 a,u,es⟩ w := by
  obtain ⟨pre,issued,old,ch,f,next,b,j,p⟩ := (inv.endpoint.refined.wire hist).sending _ _ _ c writes call pid nr
  have issue := resumed_write_issue inv src.machine p call nr (fun {en sysPre first delay} span => by
    obtain ⟨prior,archive⟩ := inv.prefix sysPre.length first (by simp [span.split])
    exact span.issuedSaved (by simpa [span.split] using archive) (src.earlier span.split).machine)
  exact write_effect_of_outcome inv p step quiet call pid nr
    (resumed_write_call_outcome inv src.machine p step call nr issue writeWaitDescriptorRetained_of_fds)

end ProvableZdr.Gate.Proof.QuietRest
