import ProvableZdr.Gate.Proof.Machine.Quiet.RestIoEffects

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open KernelFrame Sub.ExecIsolation.IsolationProof Sub.PhaseWindows

theorem io_reply_layout {h s w a u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s (.reply a) = .next u es)
    (seen : (Edge.mk s (.reply a) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr ∈ [0,1]) :
    ReturnLayout h ⟨s,.reply a,u,es⟩ := by
  apply reply_layout_of_storage inv src target step seen pid
  intro r ran
  have obs := Contracts.Attempt.call_reply rfl seen
  rw [pid] at obs
  obtain ⟨ref,pending,num,raw,_⟩ := obs
  rw [num,raw,BitVec.ofNat_toNat] at ran
  have member : (Engine.syscallNumber ref.entry.context).toNat ∈ [0,1] := num ▸ nr
  have start := IoStorage.start (src.extra.prefixData src.machine) src.extra.parentIsolation
  have final := ExactIO.dispatch_with_bounds src.machine (src.extra.prefixData src.machine) start ref
    (fun zero _ => by
      have writes := src.extra.pid1Writes.reply ref ref.selected pending
      rw [show Engine.syscallNumber ref.entry.context = 0 from BitVec.eq_of_toNat_eq zero] at writes
      exact writes.1)
    (fun vec => by rw [vec] at member; cases (by decide : (19 : Nat) ∉ [0,1]) member)
    (List.mem_append_left [19,20] member)
    (fun pk valid upper old => ⟨old.image.trans (.grow valid upper),(prefix_at_growth pk valid upper).bssValid,
      old.isolated.grow upper⟩) ran
  exact final.image

end ProvableZdr.Gate.Proof.QuietRest
