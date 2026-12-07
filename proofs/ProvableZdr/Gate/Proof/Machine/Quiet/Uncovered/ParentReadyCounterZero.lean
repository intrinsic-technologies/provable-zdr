import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentCounterStep
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadyBehind
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameKinds
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKept
import ProvableZdr.Gate.Proof.Crypto.Word

/-! # The reply counter at the READY CALL

`ready_counter_zero`: at the READY CALL `0x400e66` the SESSION reply counter `[0x5510d0, 0x5510d8)`
holds 0. Its only store is the REP arm's `0x400fa2` (`Counter.gate_keeps`), and the counter is 0
at boot, so it is 0 unless PID 1 ran that store (`Counter.zero_before_store_of_past`). It did not:
at that store the history is behind READY (`behind_at_rep_store`) and stays so
(`ready_behind_suffix`), while at the READY CALL READY is in flight (`frame_kinds`: kind `0x85`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries.Reply Sub.Kept Sub.Pid1FdSources

/-- Copy of `Pid1Entries.bytesAt_of_list` (`ReadyFrame.lean`): a byte string from its bytes in a
selected state. -/
private theorem bytesAt_of_list {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    {addr : Nat} {b : ByteArray} {l : List UInt8} (hl : b.data.toList = l)
    (seen : ∀ i, i < l.length → Control.gateByte s (addr + i) = l[i]?) :
    bytesAt s addr b := by
  subst hl
  obtain ⟨ref, _, sid⟩ := m.user sel
  obtain ⟨_, _, _, _, _, vm, _⟩ := m.images.source
  apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
  intro i
  rw [seen i.val i.isLt]
  exact List.getElem?_eq_getElem i.isLt

private theorem zero8 : (littleBytes 8 0).data.toList = [0,0,0,0,0,0,0,0] := by
  rw [show littleBytes 8 0 = octets [0,0,0,0,0,0,0,0] from
    Crypto.littleBytes_of_fold [0,0,0,0,0,0,0,0] rfl]
  rfl

/-- The reply counter is 0 at the READY CALL. -/
theorem ready_counter_zero {h s w i u es f keys} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : u.RIP.toNat = ReleasePC.readyWrite)
    (phase : (monAt installed h).session.phase = .sending f (.ready keys 0)) :
    bytesAt u 0x5510d0 (littleBytes 8 0) := by
  -- READY is in flight.
  have target : u.RIP.toNat ∈ ReleasePC.frameWrites := by rw [pc]; decide
  obtain ⟨f', next', phase', bytes, count⟩ := (cut inv.endpoint.memory).send on.1 target
  have prior : (monAt installed h).session.phase = .sending f' next' := by
    simpa only [quiet.2.2.2.2] using phase'
  rw [phase] at prior
  cases prior
  obtain ⟨-, kind⟩ := frame_kinds inv src sel run on target phase bytes count
  have readyKind : writeKind ReleasePC.readyWrite = some 0x85 := by decide
  rw [pc, readyKind] at kind
  have kind85 : f.kind = 0x85 := (Option.some.inj kind).symm
  have ahead : ¬ ReadyBehind (monAt installed h).session.phase := by
    rw [phase]
    exact not_behind_ready kind85
  -- So PID 1 never ran the counter store, before `s` or at it.
  have noStore : ∀ e ∈ h, ∀ j, e.decision = .run j → Control.selected e.before →
      e.before.RIP ≠ 0x400fa2 := by
    intro e mem j _ selE at_
    obtain ⟨pre, tail, split⟩ := List.append_of_mem mem
    obtain ⟨c, invE⟩ := inv_at inv split
    apply ahead
    rw [split]
    exact ready_behind_suffix (behind_at_rep_store invE (src_at src split) selE (by rw [at_]; rfl))
      (e :: tail)
  have notHere : s.RIP ≠ 0x400fa2 := fun at_ =>
    ahead (behind_at_rep_store inv src sel (by rw [at_]; rfl))
  -- The counter's bytes.
  have zeroS : ∀ a, Counter.CounterByte a → Control.gateByte s a = some 0 :=
    fun a q => Counter.zero_before_store_of_past inv (fun eq => src_prefix src eq) noStore q
  have zeroU : ∀ a, Counter.CounterByte a → Control.gateByte u a = some 0 :=
    fun a q => Counter.zero_step inv src run (fun _ _ _ => notHere) q (zeroS a q)
  have atS : bytesAt s 0x5510d0 (littleBytes 8 0) :=
    bytesAt_of_list inv.endpoint.refined.machine sel zero8 fun k lt => by
      have all : ∀ k, k < 8 → some (0 : UInt8) = ([0,0,0,0,0,0,0,0] : List UInt8)[k]? := by decide
      simp only [List.length_cons, List.length_nil] at lt
      rw [zeroS (0x5510d0 + k) ⟨by omega, by omega⟩]
      exact all k (by omega)
  exact Sub.SealSite.bytesAt_of_same atS (by rw [Crypto.littleBytes_size]; decide) fun k lt => by
    rw [Crypto.littleBytes_size] at lt
    have q : Counter.CounterByte (0x5510d0 + k) := ⟨by omega, by omega⟩
    rw [zeroU (0x5510d0 + k) q, zeroS (0x5510d0 + k) q]

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
