import ProvableZdr.Gate.Contracts.CallSetup.ForwardPrefix
import ProvableZdr.Gate.Contracts.CallSetup.PointTables
import ProvableZdr.Gate.Contracts.CallSetup.ExpandSites

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser

private abbrev KeySite := Sum PointSite ExpandSite

private def blockIndex : KeySite → Nat
  | .inl .firstPublic => 4 | .inl .decode => 5 | .inl .agreement => 6 | .inl .secondPublic => 7
  | .inr .sharedSecret => 9 | .inr .key => 13 | .inr .baseNonce => 14 | .inr .exporter => 15
  | .inr .request => 17 | .inr .reply => 18

private noncomputable def block (k : KeySite) : BlockSpan :=
  callBlocks[blockIndex k]'(by rcases k with k | k <;> cases k <;> decide +kernel)

private def length : KeySite → Nat
  | .inl .secondPublic | .inr .key => 7 | _ => 6

private def start : KeySite → BitVec 64
  | .inl k => k.prefix.start | .inr k => k.start

private def target : KeySite → BitVec 64
  | .inl k => k.prefix.callPC | .inr k => k.callPC

private def measured (k : KeySite) :=
  let b := block k
  let offset := b.steps - length k
  offset < b.steps ∧ b.pc offset = start k ∧ b.pc b.steps = target k ∧
    ∀ j : Fin b.steps, offset ≤ j.val →
      (b.pc j.val).toNat ∈ abiRegisterMoves.map RegisterMove.pc ∧
      ¬ ChildWindow (b.pc j.val).toNat ∧ b.pc j.val ≠ target k ∧ b.pc (j.val+1) ≠ 0x400000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem measured_keys (k : KeySite) : measured k := by
  rcases k with k | k <;> cases k <;> unfold measured <;> decide +kernel

private theorem prefix_at_key (k : KeySite)
    {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = target k) : IssuedPrefix (start k) (target k) h := by
  obtain ⟨past,firstPC,lastPC,rows⟩ := measured_keys k
  have member : block k ∈ callBlocks := List.getElem_mem ..
  exact (issuedPrefix_of_moves_on member firstPC rows transfers inv past (Nat.le_refl _)
    ⟨_,Control.activeContext active.1 active.2,pc.trans lastPC.symm⟩).2

/-- `point_prefix_at_call` from the classified edges of this history. -/
theorem point_prefix_at_call_on (k : PointSite)
    {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) (active : Control.selected s)
    (atCall : s.RIP.toNat = k.pc) : PointPrefix k h s := by
  have eq : s.RIP = k.prefix.callPC := BitVec.toNat_inj.mp (atCall.trans (by cases k <;> rfl))
  obtain ⟨pre,first,post,split,selected,startPC,inside⟩ := prefix_at_key (.inl k) transfers inv active eq
  exact ⟨pre,first,post,split,selected,startPC,eq,inside⟩

/-- No caller-supplied P-256 register history is needed at any of the four point sites. -/
theorem point_prefix_at_call (k : PointSite) (coverage : GateTransferCoverage)
    {h s w} (inv : Invariant installed h s w) (active : Control.selected s) (atCall : s.RIP.toNat = k.pc) :
    PointPrefix k h s :=
  point_prefix_at_call_on k (coverage.prior inv) inv active atCall

/-- `expand_prefix_at_call` from the classified edges of this history. -/
theorem expand_prefix_at_call_on (k : ExpandSite)
    {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = k.callPC) : IssuedPrefix k.start k.callPC h :=
  prefix_at_key (.inr k) transfers inv active pc

/-- The same forward invariant covers every HKDF expand register prefix. -/
theorem expand_prefix_at_call (k : ExpandSite) (coverage : GateTransferCoverage)
    {h s w} (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = k.callPC) :
    IssuedPrefix k.start k.callPC h := expand_prefix_at_call_on k (coverage.prior inv) inv active pc

end ProvableZdr.Gate.Proof.CallSetup
