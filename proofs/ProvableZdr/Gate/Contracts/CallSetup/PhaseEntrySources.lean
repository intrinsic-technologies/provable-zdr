import ProvableZdr.Gate.Contracts.CallSetup.ReverseCensus
import ProvableZdr.Gate.Contracts.CallSetup.MeasuredAdjacency

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- A recorded parent instruction identifies the selected task and the engine decision. -/
theorem parentInstruction_source {e : Edge} {pc} (record : parentInstruction e = some pc) :
    ∃ i, e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = pc := by
  cases e with
  | mk s d u es =>
    cases d <;> try contradiction
    simp only [parentInstruction] at record
    split at record <;> try contradiction
    rename_i yes
    obtain ⟨current,user⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨_,rfl,⟨beq_iff_eq.mp current,user⟩,Option.some.inj record⟩

/-- The remaining sources at a non-table, non-continuation destination are
its measured relative branches and its possible sequential predecessor. -/
theorem recorded_relative_arrival (coverage : GateTransferCoverage) {h z w} {target : BitVec 64}
    (inv : Invariant installed h z w) (lo : 0x400000 < target.toNat) (hi : target.toNat < 0x407000)
    (single : target.toNat ∉ ReleasePC.repeatString) (table : target.toNat ∉ indirectTargets)
    (saved : savedContinuation target.toNat = false)
    (crypto : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ target.toNat)
    (e : Edge) (member : e ∈ h) (arrived : parentAt e.after target)
    {pc} (record : parentInstruction e = some pc) :
    previousStart target.toNat = some pc.toNat ∨ pc.toNat ∈ gateDirectSources target.toNat := by
  obtain ⟨pre,post,rfl,_⟩ := List.eq_append_cons_of_mem member
  obtain ⟨cursor,src⟩ := inv.prefix pre.length e (by simp)
  have source : Invariant installed pre e.before cursor := by simpa using src
  have step := (last_segment (e := e) inv.reached).1
  obtain ⟨i,run,sel,ip⟩ := parentInstruction_source record
  cases e with
  | mk s d u es =>
    change d = .run i at run
    subst d
    by_cases live : Control.LiveCrypto pre s
    · rcases live_gate_arrival live step arrived (Nat.le_of_lt lo) hi with same | ⟨_,_,_,_,_,call⟩
      · rw [same.1] at record; contradiction
      · exact (crypto _ call.call rfl).elim
    have transfer := coverage source step live (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) lo hi arrived
    cases transfer with
    | idle quiet _ => rw [quiet] at record; contradiction
    | next before ran _ adjacent =>
      exact .inl ((Option.some.inj (ran.symm.trans record)) ▸ adjacent)
    | direct low high branch =>
      exact .inr (ip ▸ relative_source_listed low high (Nat.le_of_lt lo) hi branch)
    | repeated site => exact (single site).elim
    | indirect site => exact (table site).elim
    | continuation word => exact Bool.noConfusion (word.symm.trans saved)

set_option maxRecDepth 8192

end ProvableZdr.Gate.Proof.CallSetup
