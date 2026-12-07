import ProvableZdr.Llama2c.ChatLoop.PositionStep
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Forward Compute.Forward

open Llama2c.Main.Cleanup (transformerField modelBase)

private def weightFieldIdx : ProvableZdr.Llama2c.MapWeights.Allocation → Nat
  | .descriptor .tokens => 0
  | .embedding => 1
  | .descriptor .query => 2
  | .descriptor .key => 3
  | .descriptor .value => 4
  | .descriptor .attentionOut => 5
  | .descriptor .gate => 6
  | .descriptor .down => 7
  | .descriptor .up => 8
  | .descriptor .classifier => 9

private theorem weightFieldIdx_lt (a : ProvableZdr.Llama2c.MapWeights.Allocation) : weightFieldIdx a < 10 := by
  cases a with
  | embedding => decide
  | descriptor f => cases f <;> decide

private theorem stateFieldIdx_lt (f : ProvableZdr.Llama2c.RunState.Field) : 10 + f.ctorIdx < 26 := by
  cases f <;> decide

private theorem weightField_eq {m base file emb desc}
    (wObj : ProvableZdr.Llama2c.MapWeights.Object m (base + 80 + 32) file emb desc)
    (a : ProvableZdr.Llama2c.MapWeights.Allocation) :
    transformerField m (base + 80) (weightFieldIdx a) =
      match a with | .embedding => emb | .descriptor f => desc f := by
  cases a with
  | embedding =>
    change memLoad m ((base + 80) + BitVec.ofNat 64 40) 64 = emb
    rw [show (base + 80) + BitVec.ofNat 64 40 = (base + 80 + 32) + 8 by bv_omega]
    exact wObj.tokens
  | descriptor f =>
    cases f with
    | tokens =>
      change memLoad m ((base + 80) + BitVec.ofNat 64 32) 64 = desc .tokens
      rw [show (base + 80) + BitVec.ofNat 64 32 = (base + 80 + 32) + BitVec.ofNat 64 0 by bv_omega]
      exact wObj.table .tokens
    | query =>
      change memLoad m ((base + 80) + BitVec.ofNat 64 64) 64 = desc .query
      rw [show (base + 80) + BitVec.ofNat 64 64 = (base + 80 + 32) + BitVec.ofNat 64 32 by bv_omega]
      exact wObj.table .query
    | key =>
      change memLoad m ((base + 80) + BitVec.ofNat 64 72) 64 = desc .key
      rw [show (base + 80) + BitVec.ofNat 64 72 = (base + 80 + 32) + BitVec.ofNat 64 40 by bv_omega]
      exact wObj.table .key
    | value =>
      change memLoad m ((base + 80) + BitVec.ofNat 64 80) 64 = desc .value
      rw [show (base + 80) + BitVec.ofNat 64 80 = (base + 80 + 32) + BitVec.ofNat 64 48 by bv_omega]
      exact wObj.table .value
    | attentionOut =>
      change memLoad m ((base + 80) + BitVec.ofNat 64 88) 64 = desc .attentionOut
      rw [show (base + 80) + BitVec.ofNat 64 88 = (base + 80 + 32) + BitVec.ofNat 64 56 by bv_omega]
      exact wObj.table .attentionOut
    | gate =>
      change memLoad m ((base + 80) + BitVec.ofNat 64 96) 64 = desc .gate
      rw [show (base + 80) + BitVec.ofNat 64 96 = (base + 80 + 32) + BitVec.ofNat 64 64 by bv_omega]
      exact wObj.table .gate
    | down =>
      change memLoad m ((base + 80) + BitVec.ofNat 64 104) 64 = desc .down
      rw [show (base + 80) + BitVec.ofNat 64 104 = (base + 80 + 32) + BitVec.ofNat 64 72 by bv_omega]
      exact wObj.table .down
    | up =>
      change memLoad m ((base + 80) + BitVec.ofNat 64 112) 64 = desc .up
      rw [show (base + 80) + BitVec.ofNat 64 112 = (base + 80 + 32) + BitVec.ofNat 64 80 by bv_omega]
      exact wObj.table .up
    | classifier =>
      change memLoad m ((base + 80) + BitVec.ofNat 64 128) 64 = desc .classifier
      rw [show (base + 80) + BitVec.ofNat 64 128 = (base + 80 + 32) + BitVec.ofNat 64 96 by bv_omega]
      exact wObj.table .classifier

private theorem stateField_eq {m base sptr}
    (sInst : ProvableZdr.Llama2c.RunState.Installed m (base + 80 + 136) sptr)
    (f : ProvableZdr.Llama2c.RunState.Field) :
    transformerField m (base + 80) (10 + f.ctorIdx) = sptr f := by
  unfold transformerField
  have hge1 : ¬ (10 + f.ctorIdx < 2) := by omega
  have hge2 : ¬ (10 + f.ctorIdx < 9) := by omega
  have hne9 : ¬ (10 + f.ctorIdx = 9) := by omega
  simp only [hge1, hge2, hne9, ↓reduceIte, Nat.add_sub_cancel_left]
  have haddr : (base + 80) + BitVec.ofNat 64 (136 + 8 * f.ctorIdx) =
      (base + 80 + 136) + BitVec.ofNat 64 f.offset := by
    unfold ProvableZdr.Llama2c.RunState.Field.offset; rw [BitVec.ofNat_add]; bv_omega
  rw [haddr]
  exact sInst.slot f

/-- Facts that compose from the installed transformer to any later store.
Readability comes from the window at the final visit. -/
private structure HistoryFrame (base : BitVec 64) (H J : HeapState) (m n : KernelData) : Prop where
  gs : GsGlobal m → GsGlobal n
  header : ∀ off bits : Nat, 0 < bits / 8 → off + bits / 8 ≤ 360 →
    memLoad n (base + BitVec.ofNat 64 off) bits = memLoad m (base + BitVec.ofNat 64 off) bits
  owned : ∀ i < 26, ∀ size, let ptr := transformerField m (base + 80) i
    (ptr, size) ∈ H.allocs → (ptr, size) ∈ J.allocs
  descriptor : ∀ i < 10, ∀ r ∈ H.allocs, r.1 = transformerField m (base + 80) i →
    (r.2 = 16 ∨ r.2 = 512) → ∀ off, off + 8 ≤ r.2 →
    memLoad n (r.1 + BitVec.ofNat 64 off) 64 = memLoad m (r.1 + BitVec.ofNat 64 off) 64

private theorem HistoryFrame.trWord {base H J m n} (fr : HistoryFrame base H J m n)
    (off : Nat) (fit : off + 8 ≤ 280) :
    memLoad n ((base + 80) + BitVec.ofNat 64 off) 64 =
    memLoad m ((base + 80) + BitVec.ofNat 64 off) 64 := by
  rw [show base + 80 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (80 + off) by
    rw [BitVec.ofNat_add]; bv_omega]
  exact fr.header _ _ (by decide) (by omega)

private theorem HistoryFrame.field {base H J m n} (fr : HistoryFrame base H J m n)
    (i : Nat) (hi : i < 26) :
    transformerField n (base + 80) i = transformerField m (base + 80) i := by
  unfold transformerField
  apply fr.trWord
  split <;> (try split) <;> (try split) <;> omega

private theorem historySource {base H m} (hist : ChatComputeHistory base H m) :
    ∃ I s, TransformerCompute I s base ∧ HistoryFrame base I H s m := by
  induction hist with
  | installed tc => exact ⟨_, _, tc, id, fun _ _ _ _ => rfl, fun _ _ _ h => h,
      fun _ _ _ _ _ _ _ _ => rfl⟩
  | frame old gs header own desc ih =>
    obtain ⟨I, s, tc, fr⟩ := ih
    refine ⟨I, s, tc, gs ∘ fr.gs, fun o b hp hf => (header o b hp hf).trans (fr.header o b hp hf), ?_, ?_⟩
    · intro i hi size ptr mem
      dsimp only [ptr] at mem ⊢
      have next := own i hi size
      rw [fr.field i hi] at next
      exact next (fr.owned i hi size mem)
    · intro i hi r mem eq sz off fit
      have hi' : i < 26 := by omega
      have live := fr.owned i hi' r.2 (by simpa only [← eq] using mem)
      rw [← eq] at live
      exact (desc i hi r live (eq.trans (fr.field i hi').symm) sz off fit).trans
        (fr.descriptor i hi r mem eq sz off fit)

/-- Recover the checked compute layout from frame history. -/
theorem visitCompute {l : Launch} (v : PositionVisit l) :
    TransformerCompute v.heap v.store (mainBase v.entry) := by
  let base := mainBase v.entry
  obtain ⟨I, m, tc, fr⟩ := historySource v.facts.mainHeap.computeHistory
  have readAt (d n : Nat) (hd : d ≤ 968) (hn : n ≤ 968 - d + 56) :
      Readable v.store (base + BitVec.ofNat 64 d) n := by
    rw [show base + BitVec.ofNat 64 d = (base + 968) - BitVec.ofNat 64 (968 - d) by
      rw [← BitVec.ofNat_sub_ofNat_of_le 968 d (by omega) hd]; bv_omega]
    exact v.persistent.window.readAt (by omega) hn
  have wordAt (d o : Nat) (fit : d + o + 8 ≤ 360) :
      memLoad v.store ((base + BitVec.ofNat 64 d) + BitVec.ofNat 64 o) 64 =
      memLoad m ((base + BitVec.ofNat 64 d) + BitVec.ofNat 64 o) 64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fr.header _ _ (by decide) fit
  have wb : base + 80 + 32 = base + BitVec.ofNat 64 112 := by bv_omega
  have sb : base + 80 + 136 = base + BitVec.ofNat 64 216 := by bv_omega
  have mapEq : modelBase v.store base = modelBase m base := fr.trWord 272 (by decide)
  obtain ⟨ptr, live, obj⟩ := tc.weights
  have weightEq (a) : transformerField m (base + 80) (weightFieldIdx a) = ptr a := by
    have h := weightField_eq obj a
    cases a <;> exact h
  obtain ⟨sptr, inst, checked, alloc⟩ := tc.state
  refine ⟨⟨fr.gs tc.gs, ptr, fun a => ⟨(live a).1, ?_⟩, ?_⟩, ⟨readAt 80 28 (by decide) (by decide), ?_⟩,
    sptr, ⟨sb ▸ readAt 216 128 (by decide) (by decide), ?_⟩, checked, ?_⟩
  · have h := fr.owned _ (Nat.lt_trans (weightFieldIdx_lt a) (by decide : 10 < 26)) a.bytes
    rw [weightEq] at h
    exact h (live a).2
  · change ProvableZdr.Llama2c.MapWeights.Object v.store (base + 80 + 32) (modelBase v.store base) _ _
    rw [mapEq]
    have ww (o : Nat) (fit : o + 8 ≤ 104) :
        memLoad v.store ((base + 80 + 32) + BitVec.ofNat 64 o) 64 =
        memLoad m ((base + 80 + 32) + BitVec.ofNat 64 o) 64 := by
      rw [wb]; exact wordAt 112 o (by omega)
    refine ⟨wb ▸ readAt 112 104 (by decide) (by decide),
      (ww 8 (by decide)).trans obj.tokens, (ww 16 (by decide)).trans obj.rmsAtt,
      (ww 24 (by decide)).trans obj.rmsFfn, (ww 88 (by decide)).trans obj.rmsFinal,
      fun f => (ww _ (by cases f <;> decide)).trans (obj.table f), fun f => ?_⟩
    let a := ProvableZdr.Llama2c.MapWeights.Allocation.descriptor f
    have de := fr.descriptor _ (weightFieldIdx_lt a) _ (live a).2 (weightEq a).symm
      (by change a.bytes = 16 ∨ a.bytes = 512; cases f <;> decide)
    refine ⟨fun i hi => (de (16*i) (by change 16*i+8 ≤ 16*f.layers; omega)).trans ((obj.entries f).quant i hi),
      fun i hi => ?_⟩
    have eq := de (16*i+8) (by change 16*i+8+8 ≤ 16*f.layers; omega)
    have addr : ProvableZdr.Llama2c.MapWeights.slot (ptr a) i + 8 = ptr a + BitVec.ofNat 64 (16*i+8) := by
      unfold ProvableZdr.Llama2c.MapWeights.slot; rw [BitVec.ofNat_add]; bv_omega
    exact (addr.symm ▸ eq).trans ((obj.entries f).scale i hi)
  · intro off val mem
    have fit : off + 4 ≤ 28 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with h | h | h | h | h | h | h <;> omega
    have e := fr.header (80 + off) 32 (by decide) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at e
    exact e.trans (tc.config.2 off val mem)
  · intro f
    have e := wordAt 216 f.offset (by cases f <;> decide)
    rw [← sb] at e
    exact e.trans (inst.slot f)
  · intro f
    rcases alloc f with z | ha
    · exact Or.inl z
    · have h := fr.owned _ (stateFieldIdx_lt f) f.bytes
      rw [stateField_eq inst] at h
      exact Or.inr (h ha)

end ProvableZdr.Llama2c.Parts.Forward
