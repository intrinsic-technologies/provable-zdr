import ProvableZdr.Llama2c.Launch.TransformerCompute

namespace ProvableZdr.Llama2c.Parts.Tokenizer.BackObjects
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete Mallocng Musl.Stdio Llama2c.Main.Cleanup

/-- Only the transformer prefix of main survives from tokenizer entry. -/
theorem computeAfter {H J m n base}
    (old : TransformerCompute H m base)
    (gsKept : GsGlobal n)
    (survive : ∀ r ∈ H.allocs, r ∈ J.allocs)
    (bytes : BytesKept m n H.allocs)
    (read : Readable n (base + 80) 264)
    (saved : ∀ k bits : Nat, 80 ≤ k → k + bits / 8 ≤ 368 →
      memLoad n (base + BitVec.ofNat 64 k) bits = memLoad m (base + BitVec.ofNat 64 k) bits) :
    TransformerCompute J n base := by
  have subLoad (off bits : Nat) (fit : 80 + off + bits / 8 ≤ 368) :
      memLoad n ((base + 80) + BitVec.ofNat 64 off) bits =
        memLoad m ((base + 80) + BitVec.ofNat 64 off) bits := by
    have addr : (base + 80) + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (80 + off) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [addr]
    exact saved (80 + off) bits (by omega) fit
  have readWeights : Readable n (base + 80 + 32) 104 := by
    have addr := toNat_add_ofNat read.1 (by decide : 32 < 264)
    change (base + 80 + 32).toNat = (base + 80).toNat + 32 at addr
    exact read.sub (by rw [addr]; omega) (by rw [addr]; omega)
  have readState : Readable n (base + 80 + 136) 128 := by
    have addr := toNat_add_ofNat read.1 (by decide : 136 < 264)
    change (base + 80 + 136).toNat = (base + 80).toNat + 136 at addr
    exact read.sub (by rw [addr]; omega) (by rw [addr]; omega)
  have readConfig : Readable n (base + 80) 28 := read.sub (Nat.le_refl _) (by omega)
  have wc := old.toWeightsCompute.afterFrame gsKept survive bytes readWeights
    (subLoad 272 64 (by decide))
    (fun off fit => by
      have addr : (base + 80 + 32) + BitVec.ofNat 64 off = (base + 80) + BitVec.ofNat 64 (32 + off) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [addr]
      exact subLoad (32 + off) 64 (by omega))
  obtain ⟨sptr, inst, checked, sallocs⟩ := old.state
  refine ⟨wc, ⟨readConfig, fun off val mem => ?_⟩, sptr, ⟨readState, fun f => ?_⟩, checked, fun f => ?_⟩
  · have fit : off + 4 ≤ 28 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with h | h | h | h | h | h | h <;> omega
    exact (subLoad off 32 (by omega)).trans (old.config.2 off val mem)
  · have addr : (base + 80 + 136) + BitVec.ofNat 64 f.offset =
        (base + 80) + BitVec.ofNat 64 (136 + f.offset) := by
      rw [BitVec.ofNat_add]; bv_omega
    have fit : 80 + (136 + f.offset) + 64 / 8 ≤ 368 := by
      cases f <;> decide
    rw [addr]
    exact (subLoad (136 + f.offset) 64 fit).trans (addr ▸ inst.slot f)
  · rcases sallocs f with z | owned
    · exact .inl z
    · exact .inr (survive _ owned)

end ProvableZdr.Llama2c.Parts.Tokenizer.BackObjects
