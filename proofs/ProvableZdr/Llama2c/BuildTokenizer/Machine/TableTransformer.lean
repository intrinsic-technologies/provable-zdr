import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowFrame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableMapping
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableOwnership
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerFresh

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup

/-- The new heap keeps every live transformer pointer, including the classifier,
    and the same model descriptor and checkpoint mapping. -/
theorem TablePayment.transformer {l entry finish c o rs J pages base}
    (paid : TablePayment l entry finish c o rs J pages)
    (old : TransformerMem l c.H c.call.mem base) (bank : (base,976) ∈ c.keep)
    (model : (modelBase c.call.mem base,mappingLength) ∈ c.keep) : TransformerMem l J o.store base := by
  have field := transformerFieldsKept paid.post.keep bank
  have load (off bits : Nat) (fit : 80+off+bits/8 ≤ 976) :
      memLoad o.store (base+80+BitVec.ofNat 64 off) bits =
      memLoad c.call.mem (base+80+BitVec.ofNat 64 off) bits := by
    rw [show base+80+BitVec.ofNat 64 off = base+BitVec.ofNat 64 (80+off) by rw [BitVec.ofNat_add]; bv_omega]
    exact FileHeap.fieldKept paid.post.keep bank fit
  refine ⟨?_,?_,?_,(load 264 32 (by decide)).trans old.fd,
    FileHeap.descriptors paid.post.frame 3 (.inl ⟨_,rfl⟩) old.descriptor,
    (load 280 64 (by decide)).trans old.length,?_⟩
  · intro i hi
    rw [field i hi]
    exact (old.owns i hi).imp_right fun ⟨n,mem⟩ => ⟨n,paid.keepsAllocation _ mem⟩
  · intro i hi j hj
    rw [field i hi,field j (by omega)]
    exact old.distinct i hi j hj
  · rw [field 9 (by decide)]
    exact old.classifier
  · have ptr : modelBase o.store base = modelBase c.call.mem base := load 272 64 (by decide)
    rw [ptr]
    exact mappingAfterTable old.mapping model paid.post

/-- Every allocation introduced by the row is distinct from the transformer's
    entry pointers. A null malloc adds no allocation at this prefix. -/
theorem TablePayment.fresh {l entry finish c o rs J pages base m H₀}
    (paid : TablePayment l entry finish c o rs J pages) (built : TransformerMem l H₀ m base)
    (retain : ∀ a ∈ H₀.allocs, a ∈ c.H.allocs)
    (prior : ∀ a ∈ c.H.allocs, a ∉ H₀.allocs → ∀ i < 26, transformerField m (base+80) i ≠ a.1) :
    ∀ a ∈ J.allocs, a ∉ H₀.allocs → ∀ i < 26, transformerField m (base+80) i ≠ a.1 := by
  intro a live new i hi
  rcases paid.result with fail | issued
  · exact prior a (fail.2 ▸ live) new i hi
  · rw [issued.2.1] at live
    rcases List.mem_cons.mp live with rfl | old
    · rcases built.owns i hi with zero | ⟨n,owned⟩
      · exact fun eqn => issued.1 (eqn.symm.trans zero)
      · exact (paid.separate issued.1 (retain _ owned)).symm
    · exact prior a old new i hi

end ProvableZdr.Llama2c.BuildTokenizer.Machine
