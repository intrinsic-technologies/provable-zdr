import ProvableZdr.Llama2c.Main.Cleanup.RetainedRecords
import ProvableZdr.Llama2c.Main.Cleanup.Slots
import ProvableZdr.Llama2c.Main.Cleanup.SamplerPost
import ProvableZdr.Llama2c.Calls.Tokenizer.Pieces
import ProvableZdr.Mallocng.Calloc.LiveBytes

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio Mallocng
open Llama2c.BuildTokenizer (Records Tables)

private theorem differentBases {E m H p q n k} (inv : HeapInv E m H)
    (hp : (p,n) ∈ H.allocs) (hq : (q,k) ∈ H.allocs) (hn : 0<n) (hk : 0<k) (ne : n≠k) : p≠q := by
  rintro rfl
  have apart := Mallocng.pairwise_of_mem (fun _ _ => NumDisjoint.symm)
    (Calloc.allocs_disjoint inv) hp hq (fun eq => ne (congrArg Prod.snd eq))
  change p.toNat+n ≤ p.toNat ∨ p.toNat+k ≤ p.toNat at apart
  omega

theorem samplerDifferent {E m H ptr p n} (old : HeapInv E m H)
    (sampler : ptr=0 ∨ (ptr,256000)∈H.allocs) (live : (p,n)∈H.allocs)
    (pos : 0<n) (ne : n≠256000) : p≠ptr := by
  rcases sampler with zero|owned
  · rw [zero]
    obtain ⟨reg,mem,_,lo,_⟩ := old.1.allocsGroup _ live
    have floor := old.1.regionsAboveZero reg mem
    intro eq; rw [eq] at lo; change reg.base.toNat≤0 at lo
    change 4096≤reg.base.toNat at floor
    omega
  · exact differentBases old live owned pos (by decide) ne

/-- The sampler and vocabulary arrays have equal byte lengths and distinct
bases from main's ownership frame. Allocation sizes separate the scores and
each token string from the sampler. -/
theorem recordsAfterSampler {t hc o J} (records : Records t hc.H hc.call.mem 32000)
    (old : HeapInv hc.E hc.call.mem hc.H)
    (sampler : word hc.call.args 7=0 ∨ (word hc.call.args 7,256000)∈hc.H.allocs)
    (distinct : t.vocab≠word hc.call.args 7)
    (post : HeapPost hc o J freeScratch none)
    (allocs : J.allocs=hc.H.allocs.filter (·.1 != word hc.call.args 7))
    (kept : BytesKept hc.call.mem o.store J.allocs) : Records t J o.store 32000 := by
  apply recordsKept records post.inv _ kept
  intro r member
  rw [allocs,List.mem_filter]
  rcases member with rfl|rfl|⟨i,hi,rfl⟩
  · exact ⟨records.vocab,bne_iff_ne.mpr distinct⟩
  · exact ⟨records.scores,bne_iff_ne.mpr (samplerDifferent old sampler records.scores (by decide) (by decide))⟩
  · have entry := (records.entries i hi).owned
    have size : (Calls.Tokenizer.piece i).length≤27 := (Calls.Tokenizer.pieceSize i hi).2.1
    exact ⟨entry,bne_iff_ne.mpr (samplerDifferent old sampler entry (by omega) (by omega))⟩

end ProvableZdr.Llama2c.Main.Cleanup
