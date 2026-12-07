import ProvableZdr.Llama2c.MapWeights.EntryDisjoint

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Mallocng Composition Concrete Musl.Stdio Llama2c.Main.BuildTokenizerSampler Llama2c.Calls

/-- The range-specific part of HeapHere at the native allocator entry. -/
def RangeAt (H : HeapState) (m : KernelData) (k : Range) : Prop :=
  Readable m k.1 (max 1 k.2) ∧ (∀ r ∈ H.regions, NumDisjoint (keepRange k) r.range) ∧
  NumDisjoint k (ctxAddr,ctxSize) ∧ NumDisjoint k (errnoAddr 0x418078,4)

private theorem gotReadable {l s H} (stdio : StdioInv l s H) : Readable s.external 0x416fd8 8 := by
  have r := (stdio.references (0x416fd0,stdout) (by decide)).1
  obtain ⟨mp,found,perm⟩ := r.2 0 (by decide)
  refine ⟨by decide,?_⟩
  intro i hi
  refine ⟨mp,?_,perm⟩
  change (Memory.space s.external).mapping? ((0x416fd8+i)/4096)=some mp
  change (Memory.space s.external).mapping? (0x416fd0/4096)=some mp at found
  rw [show (0x416fd8+i)/4096=0x416fd0/4096 by omega]; exact found

theorem imageRangesAt {l ds H} (cut : CutState l .weights ds H) :
    RangeAt H (atPrefix l ds).external (0x413000,0x2de8) ∧ RangeAt H (atPrefix l ds).external (0x416fd8,8) := by
  have slot : WeightsSlot l ds H (atPrefix l ds) := cut.extra.2.2
  refine ⟨⟨cut.files.rodata.access _ _ (by decide) (by decide),?_,by left; decide,by left; decide⟩,
    ⟨gotReadable cut.files,?_,by left; decide,by left; decide⟩⟩
  · intro r hr; exact (cut.heap.inv.1.regionsForeign _ hr _ slot.layout.rodata).symm
  · intro r hr
    have gap := (cut.heap.inv.1.regionsForeign _ hr _ slot.layout.dataSeg).symm
    exact NumDisjoint.within (by constructor <;> decide : Within (keepRange (0x416fd8,8)) (0x416fa0,0x1220))
      ⟨Nat.le_refl _,Nat.le_refl _⟩ gap

theorem argumentRangesAt {l ds H} (cut : CutState l .weights ds H) :
    let m := (atPrefix l ds).external
    let B := reg (atPrefix l ds) .rsp+120
    RangeAt H m (memLoad m (B+8) 64,5) ∧ RangeAt H m (memLoad m (B+16) 64,8) := by
  dsimp only
  let s := atPrefix l ds
  let B := reg s .rsp+120
  have slot : WeightsSlot l ds H s := cut.extra.2.2
  have arg : (memLoad s.external (B+8) 64,5) ∈ samplerKeep s.external B := by simp [samplerKeep]
  obtain ⟨rd,_,_,_,high,_,off⟩ := slot.path
  refine ⟨⟨slot.heap.keepMapped _ arg,slot.heap.keepOff _ arg⟩,⟨rd,?_,off _ List.mem_cons_self,?_⟩⟩
  · intro r hr; exact off _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · right
    have lo := slot.layout.stackBase
    change 0x419000≤(B+968).toNat-32712 at lo
    change (B+968).toNat ≤ (memLoad s.external (B+16) 64).toNat at high
    change 0x4180ac+4 ≤ (memLoad s.external (B+16) 64).toNat
    omega

end ProvableZdr.Llama2c.MapWeights
