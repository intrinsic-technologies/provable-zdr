import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerCut
import ProvableZdr.Llama2c.Calls.HeapApart

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- The caller can ask malloc to retain the checkpoint mapping read by the
destructor. Its address is loaded from the completed transformer at this CALL. -/
def samplerCheckpoint (s : KernelState) : Range :=
  (memLoad s.external (reg s .rsp+8+80+272) 64,7160352768)

noncomputable def samplerMappedCall (l : Launch) (H : HeapState) (s : KernelState) : HeapCall :=
  {(heapCallAt l H s) with keep := samplerCheckpoint s :: (heapCallAt l H s).keep}

theorem samplerMappedPre {l H s} (slot : SamplerSlot l H s)
    (pre : (mallocSpec (HeapReply (some l.tid))).pre (heapCallAt l H s)
      (heapCallAt l H s).call.args s.external) :
    (mallocSpec (HeapReply (some l.tid))).pre (samplerMappedCall l H s)
      (heapCallAt l H s).call.args s.external := by
  let c := heapCallAt l H s
  let m := samplerCheckpoint s
  obtain ⟨_,_,separate,regions,read⟩ := slot.1.built.mapping
  have apart {r : Range} (f : FileHeap.Foreign (heapEnv l) r.1 r.2) : NumDisjoint m r := by
    obtain ⟨area,mem,lo,hi⟩ := f
    exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩ (separate _ mem)
  have ctx : FileHeap.Foreign (heapEnv l) ctxAddr ctxSize :=
    ⟨_,slot.1.layout.dataSeg,by decide,by decide⟩
  have err : FileHeap.Foreign (heapEnv l) (errnoAddr (0x418078 : BitVec 64)) 4 :=
    ⟨_,slot.1.layout.dataSeg,by decide,by decide⟩
  have stack : FileHeap.Foreign (heapEnv l) (scratchBase c) stackScratch := by
    have address : scratchBase c=(reg s .rsp+8+968)-2000 := by
      unfold scratchBase
      rw [heapCallAt_rsp]
      simp only [stackScratch]
      bv_normalize
    rw [address]
    exact slot.1.heap.window.foreignAt slot.1.layout.stackForeign (by decide : 2000≤32712) (by decide)
  obtain ⟨old,rule⟩ := pre
  refine ⟨{old with keepApartAtLeastOne := ?_, keepMappedAtLeastOne := ?_},rule⟩
  · intro k member
    rcases List.mem_cons.mp member with rfl|prior
    · refine ⟨regions,apart (r:=(ctxAddr,ctxSize)) ctx,?_⟩
      intro r mem
      rcases List.mem_cons.mp mem with rfl|last
      · exact apart err
      · obtain rfl := List.mem_singleton.mp last
        exact apart stack
    · exact old.keepApartAtLeastOne k prior
  · intro k member
    rcases List.mem_cons.mp member with rfl|prior
    · exact read
    · exact old.keepMappedAtLeastOne k prior

/-- Forget the extra kept bytes after projecting the checkpoint's page range.
The other native heap witnesses still refer to the very same return. -/
theorem samplerMappedPost {l H s o J}
    (post : HeapPost (samplerMappedCall l H s) o J) :
    HeapPost (heapCallAt l H s) o J ∧
    (∀ r ∈ J.regions, NumDisjoint (samplerCheckpoint s) r.range) ∧
    Readable o.store (samplerCheckpoint s).1 (samplerCheckpoint s).2 := by
  refine ⟨{post with
    frame := ⟨post.frame.mappings,post.frame.bytes,post.frame.files,post.frame.kernel⟩
    keep := fun k hk => post.keep k (List.mem_cons_of_mem _ hk)
    keepAfterAtLeastOne := fun k hk => post.keepAfterAtLeastOne k (List.mem_cons_of_mem _ hk)},?_⟩
  exact post.keepAfter _ List.mem_cons_self

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
