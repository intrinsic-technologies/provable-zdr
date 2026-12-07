import ProvableZdr.Llama2c.MapWeights.Live
import ProvableZdr.Llama2c.Launch.StateSlot

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Mallocng Composition Concrete Llama2c.Main.BuildTokenizerSampler Musl.Stdio

/-- Only the three static streams need byte protection for the pristine
    predicate. The mapper writes elsewhere in main's frame. -/
theorem Returned.pristine {p o rs l s z} (post : Returned p o rs)
    (entry : p.outer.mem = s.external) (exitStore : o.store = z.external)
    (streams : ∀ f ∈ ([stdin,stdout,stderr] : List (BitVec 64)), (f,fileBytes) ∈ keep p)
    (old : Pristine l s) : Pristine l z := by
  have pipes := post.permissions.pipes
  rw [entry,exitStore] at pipes
  have bytes (id) : Spec.Llama2c.pipeBytes z id = Spec.Llama2c.pipeBytes s id := by
    simp only [Spec.Llama2c.pipeBytes,KernelData.pipe?,pipes]
  have frame := post.frame
  rw [entry,exitStore] at frame
  have input := streams stdin (by decide)
  apply old.ofFields (bytes _) (bytes _)
  · exact (FileHeap.fieldKept frame input (by decide : 8+64/8≤fileBytes)).trans
      (old.empty.trans (FileHeap.fieldKept frame input (by decide : 16+64/8≤fileBytes)).symm)
  · intro f hf off ho
    have inside := streams f (List.mem_cons_of_mem _ hf)
    apply FileHeap.fieldKept frame inside
    rcases List.mem_cons.mp ho with rfl | last
    · decide
    · obtain rfl := List.mem_singleton.mp last
      decide

/-- Return the path and fd table at the selected heap. Every output file
    mapping has an input mapping of the same file page at that address. -/
theorem Live.checkpointFiles {p g J m l s z H base} (live : Live p g J m)
    (entry : p.outer.mem = s.external) (exitStore : m = z.external)
    (old : CheckpointFiles l H s base)
    (cell : (base+16,8) ∈ keep p)
    (path : (memLoad s.external (base+16) 64,8) ∈ keep p) :
    CheckpointFiles l J z base := by
  have fr := live.frame
  rw [entry,exitStore] at fr
  have ptr : memLoad z.external (base+16) 64 = memLoad s.external (base+16) 64 := by
    simpa [field] using FileHeap.fieldKept fr cell (by decide : 0+64/8≤8)
  have byte (i : Nat) (bound : i+1 ≤ 8) :=
    FileHeap.fieldKept fr path (off := i) (bits := 8) bound
  obtain ⟨_,b0,b1,b2,high,lim,_⟩ := old.path
  have hole := live.perms.zero
  have mappings := live.perms.fileMappings
  have k := live.kernel
  rw [entry,exitStore] at hole mappings k
  refine ⟨?_, k.descriptor (.inl ⟨_,rfl⟩) old.modelFd, k.fileTable ▸ old.freeFd, ?_,hole.trans old.zero⟩
  · unfold ParsedPath; rw [ptr]
    have member : (memLoad s.external (base+16) 64,8) ∈ callKeep p := List.mem_append_left _ path
    have off := live.heap.keepOff _ member
    refine ⟨exitStore ▸ live.heap.keepMapped _ member,?_,?_,?_,high,lim,?_⟩
    · simpa [field] using (byte 0 (by decide)).trans (by simpa [field] using b0)
    · exact (byte 1 (by decide)).trans b1
    · exact (byte 2 (by decide)).trans b2
    · intro range h
      rcases List.mem_cons.mp h with rfl | h
      · exact off.2.1
      · obtain ⟨region,member,rfl⟩ := List.mem_map.mp h
        exact off.1 region member
  · intro x mp pg found file
    obtain ⟨before,at_,kind⟩ := mappings x mp pg found file
    exact old.unmapped x before pg at_ kind

end ProvableZdr.Llama2c.MapWeights
