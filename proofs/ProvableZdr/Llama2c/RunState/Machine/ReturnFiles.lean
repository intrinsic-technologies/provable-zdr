import ProvableZdr.Llama2c.RunState.Machine.Globals
import ProvableZdr.Llama2c.RunState.Machine.Files

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng Musl.Stdio Constructor

set_option maxRecDepth 12000

theorem checkpointFilesAtField {l ds H J session} (t : KernelState) (cut : CutState l .state ds H)
    (entry : Entry (callerAt l (atPrefix l ds) H session))
    (memory : MemoryAt (callerAt l (atPrefix l ds) H session) J t.external) :
    CheckpointFiles l J t (reg (atPrefix l ds) .rsp+8) := by
  let s := atPrefix l ds
  let base := reg s .rsp+8
  let c := callAt s
  let path := memLoad s.external (base+16) 64
  have slot : StateSlot l ds H s := cut.extra
  have store := StackWords.save_kept c (savedWords c) c.mem
  have full : KernelPath s.external t.external :=
    appendKernelPath (KernelPath.stores (.refl c.mem) store) memory.kernel
  have perms := (MapWeights.Permissions.kept store).trans memory.permissions
  have fields : BytesKept s.external t.external (retained s base) := fieldBytes entry memory
  have head : (base,216) ∈ retained s base := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have name : (path,8)∈retained s base := by
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ptr : memLoad t.external (base+16) 64 = path := FileHeap.fieldKept fields head (by decide : 16+64/8≤216)
  have kept := keptRangeAtField memory name
  obtain ⟨table,selected,free,above⟩ := slot.freeFd
  refine ⟨?_,descriptorOnPath full slot.modelFd,⟨_,(filesOnPath full).1.trans selected,free,above⟩,
    unmappedOnPath full slot.unmapped,perms.zero.trans slot.zero⟩
  change let p := memLoad t.external (base+16) 64; _
  rw [ptr]
  have slash : memLoad t.external path 8 = memLoad s.external path 8 := by
    simpa [Musl.Stdio.field] using FileHeap.fieldKept fields name (off:=0) (bits:=8) (by decide)
  refine ⟨kept.read,slash.trans slot.path.2.1,
    (FileHeap.fieldKept fields name (off:=1) (bits:=8) (by decide)).trans slot.path.2.2.1,
    (FileHeap.fieldKept fields name (off:=2) (bits:=8) (by decide)).trans slot.path.2.2.2.1,slot.path.2.2.2.2.1,slot.path.pathHigh,?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl|regions
  · exact kept.off.2.1
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp regions
    exact kept.off.1 g hg

end ProvableZdr.Llama2c.RunState.Machine
