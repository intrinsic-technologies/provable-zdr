import ProvableZdr.Gate.TraceProofs.CheckpointHistory
import LinuxUserProofs.Process.FileAllocation

/-! Apply the completed checkpoint writer and the solo prefix to the LinuxUser mmap installation. -/
namespace ProvableZdr.Gate.Proof.Frame

open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUser.Syscalls.Memory

/-- The complete space-table frame and the common page witnesses after a file mapping. -/
structure CheckpointUpdate (j s : KernelData) (ji si : AddressSpaceId) (size : Nat) (left : VM.FilePageMap)
    (u v : KernelData) : Prop where
  jointTables : u = {j with spaces := u.spaces}
  soloTables : v = {s with spaces := v.spaces}
  jointFile : u.fileSystem.contents.get? 7 = some (.known size left)
  images : ∃ (right : VM.FilePageMap) (rho : PageRenaming) (a b : AddressSpace),
    v.fileSystem.contents.get? 7 = some (.known size right) ∧ u.space? ji = some a ∧ v.space? si = some b ∧
    ChildSpace rho a b u.backing v.backing ∧ FilePagesMatch rho size left right u.backing v.backing ∧
    PtesAllocated a u.backing ∧ PtesAllocated b v.backing

theorem CheckpointUpdate.spaceUpdate {j s ji si n left u v} (h : CheckpointUpdate j s ji si n left u v) :
    SpaceUpdatePair j s ji si u v := by
  obtain ⟨_,rho,a,b,_,ar,br,space,_,ja,sa⟩ := h.images
  exact ⟨h.jointTables.trans (by rw [h.jointTables]),h.soloTables.trans (by rw [h.soloTables]),
    a,b,rho,ar,br,space,ja,sa⟩

/-- Installing the private mapping reuses the renaming already shared by the inode and the selected PTEs. -/
theorem CheckpointUpdate.install {j s ji si n left} (input : CheckpointUpdate j s ji si n left j s)
    (jointFile : InodeAllocated j 7) (soloFile : InodeAllocated s 7)
    (args : Mmap.Arguments) (addr : Nat) (mayWrite : Bool) :
    CheckpointUpdate j s ji si n left
      (Mmap.mapFilePages j ji args 7 addr mayWrite ⟨0,Nat.zero_le _⟩)
      (Mmap.mapFilePages s si args 7 addr mayWrite ⟨0,Nat.zero_le _⟩) := by
  obtain ⟨right,rho,a,b,sfile,jrow,srow,child,file,ja,sa⟩ := input.images
  obtain ⟨jte,ste,a',b',ar,br,h,ha,hb⟩ := child.mapFilePages_zero jrow srow ja sa input.jointFile sfile
    (jointFile input.jointFile) (soloFile sfile) file args addr mayWrite
  refine ⟨jte,ste,?_,right,rho,a',b',?_,ar,br,h,?_,ha,hb⟩
  · rw [jte]; exact input.jointFile
  · rw [ste]; exact sfile
  · rw [jte,ste]; exact file

/-- Existing file and PTE rows yield the overlap premise of the next mmap. -/
theorem CheckpointUpdate.aliases {j s ji si n left u v a b right}
    (h : CheckpointUpdate j s ji si n left u v) (jrow : u.space? ji = some a)
    (srow : v.space? si = some b) (file : v.fileSystem.contents.get? 7 = some (.known n right)) :
    FileAliases a b n left right := by
  obtain ⟨ps,r,x,y,row,ar,br,space,matched,_,_⟩ := h.images
  cases Option.some.inj (row.symm.trans file)
  obtain rfl := Option.some.inj (ar.symm.trans jrow)
  obtain rfl := Option.some.inj (br.symm.trans srow)
  exact FileAliases.of_common space matched

end ProvableZdr.Gate.Proof.Frame
