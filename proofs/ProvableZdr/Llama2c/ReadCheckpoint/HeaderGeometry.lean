import ProvableZdr.Llama2c.ReadCheckpoint.HeaderRoom
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegular
import ProvableZdr.Llama2c.ReadCheckpoint.RegularFileRoom

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

namespace HeaderRoom
variable {c : Call} {above : Nat} (h : HeaderRoom c above)
include h

omit h in
theorem ofHeap {E H tp keep s phase} (g : StdioLayout E tp c.rsp 2208 above)
    (heap : HeapHere E H tp keep c.mem c.rsp 2208 above)
    (stdio : StdioInv s (FileHeap.owns H) [⟨Fread.fp c,.checkpoint⟩] phase c.mem)
    (top : 8 ≤ above) (lo : c.rsp.toNat+8 ≤ (Fread.dst c).toNat)
    (hi : (Fread.dst c).toNat+(Fread.size c).toNat ≤ c.rsp.toNat+above)
    (wr : Writable code c.mem (Fread.dst c) (Fread.size c).toNat) : HeaderRoom c above := by
  obtain ⟨_,own,rep,_⟩ := stdio.heapFiles ⟨Fread.fp c,.checkpoint⟩ (by simp)
  exact ⟨heap.window,top,rep,(FileHeap.allocationAccess heap.inv own).1,alloc_foreign heap.inv own g.stackForeign,
    lo,hi,wr⟩

theorem regularRoom : RegularFileRoom c above .checkpoint :=
  RegularFileRoom.ofStack h.window h.top (.inl rfl) h.rep h.allocated h.offStack h.destLow h.destHigh h.destWrite

theorem entry (items : word c.args 2=1) (positive : Fread.size c ≠ 0) : Fread.Entry c :=
  h.regularRoom.entry items positive

theorem prefixBounds :
    (Fread.first c=0 ∧ (Fread.takeCount c).toNat=0) ∨
    ((Fread.fp c).toNat+240 ≤ (Fread.first c).toNat ∧
      (Fread.first c).toNat+(Fread.takeCount c).toNat ≤ (Fread.fp c).toNat+1264) := h.regularRoom.prefixBounds

theorem reads (a : Fread.Region) : Readable c.mem (a.range c).1 (a.range c).2 := h.regularRoom.reads a

theorem layout : Fread.Layout c c.mem := h.regularRoom.layout

end HeaderRoom
end ProvableZdr.Llama2c.ReadCheckpoint
