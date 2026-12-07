import ProvableZdr.Llama2c.Musl.Stdio.FwritexReturn
import ProvableZdr.Llama2c.Musl.Stdio.WriteResumeFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev copyTailWrites (c : Call) (dst len : Ptr) : List Range := [(childSlot c,8),(dst,len.toNat)]++[(fp c+40,8)]

structure TailRoom (c : Call) (m : KernelData) (from_ dst len : Ptr) : Prop where
  file : FileAccess m (fp c)
  exit : ExitFrame c m
  copy : CopyRoom c m dst from_ len.toNat
  slots : ∀ i : Slot, i.val≤5 → ∀ w∈copyTailWrites c dst len, Apart m (slot c i) 8 w.1 w.2
  cursor : ∀ w∈([(childSlot c,8),(dst,len.toNat)] : List Range), Apart m (fp c+40) 8 w.1 w.2

structure CopyPost (c : Call) (m : KernelData) (from_ dst len : Ptr) (o : CFG.Output Value KernelData Reg.count) : Prop where
  abi : c.Returns o
  result : word o.values 0=count c
  frame : KeptBytes m o.store (copyTailWrites c dst len)
  cursor : writePos c o.store=writePos c m+len
  bytes : ∀ i<len.toNat, memByte o.store (dst+BitVec.ofNat 64 i)=memByte m (from_+BitVec.ofNat 64 i)

/-- The shared machine suffix from the memcpy call to RET. It handles an
arbitrary source offset and length while R13 keeps the original total. -/
theorem copyReturn {c v m from_ dst len} (geom : TailRoom c m from_ dst len) (df : v[22].get 1=0)
    (sp : word v 4=c.rsp-40) (file : word v 12=fp c) (total : word v 13=count c)
    (source : word v 5=from_) (dest : word v 7=dst) (length : word v 14=len)
    (high : word v 15=word c.args 15) (ctrl : savedControls v=savedControls c.args) :
    ∃ o, ExecWithin image (Memcpy.bound len.toNat+12) (block 4 Fn.__fwritex.b4 v m) o ∧ CopyPost c m from_ dst len o := by
  have room : CopyRoom c m (word v 7) (word v 5) (word v 14).toNat := by rw [dest,source,length]; exact geom.copy
  obtain ⟨w,k,copyPath,copied⟩ := copy room sp df []
  have stores := copied.frame
  rw [dest,length] at stores
  have file' := WriteRequest.fileAccessOfSpace geom.file stores.space
  have old : writePos c k=writePos c m := stores.load (n:=64) (geom.file.readAt 40 8 (by decide) (by decide)).1 geom.cursor
  obtain ⟨u,update,rax,sp',high',ctrl',last,position⟩ := writeCursor (copied.saved.2.2.1.trans file) file' []
  have all := stores.trans last
  have final := geom.exit.kept all (by simpa only [copyTailWrites] using geom.slots)
  obtain ⟨o,epilogue,abi,val,mem⟩ := finish final (sp'.trans copied.sp) (high'.trans (copied.saved.2.2.2.2.2.1.trans high))
    (ctrl'.trans (copied.saved.2.2.2.2.2.2.trans ctrl))
  have path := (copyPath.trans (StepsLe.blockAt lookup update (by decide : max 1 (Fn.__fwritex.counts 5).length≤2))).exec epilogue
  refine ⟨o,path.mono (by rw [length]; omega),abi,val.trans (rax.trans (copied.saved.2.2.2.1.trans total)),mem ▸ all,?_,?_⟩
  · rw [mem,position,old,copied.saved.2.2.2.2.1,length]
  · intro i hi
    have low := geom.copy.dest.1
    have addr := toNat_add_ofNat low hi
    have b := copied.bytes i (length ▸ hi)
    rw [dest,source] at b
    rw [mem]
    apply (last.bytes _ (by omega) ?_).trans b
    intro q hq; obtain rfl := List.mem_singleton.mp hq
    have away : Apart m (fp c+40) 8 dst len.toNat := geom.cursor (dst,len.toNat) (by simp)
    exact Apart.of_space' stores.space ((away.sub low (by omega) (by omega)).symm)

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
