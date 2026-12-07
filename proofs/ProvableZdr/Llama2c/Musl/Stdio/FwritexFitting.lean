import ProvableZdr.Llama2c.Musl.Stdio.FwritexLineEntry
import ProvableZdr.Llama2c.Musl.Stdio.FwritexCopyReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev currentPos (c : Call) := writePos c (setup c)
abbrev fittingWrites (c : Call) := setupWrites c++copyTailWrites c (currentPos c) (count c)

structure FittingRoom (c : Call) extends Fitting c where
  noFlush : ¬ ((lineMode c (setup c)).msb=false ∧ lineCount c≠0)
  ret : c.Returnable
  df : c.args[22].get 1=0
  copy : CopyRoom c c.mem (currentPos c) (src c) (count c).toNat
  buffer : Apart c.mem (currentPos c) (count c).toNat (fp c) fileBytes
  stack : ∀ i : Slot, Apart c.mem (slot c i) 8 (currentPos c) (count c).toNat

theorem FittingRoom.tail {c} (h : FittingRoom c) : TailRoom c (setup c) (src c) (currentPos c) (count c) := by
  have view := (setupFrame c).space
  have after := WriteRequest.fileAccessOfSpace h.entry.file view
  refine ⟨after,h.entry.exitSetup h.ret,h.copy.move (setupFrame c),?_,?_⟩
  · intro i hi w hw
    apply Apart.of_space' view
    simp only [copyTailWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact h.entry.room.apart i 6 (by intro eq; subst i; contradiction)
    · exact h.stack i
    · exact h.entry.file.apartFrame (h.entry.apart i) 40 8 (by decide) (by decide)
  · intro w hw
    apply Apart.of_space' view
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact (h.entry.file.apartFrame (h.entry.apart 6) 40 8 (by decide) (by decide)).symm
    · exact (h.entry.file.apartFrame h.buffer 40 8 (by decide) (by decide)).symm

structure FittingPost (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop where
  abi : c.Returns o
  count : word o.values 0=Fwritex.count c
  frame : KeptBytes c.mem o.store (fittingWrites c)
  copy : CopyPost c (setup c) (src c) (currentPos c) (Fwritex.count c) o
  cursor : writePos c o.store=currentPos c+Fwritex.count c
  bytes : ∀ i<(Fwritex.count c).toNat, memByte o.store (currentPos c+BitVec.ofNat 64 i)=memByte c.mem (src c+BitVec.ofNat 64 i)

def fittingSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ FittingRoom c
  post := FittingPost

/-- The entire fitting no-flush call, including the initial __towrite
when wend was zero and the scan of every byte on a line-buffered FILE. -/
theorem fittingWithin : SatisfiesWithin image "__fwritex" fittingSpec (fun c => 10*(count c).toNat+73) := by
  intro c v m pre
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  change Call at c
  obtain ⟨t,w,start,path,r,dst,_⟩ := fittingEntry h.toFitting []
  rw [ite_eq_right h.noFlush] at path
  obtain ⟨x,go,xr,len,ptr⟩ := copyAll r []
  obtain ⟨o,last,post⟩ := copyReturn h.tail (xr.df ▸ h.df) xr.sp xr.file xr.len xr.source (ptr.trans dst) len xr.high xr.ctrl
  have walk := (path.trans (StepsLe.blockAt lookup go (by decide : max 1 (Fn.__fwritex.counts 3).length≤1))).exec last
  refine ⟨t,o,start,walk.mono (by unfold Memcpy.bound; dsimp only; omega),post.abi,post.result,(setupFrame c).trans post.frame,post,post.cursor,?_⟩
  intro i hi; exact (post.bytes i hi).trans (h.sourceByte hi)

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
