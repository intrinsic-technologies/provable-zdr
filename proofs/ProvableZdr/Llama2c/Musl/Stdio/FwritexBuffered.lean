import ProvableZdr.Llama2c.Musl.Stdio.FwritexBufferedEntry
import ProvableZdr.Llama2c.Musl.Stdio.FwritexReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev copyWrites (c : Call) : List Range := [(childSlot c,8),(initialPos c,(count c).toNat)]
abbrev bufferedWrites (c : Call) := ranges c (spills c) ++ copyWrites c ++ [(fp c+40,8)]

structure BufferedPost (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop where
  abi : c.Returns o
  count : word o.values 0=Fwritex.count c
  frame : KeptBytes c.mem o.store (bufferedWrites c)
  position : writePos c o.store=initialPos c+Fwritex.count c
  bytes : ∀ i < (Fwritex.count c).toNat, memByte o.store (initialPos c+BitVec.ofNat 64 i)=memByte c.mem (src c+BitVec.ofNat 64 i)

def bufferedSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ BufferedRoom c
  post := BufferedPost

private theorem keepSlots {c} (h : BufferedRoom c) :
    ∀ i : Slot, i.val≤5 → ∀ w∈copyWrites c, Apart (pushed c) (slot c i) 8 w.1 w.2 := by
  intro i hi w hw
  apply Apart.of_space' (pushFrame c).space
  rcases List.mem_cons.mp hw with rfl|hw
  · exact h.entry.room.apart i 6 (by intro eq; subst i; contradiction)
  · obtain rfl := List.mem_singleton.mp hw; exact h.destApart i

private theorem keepCursor {c} (h : BufferedRoom c) : ∀ w∈copyWrites c, Apart (pushed c) (fp c+40) 8 w.1 w.2 := by
  intro w hw
  apply Apart.of_space' (pushFrame c).space
  rcases List.mem_cons.mp hw with rfl|hw
  · exact (h.entry.file.apartFrame (h.entry.apart 6) 40 8 (by decide) (by decide)).symm
  · obtain rfl := List.mem_singleton.mp hw; exact (h.entry.file.apartFrame h.destFile 40 8 (by decide) (by decide)).symm

/-- The oriented buffered branch of __fwritex, including the full
line-buffer scan for an LF-free source and the actual nested memcpy. -/
theorem bufferedWithin : SatisfiesWithin image "__fwritex" bufferedSpec (fun c => 10*(count c).toNat+50) := by
  intro c args m hp
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  change Call at c
  obtain ⟨t,v,enter,front,r,amount,dest⟩ := bufferedEntry h []
  have geometry := h.copy.move (pushFrame c)
  have room : CopyRoom c (pushed c) (word v 7) (word v 5) (word v 14).toNat := by rwa [dest,r.source,amount]
  obtain ⟨w,k,copyPath,copied⟩ := copy room r.sp (r.df ▸ h.direction) []
  have fileP : word w 12=fp c := copied.saved.2.2.1.trans r.file
  have total : word w 13=count c := copied.saved.2.2.2.1.trans r.len
  have added : word w 14=count c := copied.saved.2.2.2.2.1.trans amount
  have stores := copied.frame
  change KeptBytes (pushed c) k [(childSlot c,8),(word v 7,(word v 14).toNat)] at stores
  rw [dest,amount] at stores
  have all := (pushFrame c).trans stores
  have file := WriteRequest.fileAccessOfSpace h.entry.file all.space
  have old : writePos c k=initialPos c := (stores.load (n:=64) (h.entry.file.readAt 40 8 (by decide) (by decide)).1
    (keepCursor h)).trans (pushedField h.entry 40 64 (by decide) (by decide))
  obtain ⟨u,update,rax,sp,high,ctrl,last,position⟩ := writeCursor fileP file []
  have exit := (ExitFrame.pushed h.entry h.ret).kept stores (keepSlots h)
  have final := exit.kept last (by
    intro i _ q hq; obtain rfl := List.mem_singleton.mp hq
    exact Apart.of_space' all.space (h.entry.file.apartFrame (h.entry.apart i) 40 8 (by decide) (by decide)))
  have done_ := finish final (sp.trans copied.sp) (high.trans (copied.saved.2.2.2.2.2.1.trans r.high))
    (ctrl.trans (copied.saved.2.2.2.2.2.2.trans r.ctrl))
  obtain ⟨o,epilogue,abi,val,mem⟩ := done_
  have path := ((front.trans copyPath).trans (StepsLe.blockAt lookup update (by decide : max 1 (Fn.__fwritex.counts 5).length≤2))).exec epilogue
  refine ⟨t,o,enter,path.mono ?_,abi,val.trans (rax.trans total),mem ▸ all.trans last,?_,?_⟩
  · dsimp only; rw [amount]; unfold Memcpy.bound; omega
  · rw [mem,position,old,added]
  · intro i hi
    have low := h.copy.dest.1
    have addr := toNat_add_ofNat low hi
    have byte := copied.bytes i (amount ▸ hi)
    rw [dest,r.source] at byte
    rw [mem]
    apply (last.bytes _ (by omega) ?_).trans (byte.trans (h.pushedSource hi))
    intro q hq; obtain rfl := List.mem_singleton.mp hq
    have region := h.entry.file.apartFrame h.destFile 40 8 (by decide) (by decide)
    exact Apart.of_space' all.space ((region.symm.sub low (by omega) (by omega)).symm)

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
