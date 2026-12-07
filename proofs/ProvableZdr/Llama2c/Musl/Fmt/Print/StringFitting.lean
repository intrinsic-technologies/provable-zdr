import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFittingCopy
import ProvableZdr.Llama2c.Musl.Fmt.Print.FittingWriter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio StackWords Fwritex

/-- The FILE header, callback stack and fitting slice of the buffer each
have their own geometry. -/
structure StringFittingRoom (c : Call) extends Fitting c where
  noFlush : ¬ ((lineMode c (setup c)).msb=false ∧ lineCount c≠0)
  ret : c.Returnable
  df : c.args[22].get 1=0
  window : CopyWindow c.mem (src c) (currentPos c) (count c) (childSlot c)
  buffer : Apart c.mem (currentPos c) (count c).toNat (fp c) fileBytes
  stack : ∀ i : Fwritex.Slot, Apart c.mem (slot c i) 8 (currentPos c) (count c).toNat

private theorem stringTail {c v} (g : StringFittingRoom c) (r : Registers c v)
    (cursor : word v 7=currentPos c) (n : word v 14=count c) :
    ∃ o, ExecWithin image (Memcpy.bound (count c).toNat+12) (Fwritex.block 4 Fn.__fwritex.b4 v (setup c)) o ∧
      CopyPost c (setup c) (src c) (currentPos c) (count c) o := by
  have init := setupFrame c
  have geo := g.window.move init
  have room : CopyWindow (setup c) (word v 5) (word v 7) (word v 14) (childSlot c) := by rw [r.source,cursor,n]; exact geo
  obtain ⟨w,k,step,copy⟩ := stringFittingCopy room r.sp (r.df ▸ g.df) []
  have stores := copy.frame
  rw [cursor,n] at stores
  have geom := g.entry.file
  have file := WriteRequest.fileAccessOfSpace geom (init.trans stores).space
  have old : writePos c k=currentPos c := by
    apply stores.load (n:=64) (init.readable (geom.readAt 40 8 (by decide) (by decide))).1
    intro w hw
    apply Apart.of_space' init.space
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact (geom.apartFrame (g.entry.apart 6) 40 8 (by decide) (by decide)).symm
    · exact (geom.apartFrame g.buffer 40 8 (by decide) (by decide)).symm
  obtain ⟨u,update,val,sp,high,ctrl,delta,pos⟩ := writeCursor (copy.saved.2.2.1.trans r.file) file []
  have all := stores.trans delta
  have slots := g.entry.exitSetup g.ret
  have final := slots.kept all (by
    intro i hi w hw
    apply Apart.of_space' init.space
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact g.entry.room.apart i 6 (by intro eq; subst i; contradiction)
    · exact g.stack i
    · exact geom.apartFrame (g.entry.apart i) 40 8 (by decide) (by decide))
  obtain ⟨o,end_,abi,rax,mem⟩ := finish final (sp.trans copy.sp) (high.trans (copy.saved.2.2.2.2.2.1.trans r.high))
    (ctrl.trans (copy.saved.2.2.2.2.2.2.trans r.ctrl))
  have path := (step.trans (StepsLe.blockAt Fwritex.lookup update (by decide : max 1 (Fn.__fwritex.counts 5).length≤2))).exec end_
  refine ⟨o,path.mono (by rw [n]; omega),abi,rax.trans (val.trans (copy.saved.2.2.2.1.trans r.len)),mem ▸ all,?_,?_⟩
  · rw [mem,pos,old,copy.saved.2.2.2.2.1,n]
  · intro i hi
    have b := copy.bytes i (n ▸ hi)
    rw [cursor,r.source] at b
    have low := g.window.dest.1
    have addr := toNat_add_ofNat low hi
    rw [mem]
    apply (delta.bytes _ (by omega) ?_).trans b
    intro q h; obtain rfl := List.mem_singleton.mp h
    have away := geom.apartFrame g.buffer 40 8 (by decide) (by decide)
    exact Apart.of_space' (init.trans stores).space ((away.symm.sub low (by omega) (by omega)).symm)

def stringFittingSpec : FnSpec KernelData :=
  {fittingSpec with pre := fun c v m => c.Holds v m ∧ StringFittingRoom c}

/-- The existing fitting postcondition with a region-local copied buffer.
It includes the setup stores, source bytes, advanced cursor and full count. -/
theorem stringFittingWithin : SatisfiesWithin image "__fwritex" stringFittingSpec (fun c => 10*(count c).toNat+73) := by
  intro c v m pre
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t,w,start,path,r,dst,_⟩ := fittingEntry h.toFitting []
  rw [ite_eq_right h.noFlush] at path
  obtain ⟨x,go,xr,len,ptr⟩ := copyAll r []
  obtain ⟨o,last,post⟩ := stringTail h xr (ptr.trans dst) len
  have walk := (path.trans (StepsLe.blockAt Fwritex.lookup go (by decide : max 1 (Fn.__fwritex.counts 3).length≤1))).exec last
  refine ⟨t,o,start,walk.mono (by unfold Memcpy.bound; dsimp only; omega),post.abi,post.result,
    (setupFrame c).trans post.frame,post,post.cursor,?_⟩
  intro i hi; exact (post.bytes i hi).trans (h.sourceByte hi)

end ProvableZdr.Llama2c.Musl.Fmt.Print
