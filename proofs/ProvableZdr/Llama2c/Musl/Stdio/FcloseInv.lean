import ProvableZdr.Llama2c.Musl.Stdio.FcloseCut
import ProvableZdr.Llama2c.Musl.Stdio.FcloseStatic

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Persistent {a files left} (cut : Cut a files left) : Prop where
  heap : Geometry a
  statics : StaticRoom a
  links : CutEdges cut
  fields : ∀ f∈left, ∀ offset bits, (offset,bits)∈repWords →
    Retained a (f.ptr+BitVec.ofNat 64 offset) (bits/8)

theorem Persistent.heapFile {a files left s phase o rs tid H'} {cut : Cut a files left} (g : Persistent cut)
    (inv : StdioInv s (FileHeap.owns a.H) files phase a.caller.mem) (out : Outcome a tid o rs) (r : Ready a)
    (view : FreeView a o.store H') (f : OpenFileSlot) (hf : f∈left) :
    (f.kind=.checkpoint ∨ f.kind=.tokenizer) ∧ FileHeap.owns H' o.store f.ptr allocationBytes ∧ FileRep o.store f.ptr f.kind ∧
      DescriptorIs o.store f.kind.fd (f.kind.target s.pty s.ckpt s.tok) := by
  obtain ⟨old,ne,kind⟩ := cut.member inv hf
  obtain ⟨regular,owned,rep,desc⟩ := inv.heapFiles f old
  have has := (view.owns _ _).mpr ⟨owned,ne⟩
  obtain ⟨rd,wr,br,bw⟩ := view.heapAccess g.heap has
  have diff : f.kind.fd≠(BitVec.ofNat 32 a.kind.fd).toNat := by
    rcases regular with fkind|fkind <;> rcases r.regular with akind|akind <;> simp_all [FileKind.fd]
  refine ⟨regular,has,?_,out.descriptor r desc diff (FileHeap.kindStatic _ _ _ _)⟩
  apply rep.words rd wr (by rcases regular with h|h <;> rw [h] <;> exact br)
    (by rcases regular with h|h <;> rw [h] <;> exact bw)
  intro off bits inside
  have fits := repWordsFit _ inside
  have low := rep.readable.1
  have addr := toNat_add_ofNat low (show off<fileBytes by omega)
  apply out.field (len:=allocationBytes) (.inr ⟨owned,ne,rfl⟩) ?_ (by rw [addr]; omega) (g.fields f hf off bits inside)
  exact Nat.le_trans fits.2 (by decide)

/-- The public fclose invariant removes exactly the selected node. All
survivors retain their FILE representations, ownership and descriptors. -/
theorem Outcome.preserve {a files left s phase o rs tid} {cut : Cut a files left} (out : Outcome a tid o rs)
    (r : Ready a) (g : Persistent cut) (inv : StdioInv s (FileHeap.owns a.H) files phase a.caller.mem) :
    ∃ H', FreeAt a tid o rs H' ∧ FreeView a o.store H' ∧ StdioInv s (FileHeap.owns H') left phase o.store := by
  obtain ⟨H',actual,view⟩ := out.geometry g.heap
  have tty : o.store.tty? s.pty=a.caller.mem.tty? s.pty := by unfold KernelData.tty?; rw [out.tty]
  have input (off bits : Nat) (h : (off,bits)∈repWords) := g.statics.field out (by decide : (stdin,FileKind.stdin)∈statics) inv.staticIn off bits h
  have count (p k) (h : (p,k)∈statics) (rep : FileRep a.caller.mem p k) : pending o.store p=pending a.caller.mem p := by
    unfold pending; rw [g.statics.field out h rep 40 64 (by decide),g.statics.field out h rep 56 64 (by decide)]
  have cell {p bits} (mem : (p,bits)∈Refill.globalWords) (ne : p≠ListAdd.head) (rd : Readable a.caller.mem p (bits/8)) :
      Readable o.store p (bits/8) ∧ memLoad o.store p bits=memLoad a.caller.mem p bits :=
    ⟨view.read _ _ (g.statics.globals _ _ mem) rd,g.statics.cell out mem ne⟩
  have thread := cell (by decide : (0x417361,8)∈Refill.globalWords) (by decide) inv.noThreads.1
  have locks := cell (by decide : (0x417363,8)∈Refill.globalWords) (by decide) inv.needLocks.1
  have list := cell (by decide : (0x4177b8,32)∈Refill.globalWords) (by decide) inv.listLock.1
  have head := g.statics.globals 0x4177c0 64 (by decide)
  refine ⟨H',actual,view,g.statics.stream out view (by decide) inv.staticIn,g.statics.stream out view (by decide) inv.staticOut,
    g.statics.stream out view (by decide) inv.staticErr,?_,?_,⟨thread.1,thread.2.trans inv.noThreads.2⟩,
    ⟨locks.1,locks.2.trans inv.needLocks.2⟩,⟨list.1,list.2.trans inv.listLock.2⟩,
    ⟨view.read _ _ head inv.listHead.1,view.write _ _ head inv.listHead.2⟩,cut.links inv out g.links,?_,?_,?_,
    g.heapFile inv out r view,?_,?_,inv.phaseValid,tty ▸ inv.queue,?_,?_,?_⟩
  · intro x hx
    have mem : (x.1,64)∈Refill.globalWords ∧ x.1≠ListAdd.head := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have ref := inv.references x hx
    have same := cell mem.1 mem.2 ref.1; exact ⟨same.1,same.2.trans ref.2⟩
  · intro fd mem
    have smaller : fd<3 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; omega
    have ne : fd≠(BitVec.ofNat 32 a.kind.fd).toNat := by rcases r.regular with t|t <;> rw [t] <;> simp [FileKind.fd] <;> omega
    exact out.descriptor r (inv.staticFds fd mem) ne (.inr (.inl ⟨_,rfl⟩))
  · cases cut <;> simp
  · cases cut <;> simp
  · cases cut <;> simp
  · intro f hf j hj ne
    cases cut <;> simp_all
  · intro f hf reg member
    have has := (g.heapFile inv out r view f hf).2.1
    have low : ∀ x∈staticObjects, x.1.toNat+x.2≤Memory.userLimit := by decide +kernel
    exact view.apartForeign has (g.statics.fixed _ member) (low _ member)
  · rw [input 0 32 (by decide)]; exact inv.eofFlag
  · rw [input 8 64 (by decide),input 16 64 (by decide)]; exact inv.eofDrained
  · have writtenEq : written s o.store=written s a.caller.mem := by unfold written; rw [tty]
    rw [writtenEq,count _ _ (by decide) inv.staticOut,count _ _ (by decide) inv.staticErr]; exact inv.budget

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
