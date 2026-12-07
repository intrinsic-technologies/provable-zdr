import ProvableZdr.Llama2c.Musl.Stdio.FdopenLinksInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

def Represented (s : Session) (k : KernelData) (H : Mallocng.HeapState) (f : OpenFileSlot) : Prop :=
  (f.kind=.checkpoint ∨ f.kind=.tokenizer) ∧ FileHeap.owns H k f.ptr allocationBytes ∧ FileRep k f.ptr f.kind ∧
    DescriptorIs k f.kind.fd (f.kind.target s.pty s.ckpt s.tok)

theorem View.oldFile {a o H fs s phase} {list : Before a fs} (v : View a o H) (g : Persistent list)
    (inv : StdioInv s (FileHeap.owns a.H) fs phase a.caller.mem) (f : OpenFileSlot) (hf : f∈fs) : Represented s o.store H f := by
  obtain ⟨regular,owned,rep,desc⟩ := inv.heapFiles f hf
  have has := v.actual.old owned
  obtain ⟨rd,wr⟩ := v.live _ _ has
  have addr : (f.ptr+240).toNat=f.ptr.toNat+240 := toNat_add_ofNat rd.1 (i:=240) (show 240<allocationBytes by decide)
  have sub : f.ptr.toNat+fileBytes≤f.ptr.toNat+allocationBytes := Nat.add_le_add_left (by decide) _
  have end_ : (f.ptr+240).toNat+1024≤f.ptr.toNat+allocationBytes := by rw [addr]; unfold allocationBytes fileBytes ungetBytes bufferBytes; omega
  have br := rd.sub (show f.ptr.toNat≤(f.ptr+240).toNat by omega) end_
  have bw := wr.sub (show f.ptr.toNat≤(f.ptr+240).toNat by omega) end_
  refine ⟨regular,has,?_,v.descriptors _ _ (FileHeap.kindStatic _ _ _ _) desc⟩
  apply rep.words (rd.sub (Nat.le_refl _) sub) (wr.sub (Nat.le_refl _) sub)
    (by rcases regular with h|h <;> rw [h] <;> exact br) (by rcases regular with h|h <;> rw [h] <;> exact bw)
  intro off bits inside
  have fit := repWordsFit _ inside
  have low := rep.readable.1
  have step := toNat_add_ofNat low (show off<fileBytes by omega)
  exact v.fields _ _ _ _ (.inr owned) (Nat.le_trans fit.2 (by decide)) (by rw [step]; omega) (g.fields f hf off bits inside)

theorem View.heapFiles {a o H fs s phase} {list : Before a fs} (v : View a o H) (g : Persistent list)
    (regular : a.kind=.checkpoint ∨ a.kind=.tokenizer) (desc : DescriptorIs o.store a.kind.fd (.file a.inode))
    (target : a.kind.target s.pty s.ckpt s.tok=.file a.inode)
    (inv : StdioInv s (FileHeap.owns a.H) fs phase a.caller.mem) :
    ∀ f∈newFiles a o fs, Represented s o.store H f := by
  intro f hf
  by_cases null : word o.values 0=0
  · simp only [newFiles,null,ite_true] at hf; exact v.oldFile g inv f hf
  · simp only [newFiles,ite_eq_right null,List.mem_cons] at hf
    rcases hf with rfl|h
    · obtain ⟨new,own⟩ := v.actual.opened null
      exact ⟨regular,own,new.rep,target ▸ desc⟩
    · exact v.oldFile g inv f h

/-- Restore the entire stable invariant on both malloc outcomes. The new
node and every previously open FILE belong to the same returned heap. -/
theorem Outcome.preserve {a fs s phase o rs tid} {list : Before a fs} (out : Outcome a o tid rs)
    (original : ∀ v, OpenEntry.Live a.caller true v → ∃ k, Mallocng.HeapInv a.E k a.H) (codeEq : a.E.code=code)
    (regular : a.kind=.checkpoint ∨ a.kind=.tokenizer) (g : Persistent list) (target : a.kind.target s.pty s.ckpt s.tok=.file a.inode)
    (inv : StdioInv s (FileHeap.owns a.H) fs phase a.caller.mem) :
    ∃ H', EndAt a o H' ∧ StdioInv s (FileHeap.owns H') (newFiles a o fs) phase o.store := by
  obtain ⟨H',actual⟩ := out.allocation
  have v := actual.view original codeEq g.instructions
  have tty : o.store.tty? s.pty=a.caller.mem.tty? s.pty := by unfold KernelData.tty?; rw [v.tty]
  have input := v.staticField g (by decide : (stdin,FileKind.stdin)∈Fclose.statics) inv.staticIn
  have count (p k) (h : (p,k)∈Fclose.statics) (rep : FileRep a.caller.mem p k) : pending o.store p=pending a.caller.mem p := by
    unfold pending; rw [v.staticField g h rep 40 64 (by decide),v.staticField g h rep 56 64 (by decide)]
  have cell {p bits} (mem : (p,bits)∈Refill.globalWords) (ne : p≠ListAdd.head) (rd : Readable a.caller.mem p (bits/8)) :
      Readable o.store p (bits/8) ∧ memLoad o.store p bits=memLoad a.caller.mem p bits :=
    ⟨v.perms _ _ (g.globals _ _ mem).1 rd,v.cell g mem ne⟩
  have thread := cell (by decide : (0x417361,8)∈Refill.globalWords) (by decide) inv.noThreads.1
  have locks := cell (by decide : (0x417363,8)∈Refill.globalWords) (by decide) inv.needLocks.1
  have lock := cell (by decide : (0x4177b8,32)∈Refill.globalWords) (by decide) inv.listLock.1
  have head := (g.globals 0x4177c0 64 (by decide)).1
  have links := list.list v g inv
  have heap := v.heapFiles g regular out.2.2.1 target inv
  refine ⟨H',actual,v.staticFile g (by decide) inv.staticIn,v.staticFile g (by decide) inv.staticOut,v.staticFile g (by decide) inv.staticErr,
    ?_,fun fd mem => v.descriptors _ _ (.inr (.inl ⟨_,rfl⟩)) (inv.staticFds fd mem),⟨thread.1,thread.2.trans inv.noThreads.2⟩,
    ⟨locks.1,locks.2.trans inv.needLocks.2⟩,⟨lock.1,lock.2.trans inv.listLock.2⟩,
    ⟨v.perms _ _ head inv.listHead.1,v.writes _ _ head inv.listHead.2⟩,links.1,links.2.1,links.2.2.1,links.2.2.2,
    heap,?_,?_,inv.phaseValid,tty ▸ inv.queue,?_,?_,?_⟩
  · intro x hx
    have mem : (x.1,64)∈Refill.globalWords ∧ x.1≠ListAdd.head := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have ref := inv.references x hx
    have same := cell mem.1 mem.2 ref.1; exact ⟨same.1,same.2.trans ref.2⟩
  · intro f hf j hj ne; exact v.separate _ _ _ _ (heap f hf).2.1 (heap j hj).2.1 ne
  · intro f hf reg member
    have low : ∀ x∈Fclose.staticObjects, x.1.toNat+x.2≤Memory.userLimit := by decide +kernel
    exact v.apart _ _ _ _ (heap f hf).2.1 (g.fixed _ member) (low _ member)
  · rw [input 0 32 (by decide)]; exact inv.eofFlag
  · rw [input 8 64 (by decide),input 16 64 (by decide)]; exact inv.eofDrained
  · have writtenEq : written s o.store=written s a.caller.mem := by unfold written; rw [tty]
    rw [writtenEq,count _ _ (by decide) inv.staticOut,count _ _ (by decide) inv.staticErr]; exact inv.budget

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
