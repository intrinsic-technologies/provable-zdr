import ProvableZdr.Llama2c.Musl.Stdio.FdopenInitialize
import ProvableZdr.Llama2c.Musl.Stdio.ListAddEffect

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev insertPC : Ptr := 0x40ecc9
abbrev listMem (c : Call) (m : KernelData) := memStore m (childSlot c) insertPC

def cellAddr (c : Call) (p old : Ptr) : ListAdd.Cell → Ptr
  | .ret => childSlot c | .bx => childSlot c-8 | .link => childSlot c-16 | .inner => childSlot c-32
  | .head => ListAdd.head | .next => p+112 | .prev => old+104

structure ListRoom (c : Call) (p old : Ptr) (m : KernelData) : Prop where
  read : ∀ i : ListAdd.Cell, i.Valid old → Readable m (cellAddr c p old i) 8
  write : ∀ i : ListAdd.Cell, i.Valid old → Writable code m (cellAddr c p old i) 8
  apart : ∀ i j : ListAdd.Cell, i.Valid old → j.Valid old → i≠j → Apart m (cellAddr c p old i) 8 (cellAddr c p old j) 8
  head : memLoad m ListAdd.head 64=old
  need : Readable m ListAdd.need 1 ∧ memLoad m ListAdd.need 8=0
  lock : Readable m ListAdd.lock 4 ∧ memLoad m ListAdd.lock 32=0
  needApart : ∀ i : ListAdd.Cell, i.Valid old → Apart m ListAdd.need 1 (cellAddr c p old i) 8
  lockApart : ∀ i : ListAdd.Cell, i.Valid old → Apart m ListAdd.lock 4 (cellAddr c p old i) 8
  footerApart : ∀ i : Slot, i.val≤3 → ∀ j : ListAdd.Cell, j.Valid old → Apart m (slot c i) 8 (cellAddr c p old j) 8

theorem listAddr {c p old child} (arg : ListAdd.file child=p) (sp : child.rsp=childSlot c) (i : ListAdd.Cell) :
    i.addr child old=cellAddr c p old i := by cases i <;> simp only [ListAdd.Cell.addr,cellAddr,arg,sp]

theorem ListRoom.child {c p old m} (g : ListRoom c p old m) {child : Call} (arg : ListAdd.file child=p)
    (sp : child.rsp=childSlot c) (mem : child.mem=listMem c m) : ListAdd.Room child old := by
  have f := KeptBytes.store m (childSlot c) insertPC
  have ret : ListAdd.Cell.Valid old .ret := by simp [ListAdd.Cell.Valid]
  have pc : child.ret=insertPC := by
    change memLoad child.mem child.rsp 64=_; rw [sp,mem]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (g.write .ret ret)
  refine ⟨⟨?_,by rw [pc]; decide⟩,?_,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · rw [mem,sp]; exact f.readable (g.read .ret ret)
  · intro i live; rw [mem,listAddr arg sp]; exact f.readable (g.read i live)
  · intro i live _; rw [mem,listAddr arg sp]; exact f.writable (g.write i live)
  · intro i j vi vj ne; rw [mem,listAddr arg sp,listAddr arg sp]; exact Apart.of_space' f.space (g.apart i j vi vj ne)
  · rw [mem]; exact (f.load (n:=64) (g.read .head (by simp [ListAdd.Cell.Valid])).1
      (by intro _ hx; obtain rfl := List.mem_singleton.mp hx; exact g.apart .head .ret (by simp [ListAdd.Cell.Valid]) ret (by decide))).trans g.head
  · rw [mem]; exact f.readable g.need.1
  · rw [mem]; exact (f.load g.need.1.1 (by intro _ hx; obtain rfl := List.mem_singleton.mp hx; exact g.needApart .ret ret)).trans g.need.2
  · rw [mem]; exact f.readable g.lock.1
  · rw [mem]; exact (f.load g.lock.1.1 (by intro _ hx; obtain rfl := List.mem_singleton.mp hx; exact g.lockApart .ret ret)).trans g.lock.2
  · intro i vi; rw [mem,listAddr arg sp]; exact Apart.of_space' f.space (g.needApart i vi)
  · intro i vi; rw [mem,listAddr arg sp]; exact Apart.of_space' f.space (g.lockApart i vi)

theorem Footer.kept {c m k xs} (q : Footer c m) (keep : KeptBytes m k xs)
    (apart : ∀ i : Slot, i.val≤3 → ∀ w∈xs, Apart m (slot c i) 8 w.1 w.2) : Footer c k := by
  have saved (i : Slot) (hi : i.val≤3) := keep.load (n:=64) (q.read i hi).1 (apart i hi)
  have pc := saved 0 (by decide); simp only [slot,Fin.val_zero,Nat.mul_zero,BitVec.sub_zero] at pc
  exact ⟨fun i hi => keep.readable (q.read i hi),pc.trans q.pc,(saved 1 (by decide)).trans q.r12,
    (saved 2 (by decide)).trans q.bp,(saved 3 (by decide)).trans q.bx⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
