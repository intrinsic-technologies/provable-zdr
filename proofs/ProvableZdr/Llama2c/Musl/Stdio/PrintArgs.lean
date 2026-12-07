import ProvableZdr.Llama2c.Musl.Stdio.PrintCall

namespace ProvableZdr.Llama2c.Musl.Stdio.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure VaList (c : Call) (x : Bool) (m : KernelData) : Prop where
  gpOffset : memLoad m (ap c) 32=gp x
  fpOffset : memLoad m (fpSlot c) 32=48
  overflowArea : memLoad m (slot c (25 : Slot)) 64=c.rsp+8
  registerArea : memLoad m (slot c (24 : Slot)) 64=saveArea c

theorem Entry.firstApart {c} (h : Entry c) (j : Slot) (ne : (26 : Slot)≠j) :
    Apart c.mem (ap c) 4 (slot c j) 8 :=
  ((h.room.apart 26 j ne).symm.sub (h.room.read 26).1 (Nat.le_refl _) (by omega)).symm

theorem Entry.secondApart {c} (h : Entry c) (j : Slot) (ne : (26 : Slot)≠j) :
    Apart c.mem (fpSlot c) 4 (slot c j) 8 := by
  apply Apart.symm
  apply (h.room.apart 26 j ne).symm.sub (h.room.read 26).1
  · rw [h.fpAddr]; unfold ap; omega
  · rw [h.fpAddr]; unfold ap; omega

/-- Read back the actual SysV va_list handed to vfprintf by either public
wrapper. The integer cursor skips one named argument in printf and two in fprintf. -/
theorem Child.vaList {c x inner} (h : Entry c) (child : Child c x inner) : VaList c x inner.mem := by
  rw [child.memory]
  let fr := save_kept c (registerSpills c x) c.mem
  let a := KeptBytes.store (pushed c x) (ap c) (gp x)
  let b := KeptBytes.store (headerA c x) (slot c (25 : Slot)) (c.rsp+8)
  let d := KeptBytes.store (headerB c x) (fpSlot c) (48 : BitVec 32)
  let e := KeptBytes.store (headerC c x) (slot c (24 : Slot)) (saveArea c)
  let f := KeptBytes.store (header c x) (childSlot c) (returnPC x)
  have eq1 := (fr.trans a).space
  have eq2 := ((fr.trans a).trans b).space
  have eq3 := (((fr.trans a).trans b).trans d).space
  have eq4 := ((((fr.trans a).trans b).trans d).trans e).space
  refine ⟨?_,?_,?_,?_⟩
  · have first : memLoad (headerA c x) (ap c) 32=gp x :=
      memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (fr.writable h.gpWrite)
    apply Eq.trans (((b.trans d).trans e).trans f |>.load h.gpWrite.1 ?_) first
    intro w hw; simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact Apart.of_space' eq1 (h.firstApart 25 (by decide))
    · exact Apart.of_space' eq1 h.halves
    · exact Apart.of_space' eq1 (h.firstApart 24 (by decide))
    · exact Apart.of_space' eq1 (h.firstApart 28 (by decide))
  · have val : memLoad (headerC c x) (fpSlot c) 32=48 :=
      memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (((fr.trans a).trans b).writable h.fpWrite)
    apply Eq.trans ((e.trans f).load h.fpWrite.1 ?_) val
    intro w hw; simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact Apart.of_space' eq3 (h.secondApart 24 (by decide))
    · exact Apart.of_space' eq3 (h.secondApart 28 (by decide))
  · have val : memLoad (headerB c x) (slot c (25 : Slot)) 64=c.rsp+8 :=
      memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((fr.trans a).writable (h.room.write 25 (by decide)))
    apply Eq.trans (((d.trans e).trans f).load (h.room.read 25).1 ?_) val
    intro w hw; simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact Apart.of_space' eq2 (h.secondApart 25 (by decide)).symm
    · exact Apart.of_space' eq2 (h.room.apart 25 24 (by decide))
    · exact Apart.of_space' eq2 (h.room.apart 25 28 (by decide))
  · have val : memLoad (header c x) (slot c (24 : Slot)) 64=saveArea c :=
      memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((((fr.trans a).trans b).trans d).writable (h.room.write 24 (by decide)))
    apply Eq.trans (f.load (h.room.read 24).1 ?_) val
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' eq4 (h.room.apart 24 28 (by decide))

end ProvableZdr.Llama2c.Musl.Stdio.Print
