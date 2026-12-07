import ProvableZdr.Llama2c.Musl.Stdio.ModeSearch

namespace ProvableZdr.Llama2c.Musl.Stdio.ModeSearch
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Layout (n : Nat) (c : Call) (mode : Ptr) : Prop where
  room : Room n c
  literals : Literals c.mem mode
  tableApart : ∀ i : Fin (n+1), Apart c.mem allowed 8 (slot c i) 8
  modeApart : ∀ i : Fin (n+1), Apart c.mem mode 10 (slot c i) 8

private theorem separateByte {m p n q len off} (rd : Readable m p n) (a : Apart m p n q len)
    (inside : off<n) : Apart m (p+BitVec.ofNat 64 off) 1 q len := by
  have addr := toNat_add_ofNat rd.1 inside
  apply (a.symm.sub rd.1 _ _).symm <;> rw [addr] <;> omega

theorem Layout.savedLiterals {n c mode} (l : Layout n c mode) (xs : List (Fin (n+1) × Ptr)) :
    Literals (save c xs c.mem) mode := by
  have f := save_kept c xs c.mem
  have byte (p : Ptr) (len off : Nat) (rd : Readable c.mem p len)
      (sep : ∀ i : Fin (n+1), Apart c.mem p len (slot c i) 8) (inside : off<len) :
      memLoad (save c xs c.mem) (p+BitVec.ofNat 64 off) 8=memLoad c.mem (p+BitVec.ofNat 64 off) 8 := by
    apply f.load (by have addr := toNat_add_ofNat rd.1 inside; have low := rd.1; omega)
    intro r hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    exact separateByte rd (sep w.1) inside
  have table := byte allowed 8 0 l.literals.tableRead l.tableApart (by decide)
  have r := byte mode 10 0 l.literals.modeRead l.modeApart (by decide)
  simp at table r
  exact ⟨f.readable l.literals.tableRead,table.trans l.literals.tableHead,f.readable l.literals.modeRead,
    r.trans l.literals.readMode,(byte mode 10 1 l.literals.modeRead l.modeApart (by decide)).trans l.literals.binary,
    (byte mode 10 2 l.literals.modeRead l.modeApart (by decide)).trans l.literals.nul⟩

/-- Slot i in the child lies depth+i words below the outer return address. -/
def deeper {n count : Nat} (depth : Nat) (fits : depth+count≤n) (i : Fin (count+1)) : Fin (n+1) :=
  ⟨depth+i.val,by have := i.isLt; omega⟩

theorem childSlot {n count} (c child : Call) (depth : Nat) (fits : depth+count≤n)
    (sp : child.rsp=c.rsp-BitVec.ofNat 64 (8*depth)) (i : Fin (count+1)) :
    slot child i = slot c (deeper depth fits i) := by
  unfold slot deeper
  rw [sp,Nat.mul_add,BitVec.ofNat_add]
  bv_omega

theorem savedShift {n count} (c child : Call) (depth : Nat) (fits : depth+count≤n)
    (sp : child.rsp=c.rsp-BitVec.ofNat 64 (8*depth))
    (xs : List (Fin (count+1) × Ptr)) (m : KernelData) :
    save child xs m = save c (xs.map (fun x => (deeper depth fits x.1,x.2))) m := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,save,childSlot c child depth fits sp,ih]

theorem Layout.ready {n c p} (l : Layout n c p) (xs : List (Fin (n+1) × Ptr))
    (v : Regs) (k : Key) (depth : Nat) (fits : depth+4≤n)
    (sp : word v 4=c.rsp-BitVec.ofNat 64 (8*depth)) (ptr : word v 7=k.ptr p) (char : word v 6=k.char)
    (low : (memLoad (save c xs c.mem) (word v 4) 64).toNat < Memory.userLimit) :
    Ready ⟨⟨v,save c xs c.mem⟩,p,k⟩ := by
  let child : Call := ⟨v,save c xs c.mem⟩
  have f := save_kept c xs c.mem
  have atSlot := childSlot c child depth fits sp
  have rd (i : Strchr.Slot) : Readable child.mem (slot child i) 8 := by
    rw [atSlot]; exact f.readable (l.room.read _)
  have zero : slot child (0 : Strchr.Slot) = child.rsp := by unfold slot; simp
  refine ⟨ptr,char,l.savedLiterals xs,⟨zero ▸ rd 0,low⟩,⟨rd,?_,?_⟩,?_⟩
  · intro i ne
    change Writable code child.mem (slot child i) 8
    rw [atSlot]; apply f.writable (l.room.write _ _)
    intro e; have same := congrArg Fin.val e
    change depth+i.val=0 at same
    apply ne; apply Fin.ext; change i.val=0; omega
  · intro i j ne
    change Apart child.mem (slot child i) 8 (slot child j) 8
    rw [atSlot,atSlot]; apply Apart.of_space' f.space (l.room.apart _ _ _)
    intro e; have same := congrArg Fin.val e
    apply ne; apply Fin.ext; exact Nat.add_left_cancel same
  · intro i hi pair _
    change Apart child.mem (Strchrnul.Offset (k.ptr p) i) 1 (slot child pair.1) 8
    rw [atSlot]; apply Apart.of_space' f.space
    cases k with
    | validate => exact separateByte l.literals.tableRead (l.tableApart _) (by change i≤0 at hi; omega)
    | plus | exclusive | cloexec =>
      all_goals exact separateByte l.literals.modeRead (l.modeApart _) (by change i≤2 at hi; omega)

end ProvableZdr.Llama2c.Musl.Stdio.ModeSearch
