import ProvableZdr.Llama2c.Musl.Stdio.ModeFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.ModeSearch
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- Existing outer saves and a shifted RSP give the nested function its whole
stack window and both live literals. -/
theorem Layout.child {n count c p} (h : Layout n c p) (xs : List (Fin (n+1) × Ptr)) (v : Regs)
    (depth : Nat) (fits : depth+count≤n) (sp : word v 4=c.rsp-BitVec.ofNat 64 (8*depth)) :
    Layout count ⟨v,save c xs c.mem⟩ p := by
  let child : Call := ⟨v,save c xs c.mem⟩
  have f := save_kept c xs c.mem
  have atSlot := childSlot c child depth fits sp
  refine ⟨⟨?_,?_,?_⟩,h.savedLiterals xs,?_,?_⟩
  · intro i; change Readable child.mem (slot child i) 8
    rw [atSlot]; exact f.readable (h.room.read _)
  · intro i ne; change Writable code child.mem (slot child i) 8
    rw [atSlot]; apply f.writable (h.room.write _ _)
    intro eq; have nat := congrArg Fin.val eq
    apply ne; apply Fin.ext; change depth+i.val=0 at nat; change i.val=0; omega
  · intro i j ne; change Apart child.mem (slot child i) 8 (slot child j) 8
    rw [atSlot,atSlot]; apply Apart.of_space' f.space (h.room.apart _ _ _)
    intro eq; apply ne; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  · intro i; change Apart child.mem allowed 8 (slot child i) 8
    rw [atSlot]; exact Apart.of_space' f.space (h.tableApart _)
  · intro i; change Apart child.mem p 10 (slot child i) 8
    rw [atSlot]; exact Apart.of_space' f.space (h.modeApart _)

theorem Layout.shrink {n count c p} (h : Layout n c p) (fits : count≤n) : Layout count c p := by
  exact h.child [] c.args 0 (by omega) (by change c.rsp=c.rsp-0; bv_omega)

end ProvableZdr.Llama2c.Musl.Stdio.ModeSearch
