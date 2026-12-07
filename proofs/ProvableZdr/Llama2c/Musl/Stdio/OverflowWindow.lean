import ProvableZdr.Llama2c.Musl.Stdio.OverflowFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Overflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev pos (c : Call) := field (setup c) (fp c) 40 64
abbrev full (c : Call) := pos c=field (setup c) (fp c) 32 64
abbrev special (c : Call) := (byte c).setWidth 32=field (setup c) (fp c) 144 32
abbrev flush (c : Call) := full c ∨ special c

theorem spaceTest {c v} (h : Entry c) (r : Live c v) (end_ : word v 0=field (setup c) (fp c) 32 64)
    (s : List (Frame KernelData)) :
    ∃ w, (block 1 Fn.__overflow.b1 v (setup c) s).blockStep image=.next
      (if full c then block 8 Fn.__overflow.b8 w (setup c) s else block 2 Fn.__overflow.b2 w (setup c) s) ∧ Live c w ∧ word w 2=pos c := by
  have file := WriteRequest.fileAccessOfSpace h.file (setupFrame c).space
  have addr : Value.get 64 v[3]=fp c := r.file
  have rd := file.readAt 40 8 (by decide) (by decide)
  change Readable (setup c) (fp c+40) 8 at rd
  change Value.get 64 v[0]=_ at end_
  rw [Thread.blockStep_enter lookup,Fn.__overflow.b1_eval,addr,ite_eq_left rd,end_]
  simp only [cmpSpec_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if full c then _ else _)=
    .next (if full c then block 8 Fn.__overflow.b8 w (setup c) s else block 2 Fn.__overflow.b2 w (setup c) s) ∧ _
  by_cases yes : full c
  all_goals
    first | simp only [ite_eq_left yes] | simp only [ite_eq_right yes]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__overflow.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl⟩

theorem lineTest {c v} (h : Entry c) (r : Live c v) (s : List (Frame KernelData)) :
    ∃ w, (block 2 Fn.__overflow.b2 v (setup c) s).blockStep image=.next
      (if special c then block 8 Fn.__overflow.b8 w (setup c) s else block 3 Fn.__overflow.b3 w (setup c) s) ∧
      Live c w ∧ word w 2=word v 2 ∧ word w 0=value c := by
  have fr := h.exitSetup
  have file := WriteRequest.fileAccessOfSpace h.file (setupFrame c).space
  have rd := file.readAt 144 4 (by decide) (by decide)
  change Readable (setup c) (fp c+144) 4 at rd
  have addr : Value.get 64 v[3]=fp c := r.file
  have slotEq : Value.get 64 v[4]+15=byteSlot c := by change word v 4+15=_; rw [r.sp]; unfold byteSlot slot; dsimp; bv_omega
  rw [Thread.blockStep_enter lookup,Fn.__overflow.b2_eval,slotEq,ite_eq_left fr.byteRead,addr,ite_eq_left rd,fr.byteVal]
  simp only [cmpSpec_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if special c then _ else _)=
    .next (if special c then block 8 Fn.__overflow.b8 w (setup c) s else block 3 Fn.__overflow.b3 w (setup c) s) ∧ _
  by_cases yes : special c
  all_goals
    first | simp only [ite_eq_left yes] | simp only [ite_eq_right yes]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__overflow.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl,rfl⟩

theorem choose {c} (h : Entry c) (allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "__overflow" c.args c.mem s=some t ∧ StepsLe image 38 t
      (if flush c then block 8 Fn.__overflow.b8 w (setup c) s else block 3 Fn.__overflow.b3 w (setup c) s) ∧
      Live c w ∧ (¬flush c → word w 0=value c ∧ word w 2=pos c) := by
  obtain ⟨t,v,start,front,r,end_⟩ := oriented h allowed s
  obtain ⟨w,test,wr,posEq⟩ := spaceTest h r end_ s
  by_cases space : full c
  · rw [ite_eq_left space] at test
    refine ⟨t,w,start,?_⟩
    rw [ite_eq_left (show flush c from .inl space)]
    exact ⟨(front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__overflow.counts 1).length≤3))).mono (by decide),
      wr,fun no => (no (.inl space)).elim⟩
  · rw [ite_eq_right space] at test
    have prefix_ := front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__overflow.counts 1).length≤3))
    obtain ⟨x,line,xr,xd,xa⟩ := lineTest h wr s
    by_cases lf : special c
    · rw [ite_eq_left lf] at line
      refine ⟨t,x,start,?_⟩
      rw [ite_eq_left (show flush c from .inr lf)]
      exact ⟨prefix_.trans (StepsLe.blockAt lookup line (by decide : max 1 (Fn.__overflow.counts 2).length≤3)),xr,fun no => (no (.inr lf)).elim⟩
    · have clear : ¬flush c := fun yes => yes.elim space lf
      rw [ite_eq_right lf] at line; refine ⟨t,x,start,?_⟩; rw [ite_eq_right clear]
      exact ⟨prefix_.trans (StepsLe.blockAt lookup line (by decide : max 1 (Fn.__overflow.counts 2).length≤3)),xr,fun _ => ⟨xa,xd.trans posEq⟩⟩

end ProvableZdr.Llama2c.Musl.Stdio.Overflow
