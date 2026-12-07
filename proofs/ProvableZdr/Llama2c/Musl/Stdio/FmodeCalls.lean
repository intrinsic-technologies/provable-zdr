import ProvableZdr.Llama2c.Musl.Stdio.FmodeStack

namespace ProvableZdr.Llama2c.Musl.Stdio.Fmode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem plus {c} (h : Layout c) :
    ∃ w, StepsLe image 74 (block 0 Fn.__fmodeflags.b0 c.args c.mem) (block 1 Fn.__fmodeflags.b1 w (afterMem c .plus)) ∧
      word w 4=slot c (3 : Slot) ∧ word w 0=0 ∧ Saved c .plus w := by
  have call_ : ∃ args, (block 0 Fn.__fmodeflags.b0 c.args c.mem).blockStep image=.ofOption (Thread.enterFn image "strchr" args
      (save c (linked c .plus) c.mem) [frame .plus]) ∧ word args 4=slot c (4 : Slot) ∧
      word args 7=mode c ∧ word args 6=43 ∧ Saved c .plus args := by
    rw [Thread.blockStep_enter lookup,Fn.__fmodeflags.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)),ite_eq_left (h.room.write 2 (by decide)),ite_eq_left (h.room.write 4 (by decide))]
    exact ⟨_,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨args,step,sp,ptr,char,regs⟩ := call_
  exact search h .plus c.args args c.mem [] step sp ptr char regs

theorem readMode {c} (h : Layout c) {v} (stack : word v 4=slot c (3 : Slot)) (ax : word v 0=0) (regs : Saved c .plus v) :
    ∃ w, StepsLe image 6 (block 1 Fn.__fmodeflags.b1 v (afterMem c .plus)) (block 2 Fn.__fmodeflags.b2 w (afterMem c .plus)) ∧
      word w 4=slot c (3 : Slot) ∧ Saved c .exclusive w := by
  let m := afterMem c .plus
  have zero : ∃ u, (block 1 Fn.__fmodeflags.b1 v m).blockStep image=.next (block 8 Fn.__fmodeflags.b8 u m) ∧
      word u 4=slot c (3 : Slot) ∧ Saved c .plus u := by
    rw [Thread.blockStep_enter lookup,Fn.__fmodeflags.b1_eval]
    unfold word at ax; rw [ax]
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.__fmodeflags.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,stack,⟨regs.bx,regs.bp,regs.r12,regs.r13,regs.r14,regs.r15,regs.ctrl⟩⟩
  obtain ⟨u,go,sp,held⟩ := zero
  have l := h.savedLiterals (afterSearch c .plus)
  have rd : Readable m (mode c) 1 := l.modeRead.sub (Nat.le_refl _) (by omega)
  have bp : Value.get 64 u[5] = mode c := held.bp
  have head : memLoad m (mode c) 8=114 := l.readMode
  have ordinary : ∃ w, (block 8 Fn.__fmodeflags.b8 u m).blockStep image=.next (block 2 Fn.__fmodeflags.b2 w m) ∧
      word w 4=slot c (3 : Slot) ∧ Saved c .exclusive w := by
    rw [Thread.blockStep_enter lookup,Fn.__fmodeflags.b8_eval,bp,ite_eq_left rd,head]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fmodeflags.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,sp,⟨rfl,held.bp,held.r12,held.r13,held.r14,held.r15,held.ctrl⟩⟩
  obtain ⟨w,jump,sp',regs'⟩ := ordinary
  exact ⟨w,(StepsLe.blockAt lookup go (n:=2) (by decide)).trans (StepsLe.blockAt lookup jump (n:=4) (by decide)),sp',regs'⟩

theorem exclusive {c} (h : Layout c) {v} (sp : word v 4=slot c (3 : Slot)) (regs : Saved c .exclusive v) :
    ∃ w, StepsLe image 70 (block 2 Fn.__fmodeflags.b2 v (afterMem c .plus)) (block 3 Fn.__fmodeflags.b3 w (afterMem c .exclusive)) ∧
      word w 4=slot c (3 : Slot) ∧ word w 0=0 ∧ Saved c .exclusive w := by
  let m := afterMem c .plus
  have wr := (save_kept c (afterSearch c .plus) c.mem).writable (h.room.write 4 (by decide))
  have atLink : Value.get 64 v[4]-8=slot c (4 : Slot) := by change word v 4-8=_; rw [sp]; unfold slot; dsimp; bv_omega
  have call_ : ∃ args, (block 2 Fn.__fmodeflags.b2 v m).blockStep image=.ofOption (Thread.enterFn image "strchr" args
      (save c (linked c .exclusive) c.mem) [frame .exclusive]) ∧ word args 4=slot c (4 : Slot) ∧
      word args 7=mode c ∧ word args 6=120 ∧ Saved c .exclusive args := by
    rw [Thread.blockStep_enter lookup,Fn.__fmodeflags.b2_eval,atLink,image_code,ite_eq_left wr,linked,save_append]
    exact ⟨_,rfl,rfl,regs.bp,rfl,⟨regs.bx,regs.bp,regs.r12,regs.r13,regs.r14,regs.r15,regs.ctrl⟩⟩
  obtain ⟨args,step,stack,ptr,key,r⟩ := call_
  exact search h .exclusive v args m [] step stack ptr key r

theorem cloexec {c} (h : Layout c) {v} (sp : word v 4=slot c (3 : Slot)) (ax : word v 0=0) (regs : Saved c .exclusive v) :
    ∃ w, StepsLe image 75 (block 3 Fn.__fmodeflags.b3 v (afterMem c .exclusive)) (block 4 Fn.__fmodeflags.b4 w (afterMem c .cloexec)) ∧
      word w 4=slot c (3 : Slot) ∧ word w 0=0 ∧ Saved c .cloexec w := by
  let m := afterMem c .exclusive
  have wr := (save_kept c (afterSearch c .exclusive) c.mem).writable (h.room.write 4 (by decide))
  have atLink : Value.get 64 v[4]-8=slot c (4 : Slot) := by change word v 4-8=_; rw [sp]; unfold slot; dsimp; bv_omega
  have call_ : ∃ args, (block 3 Fn.__fmodeflags.b3 v m).blockStep image=.ofOption (Thread.enterFn image "strchr" args
      (save c (linked c .cloexec) c.mem) [frame .cloexec]) ∧ word args 4=slot c (4 : Slot) ∧
      word args 7=mode c ∧ word args 6=101 ∧ Saved c .cloexec args := by
    rw [Thread.blockStep_enter lookup,Fn.__fmodeflags.b3_eval,atLink,image_code,ite_eq_left wr,linked,save_append]
    have bx : Value.get 64 v[3]=0 := regs.bx
    unfold word at ax; rw [ax,bx]
    exact ⟨_,rfl,rfl,regs.bp,rfl,⟨rfl,regs.bp,regs.r12,regs.r13,regs.r14,regs.r15,regs.ctrl⟩⟩
  obtain ⟨args,step,stack,ptr,key,r⟩ := call_
  exact search h .cloexec v args m [] step stack ptr key r

end ProvableZdr.Llama2c.Musl.Stdio.Fmode
