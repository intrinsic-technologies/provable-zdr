import ProvableZdr.Llama2c.Musl.Stdio.FileClear

namespace ProvableZdr.Llama2c.Musl.Stdio.FileClear
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

noncomputable abbrev repeatBlock := block 11 Fn.memset.b11
noncomputable abbrev retBlock := block 12 Fn.memset.b12

theorem one {c} (e : Entry c) {i v} (lt : i<29) (h : Live c i v) :
    ∃ w, (repeatBlock v (clear c i)).blockStep image=.next
      (if i+1<29 then repeatBlock w (clear c (i+1)) else retBlock w (clear c (i+1))) ∧ Live c (i+1) w := by
  have nz : BitVec.ofNat 64 (29-i) ≠ 0 := by
    intro z; have nat := congrArg BitVec.toNat z; change (29-i)%2^64=0 at nat; omega
  have sub : BitVec.ofNat 64 (29-i)-1=BitVec.ofNat 64 (29-(i+1)) := by
    rw [show 29-(i+1)=29-i-1 by omega]; exact BitVec.ofNat_sub_ofNat_of_le _ 1 (by omega) (by omega)
  have inc : addr c i+8=addr c (i+1) := by simp [addr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  have wr : Writable code (clear c i) (addr c i) 8 :=
    (frame e (by omega : i≤29)).writable (e.file.writeAt (8*i) 8 (by omega) (by decide))
  have reg := h.count; have dest := h.ptr; have zero := h.zero
  unfold word at reg dest zero
  rw [Thread.blockStep_enter lookup,Fn.memset.b11_eval]
  dsimp only
  rw [reg,dest,zero,h.df,image_code]
  simp only [nz,false_or,e.df,true_and,wr,↓reduceIte,sub,inc]
  by_cases more : i+1<29
  · have nonzero : BitVec.ofNat 64 (29-(i+1)) ≠ 0 := by
      intro z; have nat := congrArg BitVec.toNat z; change (29-(i+1))%2^64=0 at nat; omega
    simp only [bne_iff_ne.mpr nonzero,more,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,rfl,h.zero,h.base,h.sp,rfl,h.saved⟩⟩
  · have none : 29-(i+1)=0 := by omega
    simp only [none,show (BitVec.ofNat 64 0 != 0)=false from rfl,Bool.false_eq_true,more,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,by change BitVec.ofNat 64 0=BitVec.ofNat 64 (29-(i+1)); rw [none],h.zero,h.base,h.sp,rfl,h.saved⟩⟩

theorem loop {c} (e : Entry c) (left i : Nat) (remaining : i+left+1=29) (v : Regs) (h : Live c i v) :
    ∃ w, StepsLe image (left+1) (repeatBlock v (clear c i)) (retBlock w (clear c 29)) ∧ Live c 29 w := by
  obtain ⟨w,step,live⟩ := one e (by omega : i<29) h
  induction left generalizing i v w with
  | zero =>
    have eq : i+1=29 := by omega
    rw [eq,ite_eq_right (by decide : ¬29<29)] at step
    exact ⟨w,StepsLe.blockAt lookup step (by decide),eq ▸ live⟩
  | succ l ih =>
    have more : i+1<29 := by omega
    rw [ite_eq_left more] at step
    obtain ⟨u,next,moreLive⟩ := one e more live
    obtain ⟨z,rest,final⟩ := ih (i+1) (by omega) w live u next moreLive
    refine ⟨z,((StepsLe.blockAt lookup step (n:=1) (by decide)).trans rest).mono (by omega),final⟩

theorem finish {c} (e : Entry c) {v} (h : Live c 29 v) :
    ∃ o, ExecWithin image 2 (retBlock v (clear c 29)) o ∧ c.Returns o ∧
      word o.values 0=dst c ∧ o.store=clear c 29 ∧ o.values[22]=c.args[22] := by
  obtain ⟨rd,pc⟩ := returnSlot_kept e.ret e.apart (frame e (by decide : 29≤29))
  have stack := h.sp; unfold word at stack
  have step : ∃ o, (retBlock v (clear c 29)).blockStep image=.done o ∧ c.Returns o ∧
      word o.values 0=dst c ∧ o.store=clear c 29 ∧ o.values[22]=c.args[22] := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b12_eval,stack,pc,ite_eq_left (And.intro rd e.ret.2)]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,rfl,h.saved⟩,h.base,rfl,h.df⟩
  obtain ⟨o,done_,post⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.FileClear
