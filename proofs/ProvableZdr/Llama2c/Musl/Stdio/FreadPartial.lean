import ProvableZdr.Llama2c.Musl.Stdio.FreadAdvance
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem Loop.keep {c v w n} (r : Loop c v n) (keep : CalleeSavedKept v w)
    (sp : word w 4=word v 4) (df : w[22]=v[22]) : Loop c w n :=
  ⟨keep.2.1.trans r.file,sp.trans r.sp,keep.2.2.1.trans r.dest,keep.1.trans r.remaining,
    keep.2.2.2.1.trans r.items,keep.2.2.2.2.1.trans r.width,keep.2.2.2.2.2.1.trans r.total,
    df.trans r.df,keep.2.2.2.2.2.2.trans r.ctrl⟩

private theorem shortDivision {n width : Ptr} (lt : n.toNat < width.toNat) :
    DivDefined ((0 : Ptr) ++ n) width ∧ (divResult ((0 : Ptr) ++ n) width).1=0 := by
  have z : ((0 : Ptr) ++ n).toNat=n.toNat := by simp [BitVec.toNat_append]
  have q := Nat.div_eq_of_lt lt
  have nz : width ≠ 0 := by intro eq; subst width; contradiction
  exact ⟨⟨nz,by rw [z,q]; decide⟩,by simp [divResult,q]⟩

/-- A stopped one-item read with some bytes still outstanding returns zero
complete items. The actual unsigned DIV computes the item count. -/
theorem partialItem {c v m n} (r : Loop c v n) (partial_ : n.toNat < (size c).toNat)
    (frame : Fgets.ExitFrame c m) (read : Readable m (flag c) 4) (lock : memLoad m (flag c) 32=0) :
    ∃ o, ExecWithin image 15 (block 15 Fn.fread.b15 v m) o ∧ c.Returns o ∧ word o.values 0=0 ∧ o.store=m ∧ o.values[22]=c.args[22] := by
  have loc : Value.get 64 v[4]+4=flag c := by change word v 4+4=_; rw [r.sp]; unfold flag; bv_omega
  have unlocked : ∃ w, (block 15 Fn.fread.b15 v m).blockStep image = .next (block 16 Fn.fread.b16 w m) ∧ Loop c w n := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b15_eval,loc,ite_eq_left read,lock]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.file,r.sp,r.dest,r.remaining,r.items,r.width,r.total,r.df,r.ctrl⟩⟩
  obtain ⟨w,unlocked,loop⟩ := unlocked
  have d : Value.get 64 w[15]-Value.get 64 w[3]=n := by change word w 15-word w 3=n; rw [loop.total,loop.remaining]; bv_omega
  have width : Value.get 64 w[14]=size c := loop.width
  obtain ⟨valid,quot⟩ := shortDivision partial_
  have divide : ∃ x, (block 16 Fn.fread.b16 w m).blockStep image = .next (block 17 Fn.fread.b17 x m) ∧
      word x 0=0 ∧ word x 4=c.rsp-72 ∧ savedControls x=savedControls c.args ∧ x[22]=c.args[22] := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b16_eval,d,width,ite_eq_left valid,quot]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,rfl,loop.sp,loop.ctrl,loop.df⟩
  obtain ⟨x,divide,zero,sp,ctrl,df⟩ := divide
  obtain ⟨o,done_,abi,value,store,ed⟩ := epilogue frame sp ctrl
  exact ⟨o,ExecWithin.step lookup (N:=3) (by decide) (by decide) unlocked
    (ExecWithin.step lookup (N:=4) (by decide) (by decide) divide done_),abi,value.trans zero,store,ed.trans df⟩

/-- The two blocks after the read callback retry on any positive byte
count, advancing the destination and reducing the remaining length. -/
theorem retry {c v m n} (r : Loop c v n) (got : word v 0 ≠ 0) (s : List (Frame KernelData)) :
    ∃ x, StepsLe image 4 (block 14 Fn.fread.b14 v m s) (block 10 Fn.fread.b10 x m s) ∧ Loop c x (n+word v 0) := by
  have take : ∃ w, (block 14 Fn.fread.b14 v m s).blockStep image = .next (block 9 Fn.fread.b9 w m s) ∧
      Loop c w n ∧ word w 0=word v 0 := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b14_eval]
    change Value.get 64 v[0] ≠ 0 at got
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_eq_false_iff_ne.mpr got,Bool.not_false,ite_true,
      Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.file,r.sp,r.dest,r.remaining,r.items,r.width,r.total,r.df,r.ctrl⟩,rfl⟩
  obtain ⟨w,take,loop,ax⟩ := take
  have step : ∃ x, (block 9 Fn.fread.b9 w m s).blockStep image = .next (block 10 Fn.fread.b10 x m s) ∧
      Loop c x (n+word v 0) := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b9_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,loop.file,loop.sp,?_,?_,loop.items,loop.width,loop.total,loop.df,loop.ctrl⟩
    · change word w 12+word w 0=_; rw [loop.dest,ax]; bv_omega
    · change word w 3-word w 0=_; rw [loop.remaining,ax]; bv_omega
  obtain ⟨x,step,state⟩ := step
  exact ⟨x,(StepsLe.blockAt lookup take (by decide : max 1 (Fn.fread.counts 14).length ≤ 2)).trans
    (StepsLe.blockAt lookup step (by decide : max 1 (Fn.fread.counts 9).length ≤ 2)),state⟩

theorem callbackZero {c v m n} (r : Loop c v n) (zero : word v 0=0) (partial_ : n.toNat < (size c).toNat)
    (frame : Fgets.ExitFrame c m) (read : Readable m (flag c) 4) (lock : memLoad m (flag c) 32=0) :
    ∃ o, ExecWithin image 17 (block 14 Fn.fread.b14 v m) o ∧ c.Returns o ∧ word o.values 0=0 ∧ o.store=m ∧ o.values[22]=c.args[22] := by
  have branch : ∃ w, (block 14 Fn.fread.b14 v m).blockStep image = .next (block 15 Fn.fread.b15 w m) ∧ Loop c w n := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b14_eval]
    change Value.get 64 v[0]=0 at zero
    rw [zero]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.file,r.sp,r.dest,r.remaining,r.items,r.width,r.total,r.df,r.ctrl⟩⟩
  obtain ⟨w,branch,loop⟩ := branch
  obtain ⟨o,path,abi,value,store,df⟩ := partialItem loop partial_ frame read lock
  exact ⟨o,ExecWithin.step lookup (N:=2) (by decide) (by decide) branch path,abi,value,store,df⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fread
