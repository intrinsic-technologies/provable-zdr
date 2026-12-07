import ProvableZdr.Llama2c.Musl.Stdio.FwritexSpace

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- Number of bytes up to and including the last LF in the source prefix. -/
def throughLF (c : Call) (m : KernelData) : Nat → Nat
  | 0 => 0
  | n+1 => if memLoad m (src c+BitVec.ofNat 64 n) 8=10 then n+1 else throughLF c m n

theorem throughLF_le (c : Call) (m : KernelData) (n : Nat) : throughLF c m n≤n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [throughLF]; split <;> omega

private theorem guard {c v m} (r : Registers c v) (s : List (Frame KernelData)) :
    ∃ w, (block 12 Fn.__fwritex.b12 v m s).blockStep image = .next
      (if word v 3=0 then block 3 Fn.__fwritex.b3 w m s else block 13 Fn.__fwritex.b13 w m s) ∧
      Registers c w ∧ word w 3=word v 3 ∧ word w 7=word v 7 := by
  rw [Thread.blockStep_enter lookup,Fn.__fwritex.b12_eval]
  by_cases stop : word v 3=0
  all_goals
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq]
    change ∃ w, Thread.transfer _ _ _ _ (if word v 3=0 then _ else _)=_ ∧ _
    simp only [stop,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨r.sp,r.file,r.source,r.len,r.df,r.high,r.ctrl⟩,?_,rfl⟩
    first | exact stop | rfl

private theorem probe {c v m n} (r : Registers c v) (s : List (Frame KernelData)) (idx : word v 3=BitVec.ofNat 64 (n+1))
    (read : Readable m (src c+BitVec.ofNat 64 n) 1) :
    ∃ w, (block 13 Fn.__fwritex.b13 v m s).blockStep image = .next
      (if memLoad m (src c+BitVec.ofNat 64 n) 8=10 then block 14 Fn.__fwritex.b14 w m s else block 11 Fn.__fwritex.b11 w m s) ∧
      Registers c w ∧ word w 3=word v 3 ∧ word w 7=word v 7 ∧
      word w 0=BitVec.ofNat 64 n := by
  rw [Thread.blockStep_enter lookup,Fn.__fwritex.b13_eval]
  have pos : Value.get 64 v[3]-1=BitVec.ofNat 64 n := by change word v 3-1=_; rw [idx,BitVec.ofNat_add]; bv_omega
  have a : Value.get 64 v[5]+Value.get 64 v[3]-1=src c+BitVec.ofNat 64 n := by
    rw [←pos]; change word v 5+word v 3-1=src c+(word v 3-1); rw [r.source]; bv_omega
  rw [a,ite_eq_left read]
  simp only [cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne]
  by_cases lf : memLoad m (src c+BitVec.ofNat 64 n) 8=10
  · rw [ite_eq_right (not_not_intro lf)]
    simp only [lf,↓reduceIte]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.source,r.len,r.df,r.high,r.ctrl⟩,rfl,rfl,pos⟩
  · rw [ite_eq_left lf]
    simp only [lf,↓reduceIte]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.source,r.len,r.df,r.high,r.ctrl⟩,rfl,rfl,pos⟩

private theorem advance {c v m} (r : Registers c v) (s : List (Frame KernelData)) :
    ∃ w, (block 11 Fn.__fwritex.b11 v m s).blockStep image = .next (block 12 Fn.__fwritex.b12 w m s) ∧
      Registers c w ∧ word w 3=word v 0 ∧ word w 7=word v 7 := by
  rw [Thread.blockStep_enter lookup,Fn.__fwritex.b11_eval]
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,⟨r.sp,r.file,r.source,r.len,r.df,r.high,r.ctrl⟩,rfl,rfl⟩

/-- The executed scan chooses exactly the last LF, or buffers the entire
source when no LF occurs. No memory store occurs in these blocks. -/
theorem scan {c m} (read : Readable m (src c) (count c).toNat) (s : List (Frame KernelData)) (n : Nat) :
    ∀ {v}, Registers c v → word v 3=BitVec.ofNat 64 n → n≤(count c).toNat →
      ∃ w, StepsLe image (6*n+2) (block 12 Fn.__fwritex.b12 v m s)
        (if throughLF c m n=0 then block 3 Fn.__fwritex.b3 w m s else block 14 Fn.__fwritex.b14 w m s) ∧
        Registers c w ∧ word w 3=BitVec.ofNat 64 (throughLF c m n) ∧ word w 7=word v 7 := by
  induction n with
  | zero =>
    intro v r idx _
    obtain ⟨w,step,wr,bx,dst⟩ := guard r s
    have z : word v 3=0 := idx
    rw [ite_eq_left z] at step
    exact ⟨w,StepsLe.blockAt lookup step (by decide),wr,bx.trans idx,dst⟩
  | succ n ih =>
    intro v r idx cap
    have idxNat : (word v 3).toNat=n+1 := by rw [idx]; exact Nat.mod_eq_of_lt (by have := (count c).isLt; omega)
    have ne : word v 3≠0 := by intro z; rw [z] at idxNat; contradiction
    obtain ⟨w,test,wr,bx,dst⟩ := guard r s
    rw [ite_eq_right ne] at test
    have addr := toNat_add_ofNat read.1 (show n<(count c).toNat by omega)
    have rd : Readable m (src c+BitVec.ofNat 64 n) 1 := read.sub (by omega) (by omega)
    obtain ⟨x,step,xr,atN,atDst,dec⟩ := probe wr s (bx.trans idx) rd
    have front := StepsLe.blockAt lookup test (by decide : max 1 (Fn.__fwritex.counts 12).length≤2)
    by_cases lf : memLoad m (src c+BitVec.ofNat 64 n) 8=10
    · rw [ite_eq_left lf] at step
      have walk := front.trans (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__fwritex.counts 13).length≤3))
      simp only [throughLF,lf,↓reduceIte,Nat.add_one_ne_zero]
      exact ⟨x,walk.mono (by omega),xr,atN.trans (bx.trans idx),atDst.trans dst⟩
    · rw [ite_eq_right lf] at step
      obtain ⟨y,back,yr,small,dest⟩ := advance xr s
      obtain ⟨z,tail,zr,res,final⟩ := ih yr (small.trans dec) (by omega)
      have walk := ((front.trans (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__fwritex.counts 13).length≤3))).trans
        (StepsLe.blockAt lookup back (by decide : max 1 (Fn.__fwritex.counts 11).length≤1))).trans tail
      simp only [throughLF,lf,↓reduceIte]
      exact ⟨z,walk.mono (by omega),zr,res,final.trans (dest.trans (atDst.trans dst))⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
