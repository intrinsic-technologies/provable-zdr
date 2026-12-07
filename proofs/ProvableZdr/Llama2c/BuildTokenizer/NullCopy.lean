import ProvableZdr.Llama2c.Musl.Fn.Memcpy
import LinuxUserProofs.VM.CallContract

namespace ProvableZdr.Llama2c.BuildTokenizer.NullCopy
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

noncomputable abbrev block (i : Nat) (b : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"memcpy",i,0,⟨v,b place_memcpy,m⟩,s⟩

/-- RDI has stayed at the null destination, and RSI has stayed at the start
    of the source. In particular neither copy path has advanced by a byte. -/
structure Operands (a v : Regs) : Prop where
  dst : word v 7 = 0
  src : word v 6 = word a 6
  df : v[22] = a[22]
  rsi : a[6].width=64 → v[6].width=64
  rdi : a[7].width=64 → v[7].width=64

private theorem align {a v m s} (op : Operands a v) (count : word v 2=word a 2) :
    ∃ w, StepsLe image 2 (block 1 Fn.memcpy.b1 v m s) (block 3 Fn.memcpy.b3 w m s) ∧
      Operands a w ∧ word w 2=word a 2 := by
  have zero : Value.get 64 v[7]=0 := op.dst
  have step : ∃ w, (block 1 Fn.memcpy.b1 v m s).blockStep image = .next (block 3 Fn.memcpy.b3 w m s) ∧
      Operands a w ∧ word w 2=word a 2 := by
    rw [Thread.blockStep_enter func_memcpy,Fn.memcpy.b1_eval]
    simp only [zero]
    exact ⟨_,rfl,⟨op.dst,op.src,op.df,op.rsi,op.rdi⟩,count⟩
  obtain ⟨w,step,rest⟩ := step
  exact ⟨w,StepsLe.blockAt func_memcpy step (by decide),rest⟩

private theorem counted (a : Regs) (m : KernelData) (s : List (Frame KernelData)) (null : word a 7=0) :
    ∃ w, StepsLe image 7 (block 0 Fn.memcpy.b0 a m s) (block 4 Fn.memcpy.b4 w m s) ∧
      Operands a w ∧ word w 2=word a 2 ∧ (word w 1).toNat = (word a 2).toNat / 8 ∧ w[1].width=64 := by
  have cmp : (cmpSpec (Value.get 64 a[2]) 8).CF = decide ((word a 2).toNat<8) := rfl
  have front : ∃ v, StepsLe image 5 (block 0 Fn.memcpy.b0 a m s) (block 3 Fn.memcpy.b3 v m s) ∧
      Operands a v ∧ word v 2=word a 2 := by
    by_cases small : (word a 2).toNat<8
    · have step : ∃ v, (block 0 Fn.memcpy.b0 a m s).blockStep image=.next (block 3 Fn.memcpy.b3 v m s) ∧
          Operands a v ∧ word v 2=word a 2 := by
        rw [Thread.blockStep_enter func_memcpy,Fn.memcpy.b0_eval]
        simp only [cmp,small,decide_true,ite_true,Thread.transfer_jump_local,Thread.enter_of_func func_memcpy]
        exact ⟨_,rfl,⟨null,rfl,rfl,id,id⟩,rfl⟩
      obtain ⟨v,step,rest⟩ := step
      exact ⟨v,StepsLe.blockAt func_memcpy step (by decide),rest⟩
    · have step : ∃ v, (block 0 Fn.memcpy.b0 a m s).blockStep image=.next (block 1 Fn.memcpy.b1 v m s) ∧
          Operands a v ∧ word v 2=word a 2 := by
        rw [Thread.blockStep_enter func_memcpy,Fn.memcpy.b0_eval]
        simp only [cmp,small,decide_false,Bool.false_eq_true,ite_false,Thread.transfer_jump_local,Thread.enter_of_func func_memcpy]
        exact ⟨_,rfl,⟨null,rfl,rfl,id,id⟩,rfl⟩
      obtain ⟨v,step,op,count⟩ := step
      obtain ⟨w,aligned,rest⟩ := align (m:=m) (s:=s) op count
      exact ⟨w,(StepsLe.blockAt func_memcpy step (by decide : max 1 (Fn.memcpy.counts 0).length ≤ 3)).trans aligned,rest⟩
  obtain ⟨v,run,op,count⟩ := front
  have step : ∃ w, (block 3 Fn.memcpy.b3 v m s).blockStep image=.next (block 4 Fn.memcpy.b4 w m s) ∧
      Operands a w ∧ word w 2=word a 2 ∧ (word w 1).toNat=(word a 2).toNat/8 ∧ w[1].width=64 := by
    rw [Thread.blockStep_enter func_memcpy,Fn.memcpy.b3_eval]
    refine ⟨?_,?step,?_⟩
    case step => rw [Thread.transfer_jump_local,Thread.enter_of_func func_memcpy]; rfl
    refine ⟨⟨op.dst,op.src,op.df,op.rsi,op.rdi⟩,count,?_,rfl⟩
    change ((word v 2) >>> 3).toNat = _
    rw [count,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  obtain ⟨w,step,rest⟩ := step
  exact ⟨w,run.trans (StepsLe.blockAt func_memcpy step (by decide : max 1 (Fn.memcpy.counts 3).length ≤ 2)),rest⟩

inductive UnitSize where | byte | quad

def UnitSize.bytes : UnitSize → Nat | .byte => 1 | .quad => 8
def UnitSize.pc : UnitSize → BitVec 64 | .byte => 0x40c4c6 | .quad => 0x40c4be
noncomputable abbrev atStore (k : UnitSize) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  match k with | .byte => block 6 Fn.memcpy.b6 v m s | .quad => block 4 Fn.memcpy.b4 v m s

def unitFor (n : Nat) : UnitSize := if n < 8 then .byte else .quad

/-- Starting at memcpy's public entry, select exactly the first memory-copy
    instruction for a null destination and any positive prefix length. The
    source, DF, caller frames and the entire store at that instruction survive. -/
theorem firstStore (a : Regs) (m : KernelData) (s : List (Frame KernelData)) (null : word a 7=0)
    (positive : 0<(word a 2).toNat) :
    let k := unitFor (word a 2).toNat
    ∃ t v, Thread.enterFn image "memcpy" a m s=some t ∧ StepsLe image 10 t (atStore k v m s) ∧
      Operands a v ∧ (k=.quad → 0<(word v 1).toNat ∧ v[1].width=64) := by
  have entry : Thread.enterFn image "memcpy" a m s = some (block 0 Fn.memcpy.b0 a m s) := by
    rw [Thread.enterFn_of_func func_memcpy]; rfl
  obtain ⟨w,run,op,count,q,width⟩ := counted a m s null
  dsimp only
  by_cases small : (word a 2).toNat<8
  · rw [unitFor,ite_eq_left small]
    have hz : Value.get 64 w[1]=0 := BitVec.eq_of_toNat_eq (q.trans (Nat.div_eq_of_lt small))
    have skip : ∃ v, (block 4 Fn.memcpy.b4 w m s).blockStep image=.next (block 5 Fn.memcpy.b5 v m s) ∧
        Operands a v ∧ word v 2=word a 2 := by
      rw [Thread.blockStep_enter func_memcpy,Fn.memcpy.b4_eval]
      simp only [hz,true_or,↓reduceIte,bne_self_eq_false,Bool.false_eq_true,
        Thread.transfer_jump_local,Thread.enter_of_func func_memcpy]
      exact ⟨_,rfl,⟨op.dst,op.src,op.df,(fun _ => rfl),(fun _ => rfl)⟩,count⟩
    obtain ⟨v,skip,kept,n⟩ := skip
    have tail : ((Value.get 64 v[2]).setWidth 32 &&& 7) ≠ 0 := by
      change ((word v 2).setWidth 32 &&& 7) ≠ 0
      rw [n]
      intro eq
      have low := congrArg BitVec.toNat eq
      rw [BitVec.toNat_and] at low
      change ((word a 2).setWidth 32).toNat &&& (2^3-1) = 0 at low
      rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_setWidth] at low
      omega
    have step : ∃ u, (block 5 Fn.memcpy.b5 v m s).blockStep image=.next (block 6 Fn.memcpy.b6 u m s) ∧ Operands a u := by
      rw [Thread.blockStep_enter func_memcpy,Fn.memcpy.b5_eval]
      simp only [andFlags,Option.getD_some,beq_iff_eq,tail,ite_false,Thread.transfer_jump_local,Thread.enter_of_func func_memcpy]
      exact ⟨_,rfl,⟨kept.dst,kept.src,kept.df,kept.rsi,kept.rdi⟩⟩
    obtain ⟨u,step,final⟩ := step
    refine ⟨_,u,entry,?_,final,by intro h; contradiction⟩
    exact (run.trans (StepsLe.blockAt func_memcpy skip (by decide : max 1 (Fn.memcpy.counts 4).length ≤ 1))).trans
      (StepsLe.blockAt func_memcpy step (by decide : max 1 (Fn.memcpy.counts 5).length ≤ 2))
  · rw [unitFor,ite_eq_right small]
    exact ⟨_,w,entry,run.mono (by decide),op,fun _ => ⟨by omega,width⟩⟩

end ProvableZdr.Llama2c.BuildTokenizer.NullCopy
