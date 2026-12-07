import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Reduction
import ProvableZdr.Llama2c.Img.Evals52
import ProvableZdr.Llama2c.Img.Evals75
import ProvableZdr.Llama2c.Img.Evals88

namespace ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Scale
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

def header : Phase → Nat | .attention => 20 | .ffn => 124 | .finalNorm => 200
noncomputable def start (p : Phase) (π : Placement) := atBlock (header p) (match p with
  | .attention => b20 π | .ffn => b124 π | .finalNorm => b200 π)
noncomputable def finish (p : Phase) (π : Placement) := atBlock (header p+1) (match p with
  | .attention => b21 π | .ffn => b125 π | .finalNorm => b201 π)
def weight (p : Phase) (v : Regs) := match p with | .finalNorm => word v 3 | _ => word v 1
def dst (p : Phase) (v : Regs) := match p with | .finalNorm => word v 14 | _ => word v 3

structure Registers (v w : Regs) : Prop extends Live v w where
  endOffset : w[2] = v[2]
  xmm1 : w[24] = v[24]
  xmm2 : w[25] = v[25]

private theorem Registers.refl (v : Regs) : Registers v v :=
  ⟨⟨Keep.refl v,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem Registers.trans {v w z} (a : Registers v w) (b : Registers w z) : Registers v z :=
  ⟨⟨a.kept.trans b.kept,b.cx.trans a.cx,b.r8.trans a.r8,b.r9.trans a.r9,b.r10.trans a.r10,
    b.r11.trans a.r11,b.xmm3.trans a.xmm3⟩,b.endOffset.trans a.endOffset,b.xmm1.trans a.xmm1,b.xmm2.trans a.xmm2⟩

private theorem Registers.buffers {v w} (r : Registers v w) (p : Phase) :
    word w 14 = word v 14 ∧ weight p w = weight p v ∧ dst p w = dst p v := by
  have x := congrArg (Value.get 64) r.kept.2.2.2.2.2.1
  have bx := congrArg (Value.get 64) r.kept.1
  have cx := congrArg (Value.get 64) r.cx
  cases p <;> exact ⟨x,by first | exact bx | exact cx,by first | exact x | exact bx⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem chunk (p : Phase) (v : Regs) {m : KernelData} (mx : MxcsrMasked v)
    (x : Readable m (word v 14+word v 0) 16) (weights : Readable m (weight p v+word v 0) 16)
    (out : Writable img.code m (dst p v+word v 0) 16) :
    ∃ w n, StepsLe img 8 (start p π v m)
        (if word v 0+16 = word v 2 then finish p π w n else start p π w n) ∧
      word w 0 = word v 0+16 ∧ Registers v w ∧ KeptBytes m n [(dst p v+word v 0,16)] := by
  have move : ∃ w n, (start p π v m).blockStep img = .next
      (if word v 0+16 = word v 2 then finish p π w n else start p π w n) ∧
      word w 0 = word v 0+16 ∧ Registers v w ∧ KeptBytes m n [(dst p v+word v 0,16)] := by
    change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
    by_cases eq : word v 0+16 = word v 2
    all_goals
      first
      | (have f := eq_true eq; have rev := eq_true (Eq.symm eq))
      | (have f := eq_false eq; have rev := eq_false (Ne.symm eq))
      cases p <;> simp only [start,finish,header,weight,dst,atBlock,word] at x weights out f rev ⊢
    all_goals
      rw [Thread.blockStep_enter lookup]
      first | rw [b20_eval] | rw [b124_eval] | rw [b200_eval]
      extract_lets
      simp only [x,weights,out,mx,↓reduceIte,cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne]
      simp only [ne_eq,f,rev,not_true_eq_false,not_false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?_,?step,?_,?_,?_⟩
      case step => rfl
      · rfl
      · exact ⟨⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
      · exact KeptBytes.store ..
  obtain ⟨w,n,step,post⟩ := move
  exact ⟨w,n,StepsLe.blockAt lookup step (by cases p <;> decide : max 1 (counts (header p)).length ≤ 8),post⟩

/-- Multiply all 4,096 floats by the broadcast normalization coefficient and
    the weight vector. Final normalization writes in place. -/
theorem run (p : Phase) {v m} (zero : word v 0 = 0) (stop : word v 2 = 16384) (mx : MxcsrMasked v)
    (x : Readable m (word v 14) 16384) (weights : Readable m (weight p v) 16384)
    (out : Writable img.code m (dst p v) 16384) :
    ∃ w n, StepsLe img 8192 (start p π v m) (finish p π w n) ∧
      word w 0 = 16384 ∧ Registers v w ∧ KeptBytes m n [(dst p v,16384)] := by
  have loop (rem i : Nat) (pos : 0<rem) (total : i+rem=1024) (a : Regs) (k : KernelData)
      (regs : Registers v a) (index : word a 0 = BitVec.ofNat 64 (16*i)) (frame : KeptBytes m k [(dst p v,16384)]) :
      ∃ w n, StepsLe img (8*rem) (start p π a k) (finish p π w n) ∧
        word w 0 = 16384 ∧ Registers v w ∧ KeptBytes m n [(dst p v,16384)] := by
    induction rem generalizing i a k with
    | zero => omega
    | succ r ih =>
      obtain ⟨xa,wa,da⟩ := regs.buffers p
      have fits : Fits (16*i) 16 16384 := ⟨by decide,by omega⟩
      obtain ⟨b,n,go,advance,live,store⟩ := chunk lookup p a (MxcsrMasked.of_saved regs.kept.2.2.2.2.2.2.2 mx)
        (by rw [xa,index]; exact frame.readable (fits.read x)) (by rw [wa,index]; exact frame.readable (fits.read weights))
        (by rw [da,index]; exact frame.writable (fits.write out))
      rw [da,index] at store
      have addr := toNat_add_ofNat out.1 (by omega : 16*i < 16384)
      have nextFrame := frame.extend store (List.mem_singleton_self _) (by rw [addr]; omega) (by rw [addr]; omega) out.1
      have next : word a 0+16 = BitVec.ofNat 64 (16*(i+1)) := by rw [index,Nat.mul_add,BitVec.ofNat_add]; rfl
      have end_ : word a 2 = 16384 := (congrArg (Value.get 64) regs.endOffset).trans stop
      rw [next,end_] at go
      cases r with
      | zero =>
        have last : 16*(i+1)=16384 := by omega
        rw [last,ite_eq_left (by decide : BitVec.ofNat 64 16384 = (16384 : BitVec 64))] at go
        exact ⟨b,n,go,by rw [advance,next,last]; rfl,regs.trans live,nextFrame⟩
      | succ r =>
        have diff : BitVec.ofNat 64 (16*(i+1)) ≠ 16384 := by
          intro eq
          have h := congrArg BitVec.toNat eq
          change HMod.hMod (16*(i+1)) (2^64) = 16384 at h
          rw [Nat.mod_eq_of_lt (by omega : 16*(i+1) < 2^64)] at h
          omega
        rw [ite_eq_right diff] at go
        obtain ⟨w,last,rest,post⟩ := ih (i+1) (by omega) (by omega) b n (regs.trans live) (advance.trans next) nextFrame
        exact ⟨w,last,(go.trans rest).mono (by omega),post⟩
  exact loop 1024 0 (by decide) rfl v m (.refl v) zero (KeptBytes.refl ..)

end ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Scale
