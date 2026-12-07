import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Img.Evals50
import ProvableZdr.Llama2c.Img.Evals73
import ProvableZdr.Llama2c.Img.Evals86

namespace ProvableZdr.Llama2c.Compute.Forward.RMSNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

set_option maxRecDepth 16000

inductive Phase where
  | attention | ffn | finalNorm

def Phase.header : Phase → Nat
  | .attention => 8 | .ffn => 114 | .finalNorm => 191

noncomputable def Phase.atHeader (p : Phase) (π : Placement) := atBlock p.header (match p with
  | .attention => b8 π | .ffn => b114 π | .finalNorm => b191 π)

noncomputable def Phase.after (p : Phase) (π : Placement) := atBlock (p.header+1) (match p with
  | .attention => b9 π | .ffn => b115 π | .finalNorm => b192 π)

def Phase.ptr (p : Phase) (v : Regs) := match p with
  | .finalNorm => word v 2 | _ => word v 0

def Phase.stop (p : Phase) (v : Regs) := match p with
  | .finalNorm => word v 0 | _ => word v 2

structure Stable (p : Phase) (v w : Regs) : Prop where
  kept : Keep v w
  stop : p.stop w = p.stop v
  cx : w[1] = v[1]
  si : w[6] = v[6]
  di : w[7] = v[7]
  r8 : w[8] = v[8]
  r9 : w[9] = v[9]
  r10 : w[10] = v[10]
  r11 : w[11] = v[11]
  divisor : w[26] = v[26]

private theorem Stable.refl (p : Phase) (v : Regs) : Stable p v v :=
  ⟨Keep.refl v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem Stable.trans {p v w z} (a : Stable p v w) (b : Stable p w z) : Stable p v z :=
  ⟨a.kept.trans b.kept,b.stop.trans a.stop,b.cx.trans a.cx,b.si.trans a.si,b.di.trans a.di,
    b.r8.trans a.r8,b.r9.trans a.r9,b.r10.trans a.r10,b.r11.trans a.r11,b.divisor.trans a.divisor⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem scanFour (p : Phase) {v : Regs} {m} (read : Readable m (p.ptr v) 16) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 25 (p.atHeader π v m)
      (if p.ptr v+16 = p.stop v then p.after π w m else p.atHeader π w m) ∧
      p.ptr w = p.ptr v+16 ∧ Stable p v w := by
  have step : ∃ w, (p.atHeader π v m).blockStep img = .next
      (if p.ptr v+16 = p.stop v then p.after π w m else p.atHeader π w m) ∧
      p.ptr w = p.ptr v+16 ∧ Stable p v w := by
    change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
    by_cases eq : p.ptr v+16 = p.stop v
    all_goals
      first
      | (have flag := eq_true eq; have rev := eq_true (Eq.symm eq))
      | (have flag := eq_false eq; have rev := eq_false (Ne.symm eq))
      cases p <;> simp only [Phase.atHeader,Phase.after,Phase.header,Phase.ptr,Phase.stop,atBlock,word] at flag rev read ⊢
    all_goals
      rw [Thread.blockStep_enter lookup]
      first | rw [b8_eval] | rw [b114_eval] | rw [b191_eval]
      extract_lets
      simp only [read,mx,↓reduceIte,cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne]
      simp only [ne_eq,flag,rev,not_true_eq_false,not_false_eq_true,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?go,?_,?_⟩
      case go => rfl
      · rfl
      · exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,go,rest⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases p <;> decide : max 1 (counts p.header).length ≤ 25),rest⟩

/-- All three release RMSnorm reductions read 4,096 floats in 1,024 packed loads.
    Memory, XMM3 and the live integer registers survive. Attention and final RMSnorm
    use XMM3 as their divisor. FFN RMSnorm loads its divisor from RSP+196. -/
theorem scan (p : Phase) {v : Regs} {m} (read : Readable m (p.ptr v) 16384) (mx : MxcsrMasked v)
    (stop : p.stop v = p.ptr v+16384) :
    ∃ w, StepsLe img 25600 (p.atHeader π v m) (p.after π w m) ∧ p.ptr w = p.stop v ∧ Stable p v w := by
  let cell := fun i : Nat => p.ptr v + BitVec.ofNat 64 (16*i)
  have advance (i : Nat) : cell i+16 = cell (i+1) := by simp [cell,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
  have loop (remaining i : Nat) (positive : 0 < remaining) (total : i+remaining=1024)
      (u : Regs) (r : Stable p v u) (ix : p.ptr u = cell i) :
      ∃ w, StepsLe img (25*remaining) (p.atHeader π u m) (p.after π w m) ∧ p.ptr w = p.stop v ∧ Stable p v w := by
    induction remaining generalizing i u with
    | zero => omega
    | succ j ih =>
      have fit : Fits (16*i) 16 16384 := ⟨by decide,by omega⟩
      obtain ⟨w,go,bump,regs⟩ := scanFour lookup p (by rw [ix]; exact fit.read read)
        (MxcsrMasked.of_saved r.kept.2.2.2.2.2.2.2 mx)
      rw [ix,advance,r.stop] at go
      have atNext := bump.trans ((congrArg (·+16) ix).trans (advance i))
      cases j with
      | zero =>
        have last : i+1=1024 := by omega
        have doneAt : cell (i+1) = p.stop v := by rw [last,stop]; rfl
        rw [ite_eq_left doneAt] at go
        exact ⟨w,go,atNext.trans doneAt,r.trans regs⟩
      | succ j =>
        have ne : cell (i+1) ≠ p.stop v := by
          rw [stop]
          intro eq
          have size := congrArg BitVec.toNat ((BitVec.add_right_inj (p.ptr v)).mp eq)
          simp only [BitVec.toNat_ofNat] at size
          have small : 16*(i+1) < 2^64 := by omega
          rw [Nat.mod_eq_of_lt small] at size
          change 16*(i+1) = 16384 at size
          omega
        rw [ite_eq_right ne] at go
        obtain ⟨z,tail,h⟩ := ih (i+1) (by omega) (by omega) w (r.trans regs) atNext
        exact ⟨z,(go.trans tail).mono (by omega),h⟩
  exact loop 1024 0 (by decide) rfl v (.refl ..) (by simp [cell])

end ProvableZdr.Llama2c.Compute.Forward.RMSNorm
