import ProvableZdr.Llama2c.Compute.Forward.Softmax.Maximum

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Maximum (Live)
set_option maxRecDepth 18000

theorem liveTrans {v w z : Regs} (a : Live v w) (b : Live w z) : Live v z :=
  ⟨a.kept.trans b.kept,b.r9.trans a.r9⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem divide4 {v : Regs} {m} (mx : MxcsrMasked v)
    (rd : Readable m (word v 0) 16) (wr : Writable img.code m (word v 0) 16) :
    ∃ w n, StepsLe img 17 (atBlock 72 (b72 π) v m)
      (if word v 0+16=word v 2 then atBlock 73 (b73 π) w n else atBlock 72 (b72 π) w n) ∧
      word w 0 = word v 0+16 ∧ word w 2 = word v 2 ∧ Live v w ∧ KeptBytes m n [(word v 0,16)] := by
  have step : ∃ w n, (atBlock 72 (b72 π) v m).blockStep img = .next
      (if word v 0+16=word v 2 then atBlock 73 (b73 π) w n else atBlock 72 (b72 π) w n) ∧
      word w 0 = word v 0+16 ∧ word w 2 = word v 2 ∧ Live v w ∧ KeptBytes m n [(word v 0,16)] := by
    change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
    by_cases last : word v 0+16=word v 2
    all_goals
      first | (have flag := eq_false last) | (have flag := eq_true last)
      simp only [atBlock,word] at rd wr flag ⊢
      rw [Thread.blockStep_enter lookup,b72_eval]
      extract_lets
      simp only [rd,wr,mx,cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne,↓reduceIte]
      simp only [ne_eq,flag,not_true_eq_false,not_false_eq_true,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?_,?go,?_,?_,?_,?_⟩
      case go => rfl
      · rfl
      · rfl
      · exact ⟨by scalar_keep_regs v,rfl⟩
      · exact KeptBytes.store ..
  obtain ⟨w,n,go,rest⟩ := step
  exact ⟨w,n,StepsLe.blockAt lookup go (by decide : max 1 (counts 72).length ≤ 17),rest⟩

/-- Execute the four-score in-place divisions. The straight-line tail can use
    the restored head width in R9 even when every packed division sets FP flags. -/
theorem packed {v : Regs} {m cells} (positive : 0<cells)
    (limit : word v 2 = word v 0 + BitVec.ofNat 64 (16*cells)) (mx : MxcsrMasked v)
    (rd : Readable m (word v 0) (16*cells)) (wr : Writable img.code m (word v 0) (16*cells)) :
    ∃ w n, StepsLe img (17*cells) (atBlock 72 (b72 π) v m) (atBlock 73 (b73 π) w n) ∧
      Live v w ∧ KeptBytes m n [(word v 0,16*cells)] := by
  let ptr (i : Nat) := word v 0 + BitVec.ofNat 64 (16*i)
  have loop (remaining i : Nat) (pos : 0<remaining) (total : i+remaining=cells)
      (u : Regs) (k : KernelData) (regs : Live v u)
      (cursor : word u 0 = ptr i) (stop : word u 2 = ptr cells)
      (frame : KeptBytes m k [(word v 0,16*cells)]) :
      ∃ w n, StepsLe img (17*remaining) (atBlock 72 (b72 π) u k) (atBlock 73 (b73 π) w n) ∧
        Live v w ∧ KeptBytes m n [(word v 0,16*cells)] := by
    induction remaining generalizing i u k with
    | zero => omega
    | succ r ih =>
      have fit : Fits (16*i) 16 (16*cells) := ⟨by decide,by omega⟩
      obtain ⟨z,t,go,inc,same,uz,store⟩ := divide4 lookup
        (MxcsrMasked.of_saved regs.kept.2.2.2.2.2.2.2 mx)
        (by rw [cursor]; exact frame.readable (fit.read rd))
        (by rw [cursor]; exact frame.writable (fit.write wr))
      rw [cursor] at store
      have addr := toNat_add_ofNat wr.1 (by omega : 16*i<16*cells)
      change (ptr i).toNat = _ at addr
      have updated := frame.extend store (List.mem_singleton_self _) (by rw [addr]; omega)
        (by rw [addr]; omega) wr.1
      have next : word u 0+16 = ptr (i+1) := by rw [cursor]; simp [ptr,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
      rw [next,stop] at go
      cases r with
      | zero =>
        have end_ : i+1=cells := by omega
        rw [end_,ite_eq_left rfl] at go
        exact ⟨z,t,go,liveTrans regs uz,updated⟩
      | succ r =>
        have ne : ptr (i+1) ≠ ptr cells := by
          intro eq
          have offs := (BitVec.add_right_inj (word v 0)).mp eq
          have sizes := congrArg BitVec.toNat offs
          simp only [BitVec.toNat_ofNat] at sizes
          have room := wr.1
          change _ ≤ 2^47 at room
          omega
        rw [ite_eq_right ne] at go
        obtain ⟨w,n,tail,rest⟩ := ih (i+1) (by omega) (by omega) z t (liveTrans regs uz)
          (inc.trans next) (same.trans stop) updated
        exact ⟨w,n,(go.trans tail).mono (by omega),rest⟩
  exact loop cells 0 positive (Nat.zero_add _) v m ⟨Keep.refl _,rfl⟩ (by simp [ptr]) limit (KeptBytes.refl ..)

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
