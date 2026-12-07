import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Img.Evals38
import ProvableZdr.Llama2c.Img.Evals39

namespace ProvableZdr.Llama2c.Compute.Matmul.Dot
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.matmul
set_option maxRecDepth 12000

/-- The vector dot-product loop only changes RDX among the GPRs. -/
structure Preserves (v w : Regs) : Prop where
  saved : Keep v w
  ax : w[0] = v[0]
  cx : w[1] = v[1]
  si : w[6] = v[6]
  di : w[7] = v[7]
  r8 : w[8] = v[8]
  r9 : w[9] = v[9]
  r10 : w[10] = v[10]
  r11 : w[11] = v[11]

theorem Preserves.trans {a b c : Regs} (p : Preserves a b) (q : Preserves b c) : Preserves a c :=
  ⟨p.saved.trans q.saved, q.ax.trans p.ax, q.cx.trans p.cx, q.si.trans p.si, q.di.trans p.di,
   q.r8.trans p.r8, q.r9.trans p.r9, q.r10.trans p.r10, q.r11.trans p.r11⟩

local macro "unchanged" : tactic => `(tactic|
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)

def atBlock (j : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"matmul", j, 0, ⟨v, body, m⟩, []⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "matmul" = some (ir π))
include lookup

private theorem loadPair {m : KernelData} (v : Regs)
    (weight : Readable m (word v 1 + word v 2) 16)
    (input : Readable m (word v 9 + word v 2) 16) :
    ∃ w, StepsLe img 10 (atBlock 10 (b10 π) v m) (atBlock 11 (b11 π) w m) ∧
      word w 2 = word v 2 + 16 ∧ Preserves v w := by
  obtain ⟨w, move, rest⟩ : ∃ w, (atBlock 10 (b10 π) v m).blockStep img =
      .next (atBlock 11 (b11 π) w m) ∧ word w 2 = word v 2 + 16 ∧ Preserves v w := by
    change Readable m (Value.get 64 v[1] + Value.get 64 v[2]) 16 at weight
    change Readable m (Value.get 64 v[9] + Value.get 64 v[2]) 16 at input
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b10_eval]
    simp only [weight, input, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?advance, ?_, ?_⟩
    case advance => rfl
    · rfl
    · unchanged
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 10).length ≤ 10), rest⟩

private theorem mulAdd {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 10 (atBlock 11 (b11 π) v m)
      (if word v 8 ≠ word v 2 then atBlock 10 (b10 π) w m else atBlock 12 (b12 π) w m) ∧
      word w 2 = word v 2 ∧ Preserves v w := by
  have br : ((!(cmpSpec (Value.get 64 v[8]) (Value.get 64 v[2])).ZF) = true) ↔ word v 8 ≠ word v 2 := by
    rw [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne]; rfl
  obtain ⟨w, move, rest⟩ : ∃ w, (atBlock 11 (b11 π) v m).blockStep img =
      .next (if word v 8 ≠ word v 2 then atBlock 10 (b10 π) w m else atBlock 12 (b12 π) w m) ∧
      word w 2 = word v 2 ∧ Preserves v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b11_eval]
    simp only [propext br]
    by_cases eq : word v 8 ≠ word v 2
    · simp only [ite_eq_left eq, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?advance, ?_, ?_⟩
      case advance => rfl
      · rfl
      · unchanged
    · simp only [ite_eq_right eq, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?advance, ?_, ?_⟩
      case advance => rfl
      · rfl
      · unchanged
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 11).length ≤ 10), rest⟩

/-- Four pairs of unaligned 16-byte loads cover exactly one 64-byte quantization group. -/
theorem group {m : KernelData} (v : Regs) (start : word v 2 = 0) (stop : word v 8 = 64)
    (weight : Readable m (word v 1) 64) (input : Readable m (word v 9) 64) :
    ∃ w, StepsLe img 80 (atBlock 10 (b10 π) v m) (atBlock 12 (b12 π) w m) ∧
      word w 2 = 64 ∧ Preserves v w := by
  have loop (remaining : Nat) (positive : 0 < remaining) (i : Nat) (sum : i + remaining = 4)
      (u : Regs) (ptr : word u 2 = BitVec.ofNat 64 (16*i)) (fin : word u 8 = 64)
      (wt : word u 1 = word v 1) (xt : word u 9 = word v 9) :
      ∃ w, StepsLe img (20*remaining) (atBlock 10 (b10 π) u m) (atBlock 12 (b12 π) w m) ∧
        word w 2 = 64 ∧ Preserves u w := by
    induction remaining generalizing i u with
    | zero => omega
    | succ k ih =>
      have cells {a : BitVec 64} (r : Readable m a 64) :
          Readable m (a + BitVec.ofNat 64 (16*i)) 16 := by
        apply r.sub
        all_goals rw [toNat_add_ofNat r.1 (by omega : 16*i < 64)]; omega
      obtain ⟨t, load, advance, registers⟩ := loadPair lookup u (by rw [wt,ptr]; exact cells weight)
        (by rw [xt,ptr]; exact cells input)
      obtain ⟨w, add, keepDx, more⟩ := mulAdd lookup (m := m) t
      have idx : word t 2 = BitVec.ofNat 64 (16*(i+1)) := by
        rw [advance, ptr, Nat.mul_add, BitVec.ofNat_add]; rfl
      have limit : word t 8 = 64 := (congrArg (Value.get 64) registers.r8).trans fin
      have kept := registers.trans more
      cases k with
      | zero =>
        have last : i = 3 := by omega
        subst i
        have equal : word t 8 = word t 2 := limit.trans idx.symm
        rw [ite_eq_right (not_not_intro equal)] at add
        exact ⟨w, load.trans add, keepDx.trans idx, kept⟩
      | succ k =>
        have neq : word t 8 ≠ word t 2 := by
          rw [limit,idx]
          intro eq
          have eqNat := congrArg BitVec.toNat eq
          simp only [BitVec.toNat_ofNat] at eqNat
          change 64 = _ at eqNat
          omega
        rw [ite_eq_left neq] at add
        obtain ⟨z, tail, endPtr, endRegs⟩ := ih (by omega) (i+1) (by omega) w (keepDx.trans idx)
          ((congrArg (Value.get 64) more.r8).trans limit)
          ((congrArg (Value.get 64) kept.cx).trans wt) ((congrArg (Value.get 64) kept.r9).trans xt)
        exact ⟨z, ((load.trans add).trans tail).mono (by omega), endPtr, kept.trans endRegs⟩
  exact loop 4 (by decide) 0 rfl v start stop rfl rfl

end ProvableZdr.Llama2c.Compute.Matmul.Dot
