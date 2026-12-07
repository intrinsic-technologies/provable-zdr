import ProvableZdr.Llama2c.Musl.Fmt.Print.Count
import ProvableZdr.Llama2c.Img.Evals260

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- Formatter stack and control state needed after a literal or directive. -/
structure LoopRegs (v w : Regs) : Prop where
  sp : w[4] = v[4]
  bp : w[5] = v[5]
  df : w[22] = v[22]
  ctrl : savedControls w = savedControls v

theorem LoopRegs.trans {v w z} (a : LoopRegs v w) (b : LoopRegs w z) : LoopRegs v z :=
  ⟨b.sp.trans a.sp, b.bp.trans a.bp, b.df.trans a.df, b.ctrl.trans a.ctrl⟩

private theorem roomTest {n k : Nat} (fits : n+k ≤ intMax) :
    ¬(0x7fffffff#32 - (u64 n).setWidth 32).toInt < ((u64 k).setWidth 32).toInt := by
  rw [narrowCount, narrowCount, countRoom (by omega), signed32 (by omega), signed32 (by omega)]
  change ¬ ((intMax-n : Nat) : Int) < k
  omega

private theorem addCount {n k : Nat} (fits : n+k ≤ intMax) :
    (((u64 n).setWidth 32) + ((u64 k).setWidth 32)).setWidth 64 = u64 (n+k) := by
  rw [narrowCount, narrowCount, ← BitVec.ofNat_add, widenCount fits]

/-- The loop head checks the previous segment against the remaining count room
before inspecting the first format byte of the next segment. -/
theorem emitHead {m v p n k} (count : v[8].get 64 = u64 n) (prev : v[15].get 64 = u64 k)
    (ptr : v[14].get 64 = p) (fits : n+k ≤ intMax) :
    Walk 32 (block 14 Fn.printf_core.b14 v m) 16 Fn.printf_core.b16
      (fun w m' => LoopRegs v w ∧ m' = m ∧ w[8].get 64 = u64 n ∧ w[15].get 64 = u64 k ∧
        w[14].get 64 = p ∧ w[9].get 64 = 0x7fffffff#64) := by
  have good := roomTest fits
  change Walk (16+(16+0)) _ _ _ _
  emit_step Fn.printf_core.b14_eval [count, prev, good]
  emit_step Fn.printf_core.b15_eval []
  exact Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,count,prev,ptr,rfl⟩

private theorem narrowByte (b : BitVec 8) : (b.setWidth 64).setWidth 8 = b := by simp

/-- A nonterminal segment starts scanning at the format cursor with the new
count. This includes an empty literal immediately preceding a conversion. -/
theorem emitMore {m v p n k b} (count : v[8].get 64 = u64 n) (prev : v[15].get 64 = u64 k)
    (ptr : v[14].get 64 = p) (cap : v[9].get 64 = 0x7fffffff#64)
    (fits : n+k ≤ intMax) (rd : Readable m p 1) (byte : memLoad m p 8 = b) (nz : b ≠ 0#8) :
    Walk 32 (block 16 Fn.printf_core.b16 v m) 3 Fn.printf_core.b3
      (fun w m' => LoopRegs v w ∧ m' = m ∧ w[8].get 64 = u64 (n+k) ∧ w[9].get 64 = 0x7fffffff#64 ∧
        w[14].get 64 = p ∧ w[12].get 64 = p ∧ (w[0].get 64).setWidth 8 = b) := by
  change Walk (16+(16+0)) _ _ _ _
  emit_step Fn.printf_core.b16_eval [ptr,rd,byte,narrowByte,nz]
  emit_step Fn.printf_core.b17_eval []
  refine Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,?_,cap,ptr,ptr,narrowByte b⟩
  dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, value_get_mk]
  simp only [count, prev, addCount fits, value_get_mk]

/-- At the terminating NUL the same count update goes directly to the
emitting epilogue test. -/
theorem emitEnd {m v p n k} (count : v[8].get 64 = u64 n) (prev : v[15].get 64 = u64 k)
    (ptr : v[14].get 64 = p) (fits : n+k ≤ intMax) (rd : Readable m p 1)
    (nul : memLoad m p 8 = 0#8) :
    Walk 16 (block 16 Fn.printf_core.b16 v m) 554 Fn.printf_core.b554
      (fun w m' => LoopRegs v w ∧ m'=m ∧ w[8].get 64 = u64 (n+k)) := by
  change Walk (16+0) _ _ _ _
  emit_step Fn.printf_core.b16_eval [ptr,rd,nul]
  refine Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, value_get_mk]
  simp only [count, prev, addCount fits, value_get_mk]

end ProvableZdr.Llama2c.Musl.Fmt.Print
