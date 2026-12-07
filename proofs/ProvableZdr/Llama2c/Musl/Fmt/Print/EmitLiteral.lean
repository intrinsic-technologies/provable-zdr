import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitHead
import ProvableZdr.Llama2c.Img.Evals259

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

abbrev roomStore (m : KernelData) (B : BitVec 64) (n : Nat) :=
  memStore m (B+128#64) (u32 (intMax-n))

private theorem lengthFits {n l : Nat} (fits : n+l ≤ intMax) :
    ((u64 l == cbwSpec 64 (0x7fffffff#32 - (u64 n).setWidth 32)) ||
      decide ((u64 l).toInt < (cbwSpec 64 (0x7fffffff#32 - (u64 n).setWidth 32)).toInt)) = true := by
  have room : cbwSpec 64 (0x7fffffff#32 - (u64 n).setWidth 32) = u64 (intMax-n) := by
    rw [narrowCount, countRoom (by omega)]
    exact extendCount (by omega)
  rw [room]
  by_cases eq : l = intMax-n
  · simp [eq]
  · have lt : (u64 l).toInt < (u64 (intMax-n)).toInt := by
      rw [signed64 (by omega), signed64 (by omega)]
      change (l : Int) < ((intMax-n : Nat) : Int)
      omega
    simp [lt]

/-- Blocks 9 through 11 check the literal against the remaining count,
spill that room, and select the actual writer for a FILE with no error. -/
theorem literalReadyFor (blocked : Bool) {m v B f p q n l}
    (fr : Region m B 336) (bp : v[5].get 64 = B+320#64)
    (file : memLoad m (B+144#64) 64 = f) (nonnull : f ≠ 0#64)
    (rd : Readable (roomStore m B n) f 1) (flag : if blocked then memLoad (roomStore m B n) f 8 &&& 32#8 ≠ 0#8 else memLoad (roomStore m B n) f 8 &&& 32#8 = 0#8)
    (cnt : v[8].get 64 = u64 n) (max_ : v[9].get 64 = 0x7fffffff#64)
    (start : v[14].get 64 = p) (end_ : v[12].get 64 = q) (bx : v[3].get 64 = q)
    (len : q-p = u64 l) (fits : n+l ≤ intMax) :
    Walk (16+(16+(16+0))) (block 9 Fn.printf_core.b9 v m) (if blocked then 12 else 18) (if blocked then Fn.printf_core.b12 else Fn.printf_core.b18)
      (fun w m' => LoopRegs v w ∧ m'=roomStore m B n ∧ w[0].get 64 = f ∧
        w[8].get 64 = u64 n ∧ w[14].get 64 = p ∧ w[12].get 64 = u64 l ∧
        w[15].get 64 = u64 l ∧ w[3].get 64 = q) := by
  have good := lengthFits fits
  have room := countRoom (n := n) (by omega)
  have wide := widenCount (n := l) (by omega : l ≤ intMax)
  unfold roomStore at rd flag ⊢
  cases blocked <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at flag ⊢
    emit_step Fn.printf_core.b9_eval [bp,start,end_,len,cnt,max_,fr.wrL,good]
    emit_step Fn.printf_core.b10_eval [bp,fr.rdL,fr.skipL,file,nonnull]
    emit_step Fn.printf_core.b11_eval [narrowCount,room,rd,flag]
    refine Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,?_,?_,cnt,start,?_,?_,bx⟩
    all_goals first | rfl | (dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
    List.getElem_cons_zero, value_get_mk] <;> simp only [wide, value_get_mk]))

theorem literalReady {m v B f p q n l}
    (fr : Region m B 336) (bp : v[5].get 64 = B+320#64)
    (file : memLoad m (B+144#64) 64 = f) (nonnull : f ≠ 0#64)
    (rd : Readable (roomStore m B n) f 1) (clear : memLoad (roomStore m B n) f 8 &&& 32#8 = 0#8)
    (cnt : v[8].get 64 = u64 n) (max_ : v[9].get 64 = 0x7fffffff#64)
    (start : v[14].get 64 = p) (end_ : v[12].get 64 = q) (bx : v[3].get 64 = q)
    (len : q-p = u64 l) (fits : n+l ≤ intMax) :
    Walk (16+(16+(16+0))) (block 9 Fn.printf_core.b9 v m) 18 Fn.printf_core.b18
      (fun w m' => LoopRegs v w ∧ m'=roomStore m B n ∧ w[0].get 64 = f ∧
        w[8].get 64 = u64 n ∧ w[14].get 64 = p ∧ w[12].get 64 = u64 l ∧
        w[15].get 64 = u64 l ∧ w[3].get 64 = q) :=
  literalReadyFor false fr bp file nonnull rd clear cnt max_ start end_ bx len fits

end ProvableZdr.Llama2c.Musl.Fmt.Print
