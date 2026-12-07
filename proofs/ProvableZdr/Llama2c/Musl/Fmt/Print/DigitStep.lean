import ProvableZdr.Llama2c.Musl.Fmt.Print.Decimal
import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitHead
import ProvableZdr.Llama2c.Img.Evals275

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

/-- The decimal loop's preserved parser and payload state. -/
structure DigitRegs (v w : Regs) : Prop where
  loop : LoopRegs v w
  cursor : w[3]=v[3]
  count : w[8]=v[8]
  prefixLen : w[9]=v[9]
  end_ : w[10]=v[10]
  width : w[11]=v[11]
  literal : w[12]=v[12]
  flags : w[13]=v[13]
  prev : w[15]=v[15]
  reciprocal : w[6]=v[6]

theorem DigitRegs.trans {u v w} (a : DigitRegs u v) (b : DigitRegs v w) : DigitRegs u w :=
  ⟨a.loop.trans b.loop,b.cursor.trans a.cursor,b.count.trans a.count,b.prefixLen.trans a.prefixLen,
    b.end_.trans a.end_,b.width.trans a.width,b.literal.trans a.literal,b.flags.trans a.flags,
    b.prev.trans a.prev,b.reciprocal.trans a.reciprocal⟩

private theorem u64Nat {n : Nat} (fits : n ≤ 2^31) : (u64 n).toNat=n :=
  Nat.mod_eq_of_lt (by omega)

/-- One iteration divides RCX by ten and prepends the ASCII remainder. -/
theorem digitStep {v m p n} (fits : n ≤ 2^31) (large : 10 ≤ n)
    (src : v[1].get 64=u64 n) (mul : v[6].get 64=reciprocal) (ptr : v[14].get 64=p)
    (wr : Writable code m (p-1#64) 1) :
    Walk (16+(16+0)) (block 146 Fn.printf_core.b146 v m) 146 Fn.printf_core.b146
      (fun w m' => DigitRegs v w ∧ w[1].get 64=u64 (n/10) ∧ w[14].get 64=p-1#64 ∧
        m'=memStore m (p-1#64) (digit (n%10)).toBitVec) := by
  have gt : ¬(u64 n).toNat < 9 := by rw [u64Nat fits]; omega
  have ne : u64 n ≠ 9#64 := by
    intro h; have eq := congrArg BitVec.toNat h
    rw [u64Nat fits] at eq; change n=9 at eq; omega
  have quotient := div10 n fits
  have digit_ := rem10 n
  dsimp only at digit_
  rw [BitVec.add_assoc (BitVec.ofNat 64 (n/10))] at digit_
  emit_step Fn.printf_core.b146_eval [src,gt,ne]
  emit_step Fn.printf_core.b145_eval [src,mul,ptr,wr,quotient,digit_]
  refine Walk.here ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_⟩
  all_goals first | rfl | (try dsimp only [Vector.getElem_mk, List.getElem_toArray,List.getElem_cons_succ,
      List.getElem_cons_zero,value_get_mk] <;> simp only [quotient,digit_,value_get_mk])

end ProvableZdr.Llama2c.Musl.Fmt.Print
