import ProvableZdr.Llama2c.Musl.Fmt.X87Eval
import ProvableZdr.Llama2c.Basic.Common
import X86Proofs.Instructions.Muls.Operation
import X86Proofs.Instructions.Cvtsi2s.Operation
import X86Proofs.Instructions.Movss.Operation

/-! The x87 and SSE facts on the `atof("0")` path: status- and tag-word
identities, the twelve-entry instruction state of the two binary64 transfers,
and the SSE product `(double)1 * 0.0` that decfloat loads. -/

namespace ProvableZdr.Llama2c.Musl.Fmt
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs

/-! ### Status and tag words -/

private theorem and_mask_bit (x : BitVec 16) (i : Nat) (_hi : i < 16) (m : BitVec 16) (hm : m.getLsbD i = true) :
    (x &&& m).getLsbD i = x.getLsbD i := by
  simp [BitVec.getLsbD_and, hm]

theorem fswTop_fswRest (x : BitVec 16) : fswTop (fswRest x) = fswTop x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fswTop, fswRest, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have mask : ∀ j < 3, (0xB8FF#16).getLsbD (11 + j) = true := by decide
  rw [and_mask_bit x (11 + i) (by omega) _ (mask i hi)]

theorem fswES_fswRest (x : BitVec 16) : fswES (fswRest x) = fswES x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fswES, fswRest, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have mask : ∀ j < 1, (0xB8FF#16).getLsbD (7 + j) = true := by decide
  rw [and_mask_bit x (7 + i) (by omega) _ (mask i hi)]

theorem fswRest_fswRest (x : BitVec 16) : fswRest (fswRest x) = fswRest x := by
  simp only [fswRest, BitVec.and_assoc]
  rfl

theorem fswOrFlags_zero (x : BitVec 16) : fswOrFlags x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fswOrFlags]
  rw [getLsbD_setSlice _ _ _ _ _ hi]
  split
  · rename_i h
    have h6 : i < 6 := by omega
    simp [h6]
  · rfl

theorem fswTop_fswSetTop (x : BitVec 16) (t : BitVec 3) : fswTop (fswSetTop x t) = t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fswTop, fswSetTop, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp [show 11 ≤ 11 + i ∧ 11 + i < 11 + 3 by omega]

theorem fswES_fswSetTop (x : BitVec 16) (t : BitVec 3) : fswES (fswSetTop x t) = fswES x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fswES, fswSetTop, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp [show ¬ (11 ≤ 7 + i ∧ 7 + i < 11 + 3) by omega]

theorem fswRest_fswSetTop (x : BitVec 16) (t : BitVec 3) :
    fswRest (fswSetTop x t) = fswSetTop (fswRest x) t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fswRest, fswSetTop, BitVec.getLsbD_and]
  rw [getLsbD_setSlice _ _ _ _ _ hi, getLsbD_setSlice _ _ _ _ _ hi]
  split
  · rename_i h
    have mask : ∀ j < 3, (0xB8FF#16).getLsbD (11 + j) = true := by decide
    have : (0xB8FF#16).getLsbD i = true := by
      have := mask (i - 11) (by omega); rwa [show 11 + (i - 11) = i by omega] at this
    simp [this]
  · simp [BitVec.getLsbD_and]

theorem fswSetTop_fswSetTop (x : BitVec 16) (a b : BitVec 3) :
    fswSetTop (fswSetTop x a) b = fswSetTop x b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fswSetTop]
  rw [getLsbD_setSlice _ _ _ _ _ hi, getLsbD_setSlice _ _ _ _ _ hi,
    getLsbD_setSlice _ _ _ _ _ hi]
  split <;> rfl

theorem fswSetTop_self (x : BitVec 16) : fswSetTop x (fswTop x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fswSetTop, fswTop]
  rw [getLsbD_setSlice _ _ _ _ _ hi]
  split
  · rename_i h
    simp only [BitVec.getLsbD_extractLsb', show i - 11 < 3 by omega, decide_true, Bool.true_and]
    congr 1; omega
  · rfl

theorem ftwSet_ftwSet (t : BitVec 16) (r : BitVec 3) (a b : BitVec 2) :
    ftwSet (ftwSet t r a) r b = ftwSet t r b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ftwSet]
  rw [getLsbD_setSlice _ _ _ _ _ hi, getLsbD_setSlice _ _ _ _ _ hi,
    getLsbD_setSlice _ _ _ _ _ hi]
  split <;> rfl

theorem ftwSet_ftwTag (t : BitVec 16) (r : BitVec 3) : ftwSet t r (ftwTag t r) = t := by
  have hr := r.isLt
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ftwSet, ftwTag]
  rw [getLsbD_setSlice _ _ _ _ _ hi]
  split
  · rename_i h
    simp only [BitVec.getLsbD_extractLsb', show i - r.toNat * 2 < 2 by omega, decide_true, Bool.true_and]
    congr 1; omega
  · rfl

theorem bv3_add7 (t : BitVec 3) : t + 7 = t - 1 := by revert t; decide
theorem bv3_sub1_add1 (t : BitVec 3) : t - 1 + 1 = t := by revert t; decide

/-! ### The x87 transfers' instruction state -/

/-- The operands of `fldl` and `fstpl` as the generator lists them. -/
abbrev x87Entries (v : CFG.Values Value Reg.count) : List (Reg × Value) :=
  [(Reg.fpr 0, v[40]), (Reg.fpr 1, v[41]), (Reg.fpr 2, v[42]), (Reg.fpr 3, v[43]), (Reg.fpr 4, v[44]),
    (Reg.fpr 5, v[45]), (Reg.fpr 6, v[46]), (Reg.fpr 7, v[47]), (Reg.fsw, v[48]), (Reg.ftw, v[50]),
    (Reg.fcw, v[51]), (Reg.gpr 4, v[4])]

theorem ite_true_inst {α : Sort _} {h : Decidable True} (a b : α) : @ite α True h a b = a := by
  cases h with | isTrue _ => rfl | isFalse n => exact absurd trivial n
theorem ite_false_inst {α : Sort _} {h : Decidable False} (a b : α) : @ite α False h a b = b := by
  cases h with | isTrue t => exact t.elim | isFalse _ => rfl

/-- The physical register file of the lifted arguments. -/
def fprArg (v : CFG.Values Value Reg.count) (r : BitVec 3) : BitVec 80 :=
  (v[40 + r.toNat]'(by have := r.isLt; change 40 + r.toNat < 55; omega)).get 80

section Entries
variable (p : BitVec 64) (v : CFG.Values Value Reg.count) (m : KernelData)

theorem entries_fsw : (Reg.fsw.read (stateOf p (x87Entries v) m)).get 16 = fswRest (v[48].get 16) := by
  simp only [x87Entries, read_stateOf_cons_kernel]
  simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_fsw_kernel]
  simp only [Value.get, BitVec.setWidth_eq]
theorem entries_ftw : (Reg.ftw.read (stateOf p (x87Entries v) m)).get 16 = v[50].get 16 := by
  simp only [x87Entries, read_stateOf_cons_kernel]
  simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_ftw_kernel]
  simp only [Value.get, BitVec.setWidth_eq]
theorem entries_fcw : (Reg.fcw.read (stateOf p (x87Entries v) m)).get 16 = v[51].get 16 := by
  simp only [x87Entries, read_stateOf_cons_kernel]
  simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_fcw_kernel]
  simp only [Value.get, BitVec.setWidth_eq]
theorem entries_rsp : ((Reg.gpr 4).read (stateOf p (x87Entries v) m)).get 64 = v[4].get 64 := by
  simp only [x87Entries, read_stateOf_cons_kernel]
  simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_gpr_kernel]
  simp only [Value.get, BitVec.setWidth_eq]
theorem entries_fpr (r : BitVec 3) : ((Reg.fpr r).read (stateOf p (x87Entries v) m)).get 80 = fprArg v r := by
  have h0 : ((Reg.fpr 0).read (stateOf p (x87Entries v) m)).get 80 = v[40].get 80 := by
    simp only [x87Entries, read_stateOf_cons_kernel]
    simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_fpr_kernel]
    simp only [Value.get, BitVec.setWidth_eq]
  have h1 : ((Reg.fpr 1).read (stateOf p (x87Entries v) m)).get 80 = v[41].get 80 := by
    simp only [x87Entries, read_stateOf_cons_kernel]
    simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_fpr_kernel]
    simp only [Value.get, BitVec.setWidth_eq]
  have h2 : ((Reg.fpr 2).read (stateOf p (x87Entries v) m)).get 80 = v[42].get 80 := by
    simp only [x87Entries, read_stateOf_cons_kernel]
    simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_fpr_kernel]
    simp only [Value.get, BitVec.setWidth_eq]
  have h3 : ((Reg.fpr 3).read (stateOf p (x87Entries v) m)).get 80 = v[43].get 80 := by
    simp only [x87Entries, read_stateOf_cons_kernel]
    simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_fpr_kernel]
    simp only [Value.get, BitVec.setWidth_eq]
  have h4 : ((Reg.fpr 4).read (stateOf p (x87Entries v) m)).get 80 = v[44].get 80 := by
    simp only [x87Entries, read_stateOf_cons_kernel]
    simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_fpr_kernel]
    simp only [Value.get, BitVec.setWidth_eq]
  have h5 : ((Reg.fpr 5).read (stateOf p (x87Entries v) m)).get 80 = v[45].get 80 := by
    simp only [x87Entries, read_stateOf_cons_kernel]
    simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_fpr_kernel]
    simp only [Value.get, BitVec.setWidth_eq]
  have h6 : ((Reg.fpr 6).read (stateOf p (x87Entries v) m)).get 80 = v[46].get 80 := by
    simp only [x87Entries, read_stateOf_cons_kernel]
    simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_fpr_kernel]
    simp only [Value.get, BitVec.setWidth_eq]
  have h7 : ((Reg.fpr 7).read (stateOf p (x87Entries v) m)).get 80 = v[47].get 80 := by
    simp only [x87Entries, read_stateOf_cons_kernel]
    simp (config := { decide := true }) only [↓reduceIte, Reg.read_write_fpr_kernel]
    simp only [Value.get, BitVec.setWidth_eq]
  have cases : ∀ r : BitVec 3, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by decide
  rcases cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem entries_ok_false :
    X87StackOk false (stateOf p (x87Entries v) m) ↔
      FcwMasked (v[51].get 16) ∧ fswES (v[48].get 16) = 0 ∧
        ftwTag (v[50].get 16) (fswTop (v[48].get 16) + 7) = 3 := by
  rw [X87StackOk_reg, entries_fsw, entries_ftw, entries_fcw, fswTop_fswRest, fswES_fswRest]
  simp

theorem entries_ok_true :
    X87StackOk true (stateOf p (x87Entries v) m) ↔
      FcwMasked (v[51].get 16) ∧ fswES (v[48].get 16) = 0 ∧
        ftwTag (v[50].get 16) (fswTop (v[48].get 16)) ≠ 3 ∧
        X87ToFloatOk 64 (v[51].get 16) (fprArg v (fswTop (v[48].get 16))) := by
  rw [X87StackOk_reg, entries_fsw, entries_ftw, entries_fcw, fswTop_fswRest, fswES_fswRest, entries_fpr]
  simp

theorem entries_fstp64Value :
    fstp64Value (stateOf p (x87Entries v) m) =
      x87ToFloat 64 (v[51].get 16) (fprArg v (fswTop (v[48].get 16))) := by
  simp only [fstp64Value, read_fcw_reg, x87Top_reg, read_fpr_reg, entries_fcw, entries_fsw, entries_fpr,
    fswTop_fswRest]

theorem entries_addr_none (q : BitVec 64) :
    (AddrMode.sib 4 none 0 .none).addr (stateOf p (x87Entries v) m) q = v[4].get 64 := by
  rw [addr_sib_none_kernel]
  exact entries_rsp p v m

theorem entries_addr_d8 (d : BitVec 8) (q : BitVec 64) :
    (AddrMode.sib 4 none 0 (.d8 d)).addr (stateOf p (x87Entries v) m) q = v[4].get 64 + d.signExtend 64 := by
  rw [addr_sib_d8_kernel]
  exact congrArg (· + d.signExtend 64) (entries_rsp p v m)

end Entries

/-! ### `(double)sign * 0.0` -/

/-- The MXCSR at the release call: Linux's initial control and reserved bits
with any sticky exception flags. -/
def MxDefault (mx : BitVec 32) : Prop := ∃ s : BitVec 6, mx = 0x1f80 ||| s.setWidth 32

set_option maxRecDepth 100000 in
theorem product_table : ∀ s : BitVec 6,
    let mx := (0x1f80 : BitVec 32) ||| s.setWidth 32
    mx.extractLsb' 7 6 = 63 ∧ cvtsi2sFlags 32 64 mx 0 1 = 0 ∧
    mulsFlags 64 (mxOr mx 0) (cvtsi2sSpec 32 64 mx 0 1) 0 = 0 ∧
    movsStoreSpec 64 (mulsSpec 64 (mxOr mx 0) (cvtsi2sSpec 32 64 mx 0 1) 0) = 0 := by
  decide +kernel

theorem mxOr_zero (mx : BitVec 32) : mxOr mx 0 = mx := by simp [mxOr]

/-- The positive-sign product that decfloat converts for `"0"`: exact zero, no
flags, and the SIMD masks set. -/
theorem zero_product {mx : BitVec 32} (h : MxDefault mx) :
    mx.extractLsb' 7 6 = 63 ∧ cvtsi2sFlags 32 64 mx 0 1 = 0 ∧
    mulsFlags 64 (mxOr mx (cvtsi2sFlags 32 64 mx 0 1)) (cvtsi2sSpec 32 64 mx 0 1) 0 = 0 ∧
    movsStoreSpec 64 (mulsSpec 64 (mxOr mx (cvtsi2sFlags 32 64 mx 0 1)) (cvtsi2sSpec 32 64 mx 0 1) 0) = 0 := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨a, b, c, d⟩ := product_table s
  refine ⟨a, b, ?_, ?_⟩ <;> rw [b] <;> assumption

/-- Positive binary64 zero loads as extended zero with no exception. -/
theorem fld_zero : fldConvertSpec (x87FromFloat (size := 64) 0).1 (x87FromFloat (size := 64) 0).2 = (0, 0) := rfl

theorem x87Tag_zero : x87Tag 0 = 1 := by decide

end ProvableZdr.Llama2c.Musl.Fmt
