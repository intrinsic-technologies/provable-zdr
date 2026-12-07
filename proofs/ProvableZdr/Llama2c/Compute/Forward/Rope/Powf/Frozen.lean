import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Run
import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Values

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.powf

/-- The exact binary32 result of the linked powf at rotary exponent j/64. -/
def value (j : Nat) : BitVec 32 := if j = 0 then 0x3f800000 else (normalPath j).1

theorem valueAt {j : Nat} (h : j < 64) : value j = Table.power j := by
  by_cases z : j = 0
  · subst j; decide +kernel
  · simp only [value,ite_eq_right z,checked (by omega : 0 < j) h]

theorem inputsAt {v : Regs} {j : Nat} {mx : BitVec 32} (ctrl : Default mx) (bound : j < 64)
    (base : Value.get 128 v[23] = movsLoadSpec 32 (0x461c4000 : BitVec 32))
    (exp : Value.get 128 v[24] = exponent mx j) : Inputs j v := ⟨base,exp.trans (packedExponentAt ctrl bound)⟩

theorem valueRange {j : Nat} (h : j < 64) : 0x3f800000 ≤ (value j).toNat ∧ (value j).toNat ≤ 0x461c4000 := by
  by_cases z : j = 0
  · subst j; decide +kernel
  · simpa only [value,ite_eq_right z] using (normalRange (by omega : 0 < j) h).2

/- The reciprocal table used by the rotary caller is the division of the exact frozen
   return by one.  Keeping this as a postcondition companion avoids reopening the
   implementation of `powf` at each caller. -/
theorem reciprocalAt {j : Nat} (h : j < 64) :
    Table.divide (value j) = movsLoadSpec 32 (Table.reciprocal j) := by
  rw [valueAt h]
  exact Table.divideAt h

def spec : FnSpec KernelData where
  Ctx := Call × Nat
  pre c v m := c.1.Holds v m ∧ c.1.Returnable ∧ c.2 < 64 ∧ Inputs c.2 v ∧ DefaultControl v ∧ Coefficients m
  post c o := c.1.Returns o ∧ o.store = c.1.mem ∧ movdSpec 32 32 (Value.get 128 o.values[23]) = value c.2

/-- The full frozen function returns its exact rotary value under default control bits with
arbitrary incoming sticky flags. Every table access is to the frozen read-only data. -/
theorem contract : SatisfiesWithin Img.image "powf" spec (fun _ => 117) := by
  rintro ⟨c,j⟩ _ _ ⟨⟨rfl,rfl⟩,ret,hi,args,ctrl,coeff⟩
  have run : ∃ o, ExecWithin Img.image 117 (atBlock 0 (b0 Img.place_powf) c.args c.mem) o ∧
      c.Returns o ∧ o.store = c.mem ∧ movdSpec 32 32 (Value.get 128 o.values[23]) = value j := by
    by_cases z : j = 0
    · subst j
      obtain ⟨o,exec,abi,mem,bits⟩ := zeroRun c.args c.mem args coeff ret
      exact ⟨o,exec.mono (by decide),abi,mem,bits⟩
    · have lo : 0 < j := by omega
      obtain ⟨o,exec,abi,mem,bits⟩ := normalRun c.args c.mem args lo hi coeff ctrl (maskedControl ctrl) ret (normalRange lo hi).1
      exact ⟨o,exec,abi,mem,by simpa only [value,ite_eq_right z] using bits⟩
  obtain ⟨o,exec,post⟩ := run
  refine ⟨_,o,?_,exec,post⟩
  rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup]
  rfl

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
