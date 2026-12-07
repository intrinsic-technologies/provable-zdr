import ProvableZdr.Llama2c.Img.Evals410
import ProvableZdr.Llama2c.Img.Evals411
import ProvableZdr.Llama2c.Img.Evals415
import ProvableZdr.Llama2c.Musl.Libm.Scratch

namespace ProvableZdr.Llama2c.Musl.Libm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Prelude.Execution.CallingConvention (mxcsrControlBits)

def coefficientAddress (π : Placement) (code : FuncCode) (instr reloc : Nat) : BitVec 64 :=
  π.pc code instr + 8 + (π.rel32 code reloc).signExtend 64

/-- The trigonometric polynomial leaves read double constants and the saved return address. -/
def polynomialSpec (coefficients : List (BitVec 64)) : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ MxcsrMasked v ∧ ∀ a ∈ coefficients, Readable m a 8
  post c o := c.Returns o ∧ o.store = c.mem ∧ MxcsrMasked o.values

private theorem finished {c : Call} {o : CFG.Output Value KernelData Reg.count} (mask : MxcsrMasked c.args)
    (returned : c.Returns o ∧ o.store = c.mem) : c.Returns o ∧ o.store = c.mem ∧ MxcsrMasked o.values :=
  ⟨returned.1, returned.2, returned.1.2.2.masked mask⟩

namespace Cosdf
open Img.Fn.__cosdf

noncomputable def coefficients (π : Placement) : List (BitVec 64) :=
  let a := coefficientAddress π code
  [a 1 0, a 2 1, a 6 2, a 9 3, a 12 4]

private theorem endBlock {img : Image KernelData} {π : Placement} (lookup : img.func "__cosdf" = some (ir π))
    (c : Call) (v : Regs) (hk : Keep c.args v) (hr : c.Returnable) (mask : MxcsrMasked c.args)
    (ro : ∀ a ∈ coefficients π, Readable c.mem a 8) :
    Blocks.Run img ((polynomialSpec (coefficients π)).post c) 8 ⟨"__cosdf", 1, 0, ⟨v,b1 π,c.mem⟩,[]⟩ := by
  apply Blocks.block lookup (b := 1) (k := 8) (n := 0) (by decide : max 1 (counts 1).length ≤ 8)
  rw [Thread.blockStep_enter lookup, b1_eval]
  extract_lets
  have hmask : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := MxcsrMasked.of_saved hk.2.2.2.2.2.2.2 mask
  have ret : Readable c.mem (Value.get 64 v[4]) 8 ∧ (memLoad c.mem (Value.get 64 v[4]) 64).toNat < Memory.userLimit := by
    rw [hk.2.1]; exact hr
  have r3 := ro (coefficientAddress π code 9 3) (by simp [coefficients])
  have r4 := ro (coefficientAddress π code 12 4) (by simp [coefficients])
  unfold coefficientAddress at r3 r4
  simp only [hmask, ret.1, ret.2, r3, r4, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
  apply finished mask
  refine leaf_returns hk rfl rfl (Value.get_mk64 _) rfl rfl rfl rfl rfl rfl ?_
  scalar_controls v

theorem within {img : Image KernelData} {π : Placement} (lookup : img.func "__cosdf" = some (ir π)) :
    SatisfiesWithin img "__cosdf" (polynomialSpec (coefficients π)) (fun _ => 17) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, hr, mask, ro⟩
  let t : Thread KernelData := ⟨"__cosdf", 0, 0, ⟨c.args, b0 π, c.mem⟩, []⟩
  have run : Blocks.Run img ((polynomialSpec (coefficients π)).post c) 17 t := by
    apply Blocks.block lookup (b := 0) (k := 9) (n := 8) (by decide : max 1 (counts 0).length ≤ 9)
    rw [Thread.blockStep_enter lookup, b0_eval]
    extract_lets
    have hmask : (Value.get 32 c.args[39]).extractLsb' 7 6 = 63 := mask
    have r0 := ro (coefficientAddress π code 1 0) (by simp [coefficients])
    have r1 := ro (coefficientAddress π code 2 1) (by simp [coefficients])
    have r2 := ro (coefficientAddress π code 6 2) (by simp [coefficients])
    unfold coefficientAddress at r0 r1 r2
    simp only [hmask, r0, r1, r2, ↓reduceIte]
    apply Blocks.go lookup (body := b1 π) rfl
    refine endBlock lookup c _ ?_ hr mask ro
    scalar_keep_regs c.args
  obtain ⟨o, exec, result⟩ := run
  refine ⟨t, o, ?_, exec, result⟩
  rw [Thread.enterFn_of_func lookup, Thread.enter_of_func lookup]
  rfl

end Cosdf

namespace Sindf
open Img.Fn.__sindf

noncomputable def coefficients (π : Placement) : List (BitVec 64) :=
  let a := coefficientAddress π code
  [a 2 0, a 8 1, a 9 2, a 10 3]

private theorem endBlock {img : Image KernelData} {π : Placement} (lookup : img.func "__sindf" = some (ir π))
    (c : Call) (v : Regs) (hk : Keep c.args v) (hr : c.Returnable) (mask : MxcsrMasked c.args)
    (ro : ∀ a ∈ coefficients π, Readable c.mem a 8) :
    Blocks.Run img ((polynomialSpec (coefficients π)).post c) 9 ⟨"__sindf", 1, 0, ⟨v,b1 π,c.mem⟩,[]⟩ := by
  apply Blocks.block lookup (b := 1) (k := 9) (n := 0) (by decide : max 1 (counts 1).length ≤ 9)
  rw [Thread.blockStep_enter lookup, b1_eval]
  extract_lets
  have hmask : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := MxcsrMasked.of_saved hk.2.2.2.2.2.2.2 mask
  have ret : Readable c.mem (Value.get 64 v[4]) 8 ∧ (memLoad c.mem (Value.get 64 v[4]) 64).toNat < Memory.userLimit := by
    rw [hk.2.1]; exact hr
  have r3 := ro (coefficientAddress π code 10 3) (by simp [coefficients])
  unfold coefficientAddress at r3
  simp only [hmask, ret.1, ret.2, r3, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
  apply finished mask
  refine leaf_returns hk rfl rfl (Value.get_mk64 _) rfl rfl rfl rfl rfl rfl ?_
  scalar_controls v

theorem within {img : Image KernelData} {π : Placement} (lookup : img.func "__sindf" = some (ir π)) :
    SatisfiesWithin img "__sindf" (polynomialSpec (coefficients π)) (fun _ => 19) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, hr, mask, ro⟩
  let t : Thread KernelData := ⟨"__sindf", 0, 0, ⟨c.args, b0 π, c.mem⟩, []⟩
  have run : Blocks.Run img ((polynomialSpec (coefficients π)).post c) 19 t := by
    apply Blocks.block lookup (b := 0) (k := 10) (n := 9) (by decide : max 1 (counts 0).length ≤ 10)
    rw [Thread.blockStep_enter lookup, b0_eval]
    extract_lets
    have hmask : (Value.get 32 c.args[39]).extractLsb' 7 6 = 63 := mask
    have r0 := ro (coefficientAddress π code 2 0) (by simp [coefficients])
    have r1 := ro (coefficientAddress π code 8 1) (by simp [coefficients])
    have r2 := ro (coefficientAddress π code 9 2) (by simp [coefficients])
    unfold coefficientAddress at r0 r1 r2
    simp only [hmask, r0, r1, r2, ↓reduceIte]
    apply Blocks.go lookup (body := b1 π) rfl
    refine endBlock lookup c _ ?_ hr mask ro
    scalar_keep_regs c.args
  obtain ⟨o, exec, result⟩ := run
  refine ⟨t, o, ?_, exec, result⟩
  rw [Thread.enterFn_of_func lookup, Thread.enter_of_func lookup]
  rfl

end Sindf

end ProvableZdr.Llama2c.Musl.Libm
