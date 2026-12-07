import ProvableZdr.Llama2c.Img.Evals222
import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.Musl.Libm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A scalar libm leaf with no memory operands beyond the return address. -/
def scalarSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ MxcsrMasked v
  post c o := c.Returns o ∧ o.store = c.mem ∧ MxcsrMasked o.values


/-- `sqrtss %xmm0,%xmm0; ret` at 0x408302, in any image containing its lifted function. -/
theorem sqrtf_within {img : Image KernelData} {π : Placement}
    (lookup : img.func "sqrtf" = some (Img.Fn.sqrtf.ir π)) :
    SatisfiesWithin img "sqrtf" scalarSpec (fun _ => 2) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ⟨hr, hlo⟩, hm⟩
  let t : Thread KernelData := ⟨"sqrtf", 0, 0, ⟨c.args, Img.Fn.sqrtf.b0 π, c.mem⟩, []⟩
  have enter_ : Thread.enterFn img "sqrtf" c.args c.mem [] = some t := by
    rw [Thread.enterFn_of_func lookup, Thread.enter_of_func lookup]
    rfl
  refine ⟨t, ?_, enter_, ExecWithin.doneAt lookup ?step (by decide : (Img.Fn.sqrtf.counts 0).length ≤ 2), ?post⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Img.Fn.sqrtf.b0_eval]
    extract_lets
    simp only [show (Value.get 32 c.args[39]).extractLsb' 7 6 = 63 from hm,
      show Readable c.mem (Value.get 64 c.args[4]) 8 from hr,
      show (memLoad c.mem (Value.get 64 c.args[4]) 64).toNat < Memory.userLimit from hlo,
      and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  case post =>
    refine ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, savedControls_mxOr rfl rfl⟩⟩, rfl,
      MxcsrMasked.of_saved (v := c.args) (savedControls_mxOr (v := c.args) rfl rfl) hm⟩

end ProvableZdr.Llama2c.Musl.Libm
