import ProvableZdr.Llama2c.Img.Evals224
import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The weak unlist hook resolves to musl's one-instruction dummy in this image. -/
def unlistSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable
  post c o := c.Returns o ∧ o.store = c.mem

set_option maxRecDepth 8192 in
private theorem lookup___unlist_locked_file : image.func "__unlist_locked_file" = some (Fn.__unlist_locked_file.ir place___unlist_locked_file) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__unlist_locked_file")) rfl

theorem unlist_locked_file_within : SatisfiesWithin image "__unlist_locked_file" unlistSpec (fun _ => 1) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, read, low⟩
  let t : Thread KernelData := ⟨"__unlist_locked_file", 0, 0, ⟨c.args, Fn.__unlist_locked_file.b0 place___unlist_locked_file, c.mem⟩, []⟩
  have entry : Thread.enterFn image "__unlist_locked_file" c.args c.mem [] = some t := by
    rw [Thread.enterFn_of_func lookup___unlist_locked_file]; rfl
  refine ⟨t, ?_, entry, ExecWithin.doneAt lookup___unlist_locked_file ?step
    (by decide : (Fn.__unlist_locked_file.counts 0).length ≤ 1), ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup___unlist_locked_file, Fn.__unlist_locked_file.b0_eval]
    simp only [show Readable c.mem (c.args[4].get 64) 8 from read,
      show (memLoad c.mem (c.args[4].get 64) 64).toNat < Memory.userLimit from low,
      and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, rfl⟩

end ProvableZdr.Llama2c
