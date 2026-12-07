import ProvableZdr.Llama2c.Img.Evals9
import ProvableZdr.Llama2c.Musl.Fn.Strcmp
import ProvableZdr.Llama2c.Musl.Fn.Tail

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

namespace CompareTokens

/-- Each TokenIndex starts with its string pointer. Index fields need no access. -/
def spec : FnSpec KernelData where
  Ctx := Strcmp.Context
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Readable m (word v 7) 8 ∧ Readable m (word v 6) 8 ∧
    Strcmp.Scan m (memLoad m (word v 7) 64) (memLoad m (word v 6) 64) 0 c.prefixLen c.result
  post c o := c.Returns o ∧ o.store = c.mem ∧ word o.values 0 = c.result.setWidth 64

set_option maxRecDepth 8192 in
private theorem lookup_compare_tokens : image.func "compare_tokens" = some (Fn.compare_tokens.ir place_compare_tokens) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.compare_tokens.fn, place_compare_tokens⟩)
    (i := entries.findIdx (fun e => e.fn.name == "compare_tokens")) rfl

theorem within_df : SatisfiesWithin image "compare_tokens" (withDirection spec (·.args)) (fun c => 7 * c.prefixLen + 18) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, ra, rb, scan⟩
  let t : Thread KernelData := ⟨"compare_tokens", 0, 0,
    ⟨c.args, Fn.compare_tokens.b0 place_compare_tokens, c.mem⟩, []⟩
  have ent : Thread.enterFn image "compare_tokens" c.args c.mem [] = some t := by
    rw [Thread.enterFn_of_func lookup_compare_tokens]; rfl
  have jump : ∃ v, t.blockStep image = .ofOption (Thread.enterFn image "strcmp" v c.mem []) ∧
      KeepDF c.args v ∧ word v 7 = memLoad c.mem (word c.args 7) 64 ∧
      word v 6 = memLoad c.mem (word c.args 6) 64 := by
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rw [Thread.blockStep_enter lookup_compare_tokens, Fn.compare_tokens.b0_eval]
      simp only [show Readable c.mem (c.args[7].get 64) 8 from ra,
        show Readable c.mem (c.args[6].get 64) 8 from rb, ↓reduceIte, Thread.transfer_jump_fn]
      rfl
    exact ⟨⟨Keep.refl _, rfl⟩, rfl, rfl⟩
  obtain ⟨v, jump, keep, va, vb⟩ := jump
  let d : Strcmp.Context := ⟨⟨v, c.mem⟩, c.prefixLen, c.result⟩
  obtain ⟨u, o, ent', exec, ⟨post, mem, result⟩, df⟩ := Strcmp.within_df d v c.mem
    ⟨⟨rfl, rfl⟩, keep.kept.tail_returnable ret, by rw [va, vb]; exact scan⟩
  rw [ent'] at jump
  exact ⟨t, o, ent, (ExecWithin.step lookup_compare_tokens (N := 3) (by decide) (by decide)
    jump exec).mono (by change 3 + (7 * c.prefixLen + 15) ≤ 7 * c.prefixLen + 18; omega),
    ⟨keep.kept.tail_returns post, mem, result⟩, df.trans keep.df⟩

theorem within : SatisfiesWithin image "compare_tokens" spec (fun c => 7 * c.prefixLen + 18) :=
  withoutDirection within_df

end CompareTokens
end ProvableZdr.Llama2c
