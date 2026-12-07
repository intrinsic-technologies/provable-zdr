import ProvableZdr.Llama2c.Main.BuildTransformer.Frame
import ProvableZdr.Llama2c.CallLegs.OrdinaryTravel

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete Composition.CallLegs

/-- Keeping RIP and RSP fixed at all prefixes excludes a new first return.
    This works at the public entry itself with an enclosing invocation open. -/
theorem noReturnAtIdle {l begin_ turns}
    (same : ∀ p, begin_ <+: p → p <+: begin_++turns →
      reg (atPrefix l p) .rsp = reg (atPrefix l begin_) .rsp ∧
      (atPrefix l p).RIP = (atPrefix l begin_).RIP) : NoReturn l begin_ turns := by
  intro entry stop rest split strict n returned
  have head : begin_ <+: begin_++turns := List.prefix_append _ _
  have upper : stop <+: begin_++turns := ⟨_,split.symm⟩
  have lower := List.prefix_of_prefix_length_le head upper (Nat.le_of_lt strict)
  obtain ⟨steps,_,after_⟩ := returned.interval
  have entered : entry <+: stop := ⟨_,after_.symm⟩
  obtain ⟨rsp,rip⟩ := same stop lower upper
  by_cases earlier : entry.length ≤ begin_.length
  · have prior := List.prefix_of_prefix_length_le entered lower earlier
    obtain ⟨pc,word_,back⟩ := returned.caller
    have stopped : (atPrefix l begin_).RIP=memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64 :=
      rip.symm.trans (back.rip.trans (loadWord word_).symm)
    have seen : OrdinaryTravel.SeenReturn l entry begin_ :=
      ⟨begin_,prior,List.prefix_refl _,rsp.symm.trans returned.popped,stopped⟩
    exact seen.excludes lower strict returned
  · have prefix_ := List.prefix_of_prefix_length_le lower entered (Nat.le_of_not_ge earlier)
    have atEntry := (same entry prefix_ (entered.trans upper)).1
    have popped := returned.popped
    rw [rsp,atEntry] at popped
    bv_omega

end ProvableZdr.Llama2c.RunState.Machine
