import ProvableZdr.Llama2c.Musl.Stdio.Direction
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Mman
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Exact preservation of the lifted direction-flag value at a wrapper return. -/
def withDirection (S : CallsSpec) (entry : S.Ctx → Value) : CallsSpec :=
  {S with post := fun c o rs => S.post c o rs ∧ o.values[22] = entry c}

theorem end_of_withDirection {img : Image KernelData} {S : CallsSpec} {entry : S.Ctx → Value}
    {c : S.Ctx} {s : List (Frame KernelData)} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc observed : List α} {u : Thread KernelData} {K : Knows}
    (final : CallsEnd img (withDirection S entry) c s tid obs acc observed u K) :
    CallsEnd img S c s tid obs acc observed u K := by
  rcases final with ⟨F, o, rs, found, last, frames, what, post, log⟩ | stop
  · exact CallsEnd.of_returnThread ⟨F, found, last, frames, what⟩ post.1 log
  · exact .inr stop

theorem of_withDirection {img : Image KernelData} {f : Sym} {S : CallsSpec} {entry : S.Ctx → Value}
    (h : SatisfiesCalls img f (withDirection S entry)) : SatisfiesCalls img f S := by
  intro limit
  obtain ⟨budget, body⟩ := h limit
  refine ⟨budget, fun c v m small pre stack => ?_⟩
  obtain ⟨t, ent, run⟩ := body c v m small pre stack
  refine ⟨t, ent, fun K L tid cur alone α obs acc => ?_⟩
  apply Calls.mapEnd (run K L tid cur alone α obs acc)
  exact fun _ _ final => end_of_withDirection final

end ProvableZdr.Llama2c.Musl.Mman
