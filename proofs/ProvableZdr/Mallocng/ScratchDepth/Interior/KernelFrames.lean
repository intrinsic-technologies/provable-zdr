import LinuxUserProofs.VM.Engine

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

variable {img : Image KernelData}

/-- A block-resuming kernel step keeps the supplied outer caller frames. -/
theorem step_append_kernel {t : Thread KernelData} {args m f site cont stack}
    (go : t.step img = .kernel args m (.block f site cont stack)) (outer : List (Frame KernelData)) :
    (t.withStack (t.stack ++ outer)).step img = .kernel args m (.block f site cont (stack ++ outer)) := by
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases inner : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go <;> contradiction
  rw [Thread.step_last found inner] at go
  rw [Thread.step_last (t := t.withStack (t.stack ++ outer)) found inner]
  change Thread.transfer img t.fn t.label (t.stack ++ outer) (t.cursor.finish (dialect img.code)) = _
  generalize t.cursor.finish (dialect img.code) = action at go ⊢
  change Thread.transfer img t.fn t.label (t.stack ++ outer) action = _
  match action, go with
  | .jump ⟨.local _, _, _⟩, h | .jump ⟨.fn _, _, _⟩, h | .jump ⟨.dyn, _, _⟩, h =>
    exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.sys, _, _⟩, h | .jump ⟨.trap, _, _⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, _, _⟩, h =>
    rw [Thread.transfer_jump_sigreturn] at h
    split at h <;> cases h
  | .call ⟨label, _, _⟩ ⟨target, _, _, _⟩, h =>
    cases target with
    | «local» b =>
      cases label with
      | «local» _ | fn _ | dyn => exact absurd h Thread.Outcome.ofOption_ne_kernel
      | sys => rw [Thread.transfer_call_sys] at h; cases h; rfl
      | trap => rw [Thread.transfer_call_trap] at h; cases h; rfl
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, h =>
    simp only [Thread.transfer_returned] at h
    match t.stack, h with
    | [], h | .signal _ :: _, h => exact nomatch h
    | .call _ _ _ :: _, h =>
      rw [Thread.ret_call] at h
      split at h
      · exact absurd h Thread.Outcome.ofOption_ne_kernel
      · exact nomatch h
    | .restorer :: _, h =>
      rw [Thread.ret_restorer] at h
      split at h
      · exact absurd h Thread.Outcome.ofOption_ne_kernel
      · exact nomatch h
  | .stuck, h => exact nomatch h

end ProvableZdr.Mallocng.ScratchDepth.Interior
