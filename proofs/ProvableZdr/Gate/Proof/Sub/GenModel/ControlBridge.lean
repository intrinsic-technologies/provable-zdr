import LinuxUserProofs.Generated.FrameRules
import LinuxUserProofs.Process.ProfileControls

/-!
# Frame controls and `HostControls`

`HostControls template j s` compares the controls of `j` and `s` read under `template`. The
controls read under one template determine those read under any other (`ctl_retemplate`), so the
frame theorems, stated under the profile's initial template, give `HostControls` for every
template, and conversely.
-/

namespace LinuxUserProofs.Generated.Frame
open LinuxUser LinuxUser.Machine LinuxUserProofs.EngineProjection

/-- The controls read under one template determine those read under any other. -/
theorem ctl_retemplate (T T' : ThreadContext) (w : Bool) (c c' : X86.State Unit) {σ : Type}
    (j : X86.State σ) :
    ctl ⟨T', w, c'⟩ j = ctl ⟨T', w, c'⟩ (ctl ⟨T, w, c⟩ j) := by
  cases w <;> cases j <;> rfl

theorem hostControls_of_ctl {T : ThreadContext} {c : X86.State Unit} (template : ThreadContext)
    {j s : KernelState} (h : ctl ⟨T, true, c⟩ j = ctl ⟨T, true, c⟩ s) : HostControls template j s := by
  show ctl ⟨template, true, c⟩ j = ctl ⟨template, true, c⟩ s
  rw [ctl_retemplate T template true c c j, ctl_retemplate T template true c c s, h]

theorem ctl_of_hostControls {T : ThreadContext} {c : X86.State Unit} (template : ThreadContext)
    {j s : KernelState} (h : HostControls template j s) : ctl ⟨T, true, c⟩ j = ctl ⟨T, true, c⟩ s := by
  have h' : ctl ⟨template, true, c⟩ j = ctl ⟨template, true, c⟩ s := h
  rw [ctl_retemplate template T true c c j, ctl_retemplate template T true c c s, h']

end LinuxUserProofs.Generated.Frame
