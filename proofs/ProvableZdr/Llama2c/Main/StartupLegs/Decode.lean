import ProvableZdr.Llama2c.CallLegs.Turn
import ProvableZdr.Spec.Llama2c.TtyLaunch

namespace ProvableZdr.Llama2c.Composition.Startup
open LinuxUser Spec

/-- The linked startup instruction checks are the decoder's (the tty-era and pipe-era rules are one
    definition since the Spec merge). -/
theorem allowedOfStartup {s : KernelState} {f : X86.Syntax.Form} (h : Spec.Llama2c.AllowedIn s f) :
    Spec.Llama2c.AllowedIn s f :=
  h

theorem observedRun {l : Launch} {s : KernelState} (i)
    (decode : ∃ f, X86.Decode.selectForm features64 (fetchBytes s) = .ok f ∧ Spec.Llama2c.AllowedIn s f) :
    CallLegs.Observed l s (.run i) := by
  refine ⟨by simp [callAt],?_⟩
  simp only [decodeAt,List.mem_singleton]
  rintro _ rfl
  obtain ⟨f,form,allowed⟩ := decode
  exact ⟨f,form,allowedOfStartup allowed⟩

end ProvableZdr.Llama2c.Composition.Startup
