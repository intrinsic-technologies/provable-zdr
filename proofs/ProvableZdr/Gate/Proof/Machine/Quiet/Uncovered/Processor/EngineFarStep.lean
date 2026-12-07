import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineFarArms
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineEscapedStep
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineX87D9

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

private def toModeView (v : CtlView) : KeepsCtlM.CtlMView :=
  ⟨v.efer, v.cr0, v.cr4, v.dr7, v.vmx, v.smm, v.currentEvent, v.aet, v.thread, v.msr,
   v.xcr0, v.pat, v.mtrrDefType, v.mtrrFixed, v.mtrrBase, v.mtrrMask, v.smrrBase, v.smrrMask, v.lstar⟩

private def fromModeView (v : KeepsCtlM.CtlMView) : CtlView :=
  ⟨v.efer, v.cr0, v.cr4, v.dr7, v.vmx, v.smm, v.currentEvent, v.aet, v.thread, v.msr,
   v.xcr0, v.pat, v.mtrrDefType, v.mtrrFixed, v.mtrrBase, v.mtrrMask, v.smrrBase, v.smrrMask, v.lstar⟩

private theorem mode_keeps {ε α : Type} {m : SpecM ε KernelState α} (h : Keeps m) : KeepsCtlM.Keeps m :=
  fun s gd _ ne => congrArg toModeView (h s gd ne)

private theorem mode_arm {s t : KernelState} {r : Except (Error X86.Exception) Unit}
    (ready : VM.ProcessorReady s) (ne : NotEnded r) (m : SpecM X86.Exception KernelState Unit)
    (h : KeepsCtlM.Keeps m) (ran : some (m.run s) = some (r, t)) : ctlView t = ctlView s := by
  have gd : s.DR7.GD = 0 := by rw [ready.debug.value]; decide
  have result := h s gd ⟨ready.cr0Value, ready.efer.lma⟩
  rw [Option.some.inj ran] at result
  exact congrArg fromModeView (result ne)

-- Each hook receives the same arguments in the control and long-mode views.
local macro "far_hooks " tsc:term:max ppSpace pf:term:max : tactic => `(tactic| (
  first
  | exact KeepsCtlM.keeps_platform_translate $pf
  | exact KeepsCtlM.keeps_platform_deliver
  | exact fun a b => mode_keeps ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_cpuid) $tsc a b)
  | exact fun a b => mode_keeps ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_physRead) $tsc a b)
  | exact fun a b c => mode_keeps ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_physWrite) $tsc a b c)
  | exact fun a b => mode_keeps ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_physFetch) $tsc a b)
  | exact fun a b c => mode_keeps ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_unimpl) a b c)
  | exact fun a b c d e => mode_keeps ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_tracePhys) a b c d e)
  | exact fun a b c d => mode_keeps ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_ssRead) a b c d)
  | exact fun a b c d e => mode_keeps ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_ssWrite) a b c d e)
  | exact fun _ _ => KeepsCtlM.keeps_throw _))

/-- The full decoder-arm certificates with the Linux hooks, available in either code mode. -/
theorem farControlArms (tsc : BitVec 64) (pf : Bool) (ip : Bits 64) (ctx : Instruction_Context) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    KeepsCtlM.Keeps (Decode_Legacy_0_Opcode_CF (σ := KernelData) ip ctx) ∧
    KeepsCtlM.Keeps (Decode_Legacy_0_Opcode_FF (σ := KernelData) ip ctx) := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  refine ⟨?_, ?_⟩
  · apply KeepsCtlM.Thm.X86.Helpers.Decode_Legacy_0_Opcode_CF <;> far_hooks tsc pf
  · apply KeepsCtlM.Thm.X86.Helpers.Decode_Legacy_0_Opcode_FF <;> far_hooks tsc pf

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
