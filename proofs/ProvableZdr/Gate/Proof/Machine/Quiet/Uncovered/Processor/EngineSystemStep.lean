import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineMsrStep
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineSystemArms

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

private def addCpl (v : CtlView) (cpl : Int) : KeepsCtlU.CtlUView :=
  ⟨v.efer, v.cr0, v.cr4, v.dr7, v.vmx, v.smm, v.currentEvent, v.aet, v.thread, v.msr,
   v.xcr0, v.pat, v.mtrrDefType, v.mtrrFixed, v.mtrrBase, v.mtrrMask, v.smrrBase, v.smrrMask, v.lstar, cpl⟩

private def dropCpl (v : KeepsCtlU.CtlUView) : CtlView :=
  ⟨v.efer, v.cr0, v.cr4, v.dr7, v.vmx, v.smm, v.currentEvent, v.aet, v.thread, v.msr,
   v.xcr0, v.pat, v.mtrrDefType, v.mtrrFixed, v.mtrrBase, v.mtrrMask, v.smrrBase, v.smrrMask, v.lstar⟩

private theorem userHook {ε α : Type} {m : SpecM ε KernelState α}
    (ctl : Keeps m) (proc : KeepsReady.Keeps m) : KeepsCtlU.Keeps m := by
  intro s gd _ ne
  change addCpl (ctlView (m.run s).2) (m.run s).2.CPL = addCpl (ctlView s) s.CPL
  rw [ctl s gd ne, show (m.run s).2.CPL = s.CPL from congrArg KeepsReady.ReadyView.cpl (proc s gd ne)]

local macro "user_hooks " tsc:term:max ppSpace pf:term:max : tactic => `(tactic| (
  first
  | exact KeepsCtlU.keeps_platform_translate $pf
  | exact KeepsCtlU.keeps_platform_deliver
  | exact fun a b => userHook
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_cpuid) $tsc a b)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_cpuid) $tsc a b)
  | exact fun a b => userHook
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_physRead) $tsc a b)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_physRead) $tsc a b)
  | exact fun a b c => userHook
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_physWrite) $tsc a b c)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_physWrite) $tsc a b c)
  | exact fun a b => userHook
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_physFetch) $tsc a b)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_physFetch) $tsc a b)
  | exact fun a b c => userHook
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_unimpl) a b c)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_unimpl) a b c)
  | exact fun a b c d e => userHook
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_tracePhys) a b c d e)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_tracePhys) a b c d e)
  | exact fun a b c d => userHook
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_ssRead) a b c d)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_ssRead) a b c d)
  | exact fun a b c d e => userHook
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_ssWrite) a b c d e)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_ssWrite) a b c d e)
  | (intros; exact KeepsCtlU.keeps_throw _)
  | (intros; exact KeepsCtlU.keeps_pure _)
  | (intros; intro s gd user ne; rfl)))

private theorem user_arm {s t : KernelState} {r : Except (Error X86.Exception) Unit}
    (ready : VM.ProcessorReady s) (cpl : s.CPL = 3) (ne : NotEnded r)
    (m : SpecM X86.Exception KernelState Unit) (h : KeepsCtlU.Keeps m)
    (ran : some (m.run s) = some (r, t)) : ctlView t = ctlView s := by
  have gd : s.DR7.GD = 0 := by rw [ready.debug.value]; decide
  have keep := h s gd ⟨cpl, ready.cr0Value, ready.efer.lma⟩
  rw [Option.some.inj ran] at keep
  exact congrArg dropCpl (keep ne)

#keeps_ctlu X86.Helpers.Decode_Legacy_0_Opcode_F4

/-- The full decoder-arm certificates with the Linux hooks, available in either code mode. -/
theorem userControlArms (tsc : BitVec 64) (pf : Bool) (ip : Bits 64) (ctx : Instruction_Context) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    KeepsCtlU.Keeps (Decode_Legacy_0_Opcode_F4 (σ := KernelData) ip ctx) ∧
    KeepsCtlU.Keeps (Decode_Legacy_1_Opcode_01 (σ := KernelData) ip ctx) ∧
    KeepsCtlU.Keeps (Decode_Legacy_1_Opcode_06 (σ := KernelData) ip ctx) ∧
    KeepsCtlU.Keeps (Decode_Legacy_1_Opcode_20 (σ := KernelData) ip ctx) ∧
    KeepsCtlU.Keeps (Decode_Legacy_1_Opcode_22 (σ := KernelData) ip ctx) := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply KeepsCtlU.Thm.X86.Helpers.Decode_Legacy_0_Opcode_F4 <;> user_hooks tsc pf
  · apply KeepsCtlU.Thm.X86.Helpers.Decode_Legacy_1_Opcode_01 <;> user_hooks tsc pf
  · apply KeepsCtlU.Thm.X86.Helpers.Decode_Legacy_1_Opcode_06 <;> user_hooks tsc pf
  · apply KeepsCtlU.Thm.X86.Helpers.Decode_Legacy_1_Opcode_20 <;> user_hooks tsc pf
  · apply KeepsCtlU.Thm.X86.Helpers.Decode_Legacy_1_Opcode_22 <;> user_hooks tsc pf

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
