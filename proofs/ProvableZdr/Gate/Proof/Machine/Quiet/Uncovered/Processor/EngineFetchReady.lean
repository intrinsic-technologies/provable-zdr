import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineMsrStep

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

macro "fetch_ready_hooks " tsc:term:max ppSpace pf:term:max : tactic => `(tactic| (first
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_translate) $pf
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_deliver)
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_cpuid) $tsc
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_unimpl)
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_physRead) $tsc
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_physWrite) $tsc
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_physFetch) $tsc
    | exact fun a b c d e => (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_tracePhys) a b c d e
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_ssRead)
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_ssWrite)))

theorem memFetch_ready (tsc : BitVec 64) (pf : Bool) (addr : Bits 64) :
    letI : Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    KeepsReady.Keeps (Mem_Fetch (σ := KernelData) addr 8) := by
  letI : Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  apply KeepsReady.Thm.X86.Helpers.Mem_Fetch <;> fetch_ready_hooks tsc pf

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
