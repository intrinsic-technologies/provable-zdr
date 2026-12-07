import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputConfinement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCleanup

/-! # The model-open descriptor ledger at both cleanup callers and LOAD -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Pid1OpenSites

theorem cleanupCallerSlots_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) : CleanupCallerSlots := by
  intro h s w inv src on pc present
  have noPipe := no_input_two_of_agreement agree bss inv src on (by
    rcases pc with h | h <;> rw [h] <;> decide)
  have state := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.noPipe_state) (agree inv src) noPipe
  exact cleanup_slots_of_no_pipe_of_agreement agree bss inv src on pc present
    (fun f p got => state f p ((kernelDescriptorFile?_eq ..).trans got))

theorem pid1ModelOpenSite_of_agreement_bss (agree : SourceAgreement) (bss : BssFdStepSrc)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 2)
    (model : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1,0x80201]) :
    ((Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧ Pid1SlotFree s 2) ∨
      ((Engine.syscallArguments call.entry.context).arg2.toNat = 0x80201 ∧
        s.external.fileSystem.metadata.get? 7 = none)) ∧
      memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 3 = some ("/m".toUTF8.push 0) :=
  pid1ModelOpenSite_of_issues_of_agreement agree (fun i f pos ip => create_issue_slots_of_agreement agree bss i f pos ip)
    (truncateWhenPresent_of_callers (cleanupCallerSlots_of_agreement agree bss)) inv src call number model

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
