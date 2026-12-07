import AesGcm.Spec.Program
import X86Proofs.Program.Entry
import X86Proofs.Program.Execution
import X86Proofs.Program.ReadWrite.Bytes
import X86Proofs.Step.Sse

namespace AesGcm.Proofs.Machine.Runtime

open AesGcm.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs _root_.X86Proofs

theorem programSections_low : SectionsLow Extracted.programSections := by
  decide +kernel

theorem entryReady [bindings : Bindings] {initial : RamState}
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hLoaded : ProgramLoaded initial) : EntryReady Extracted.programImage initial :=
  EntryReady.of_sections hMachine hBindings.smrr hBindings.memoryType
    hBindings.leadingZeroCount hLoaded programSections_low

end AesGcm.Proofs.Machine.Runtime
