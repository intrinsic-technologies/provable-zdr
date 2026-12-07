import AesGcm.Proofs.Machine.LIR
import AesGcm.Proofs.Machine.Runtime.Entry
import AesGcm.Proofs.Machine.Runtime.Root.CallSlots
import AesGcm.Proofs.CFG.Refine.Lemma.SysVEntry

namespace AesGcm.Proofs.Machine.Runtime

open AesGcm.Spec.Program Prelude X86 X86.Machine X86.UserProcess
  _root_.AesGcm.CFG _root_.X86Proofs AesGcm.CFG.CFG AesGcm.CFG.Lift AesGcm.CFG.Refine

theorem fnCode_sub_programImage : ∀ x ∈ LIR.fnCode, x ∈ Extracted.programImage := by
  intro x hx
  change x ∈ ImageSections.toCodeMap [LIR.textSection] at hx
  change x ∈ ImageSections.toCodeMap [LIR.textSection, LIR.rodataSection]
  simp only [ImageSections.toCodeMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hx ⊢
  exact Or.inl hx

theorem root_lifted_entry {bindings : Bindings} {initial : RamState} {P : Lifted}
    {label : P.Label} {code : CodeMap}
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hLoaded : ProgramLoaded initial) (hcode : ∀ x ∈ code, x ∈ Extracted.programImage)
    (hentry : initial.RIP = P.address label) :
    @Rel bindings code P ⟨P.locationOf label initial, []⟩ initial := by
  let _ : Bindings := bindings
  have hready := entryReady hMachine hBindings hLoaded
  exact Rel.locationOf ⟨hready.ready, hready.sse, CodeIn.mono hcode hready.code⟩ hentry

theorem root_simulation {bindings : Bindings} {initial : RamState} {boundary : ReturnBoundary}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hout : ¬ InProgram boundary.rip) :
    @Simulation (@machineAnyReturn bindings boundary)
      (LIR.lifted.program.sem (dialect Extracted.programImage))
      (@Rel bindings Extracted.programImage LIR.lifted)
      (@RetRel bindings Extracted.programImage LIR.lifted) := by
  let _ : Bindings := bindings
  apply LIR.simulation hBindings.stringStride Extracted.programImage fnCode_sub_programImage
  intro x hx heq
  exact hout ⟨x.2, heq ▸ hx⟩

end AesGcm.Proofs.Machine.Runtime
