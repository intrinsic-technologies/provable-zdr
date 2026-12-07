import ProvableZdr.Gate.Proof.Machine.Pid1RunFrame

namespace ProvableZdr.Gate.Proof.Pid1Cases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Contracts.Reply

/-- The read end of the input pipe and the write end of the output pipe, in the
parent's descriptor table independently of the currently selected task. -/
def ForkDescriptors (s : KernelState) : Prop :=
  ∃ input output inputPipe outputPipe,
    descriptorFile? s pid1 2 = some input ∧ descriptorFile? s pid1 5 = some output ∧
    input.target = .pipe inputPipe ∧ input.status = 0 ∧
    output.target = .pipe outputPipe ∧ output.status = 1

theorem ForkDescriptors.forth {s u : KernelState} (h : ForkDescriptors s)
    (rows : Pid1SlotsBack s.external u.external) (tables : u.external.fileTables = s.external.fileTables)
    (opened : u.external.openFiles = s.external.openFiles) (selected : Control.selected u) :
    ForkDescriptors u := by
  obtain ⟨t,hit,_⟩ := (Option.any_eq_true _ _).mp selected.2
  obtain ⟨b,was,eq⟩ := rows.task t hit
  have same (n : Nat) : descriptorFile? u pid1 n = descriptorFile? s pid1 n := by
    simp [descriptorFile?,hit,was,KernelData.fileTable?,eq,tables,opened]
  obtain ⟨i,o,a,b,hi,ho,rest⟩ := h
  exact ⟨i,o,a,b,(same 2).trans hi,(same 5).trans ho,rest⟩

theorem run_slots_back {s u : KernelState} {inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) : Pid1SlotsBack s.external u.external := by
  rcases ChildKept.run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame mi.pid1.pid1Process
    mi.defaultActions step with kept | ⟨tid,mid,caller,e,_,kept,found,eq⟩
  · exact .of_kept kept
  · rw [eq]
    exact (Pid1SlotsBack.of_kept kept).trans (.enter mid tid caller e found)

end ProvableZdr.Gate.Proof.Pid1Cases
