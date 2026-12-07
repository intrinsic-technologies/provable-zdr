import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Growth
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.EngineReplay

theorem storedTables {k u} (s : KernelFrame.Stored k u) : memoryTables u = memoryTables k := by
  have eq := congrArg memoryTables s.fields
  exact eq

theorem KernelLayout.run {k u} (old : KernelLayout k) (edits : KernelFrame.RunEdits k u) : KernelLayout u := by
  induction edits with
  | generated frame =>
    obtain ⟨_,eq | ⟨_,_,_,_,_,_,eq⟩⟩ := frame.changes <;> subst eq <;> exact old
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := repaired
    exact (old.copyPage copy).of_spaces rfl
  | growth grow =>
    obtain ⟨_,_,_,_,_,_,_,_,out,rfl⟩ := growStack?_eq_some grow
    exact (old.grow _ _ _ _ _ (old.outcome out)).of_spaces rfl
  | syscall => exact old.of_spaces rfl
  | groupExit => exact old.of_spaces (storedTables (KernelFrame.Stored.groupExit ..))
  | trans _ _ ih next => exact next (ih old)

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
