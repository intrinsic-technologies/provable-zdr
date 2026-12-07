import ProvableZdr.Gate.Proof.Sub.MTruncate.ContentsHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.ModelContents
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

private instance : Sub.KfFields.RetryWalk.Property (fun k => ModelContents k.fileSystem) where
  tables h _ _ fs _ _ _ := fs ▸ h
  task h _ _ _ _ := h
  stores h edit := by cases Procs.MemoryFrame.of_stores edit; exact h
  queue _ _ h := h
  fatal {k} pid proc status members h := by
    have frame := Stored.groupExit k pid proc status members
    exact congrArg KernelData.fileSystem frame.fields ▸ h
  reap _ _ _ h := h
  grow _ h := by unfold StackGrowth.grow; split <;> exact h

theorem of_retry {s u tid answers es} (mi : MachineInv s) (old : ModelContents s.external.fileSystem)
    (step : Engine.step P s (.resume tid answers) = .next u es) : ModelContents u.external.fileSystem :=
  Sub.KfFields.RetryWalk.preserve (F := fun k => ModelContents k.fileSystem) mi old step

theorem of_archive {h s w} (inv : Invariant installed h s w) (machines : ∀ e ∈ h, MachineInv e.before) :
    ModelContents s.external.fileSystem := by
  apply atSource inv
  intro e member answers resume _ _ old
  have step := reached_edge_step inv.reached member
  rw [resume] at step
  exact of_retry (machines e member) old step

end ProvableZdr.Gate.Proof.Sub.MTruncate.ModelContents
