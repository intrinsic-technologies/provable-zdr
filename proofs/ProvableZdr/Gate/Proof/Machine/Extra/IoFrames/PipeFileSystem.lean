import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadTree
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.WriteSN

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames KernelFrame

private theorem released_tree {k u : KernelData} {task es}
    (ran : k.releaseDepartedE [task] = .ok (u,es)) : u.fileSystem = k.fileSystem := by
  apply KernelFrame.release_fold (A := fun g => g.fileSystem = k.fileSystem) (old := rfl) (ran := ran)
  refine ⟨fun same _ _ => same, ?_, ?_, ?_, ?_⟩
  · rintro v same time last (rfl | rfl)
    · exact same
    · rw [Files.retainBacking_eq]
      exact same
  · rintro v fd same ⟨last, events⟩ result
    exact (OpenRelease.releaseOpenFileChecked result).files.trans same
  · rintro v fd same ⟨last, events⟩ result
    exact (OpenRelease.releaseOpenFile result).files.trans same
  · intro v same t sp ft fs _ _ _
    exact same

private theorem exit_tree {k u : KernelData} (e : ExitEffects.Edit k u) : u.fileSystem = k.fileSystem := by
  induction e with
  | tables same => exact congrArg (fun x => x.2.1) same
  | stores stores => exact (Kept.Others.of_stores stores).fs
  | release ran => exact released_tree ran
  | install _ _ _ _ _ _ fs _ _ _ _ _ => exact fs
  | trans _ _ one two => exact two.trans one

private theorem stream_tree {k u : KernelData} (edit : Retry.Streams.Edit k u) : ReadTree.Same k u := by
  induction edit with
  | fields frame => exact frame.files
  | stores frame => exact (Kept.Others.of_stores frame).fs
  | @fatal ctx last pid status out ran =>
    exact exit_tree (ExitEffects.fatal ctx.kernel pid status (ctx := ctx) (.tables rfl) ran)
  | trans _ _ a b => exact Eq.trans b a

private theorem pipePass_tree (file opened id buffers count written first) :
    Walk.Act ReadTree.Same ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  intro ctx last out ran
  apply stream_tree
  exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.StreamWait
    ProvableZdr.Gate.Proof.Quiet.Retry.Streams.writePass) file opened id buffers count written first
    (ctx := ctx) (.fields (.refl _) (.refl _)) ran

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "writePass"; with_reducible exact Walk.From.of_act (pipePass_tree _ _ _ _ _ _ _)))

theorem pipeWrite_tree a b c d e : Walk.Act ReadTree.Same (Pipe.write a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Pipe.write; repeat' hwalk

theorem pipeWritev_tree a b c d e : Walk.Act ReadTree.Same (Pipe.vector a b c d e true) :=
  Walk.Act.of_from fun _ => by unfold Pipe.vector; simp only [↓reduceIte]; repeat' hwalk

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
