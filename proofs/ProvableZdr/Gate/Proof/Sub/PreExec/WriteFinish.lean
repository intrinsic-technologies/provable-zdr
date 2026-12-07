import ProvableZdr.Gate.Proof.Sub.PreExec.WritePacket
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteStop

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop ChildExecPath

/-- The reporter is absent or exiting, or its mapped bytes and saved entry survive. -/
def WriteResult (base : KernelData) (tid : Tid) (e : SyscallEntry) (k : KernelData) : Prop :=
  (k.task? tid).any (·.exitWork.isNone) = false ∨
    SameMemory base k ∧ ∀ t, k.task? tid = some t → MarkerPhase e t.phase

private theorem release_memory {k u : KernelData} {file wait es} (held : PipeFiles file k)
    (order : Wait.releaseOrder wait k.openFileHeld = [file].filter (fun f => !k.openFileHeld f))
    (ran : k.releaseOpenFilesChecked (wait.releaseOrder k.openFileHeld) = .ok (u,es)) : SameMemory k u := by
  rw [order] at ran
  -- lean-x86: `releaseOpenFile` is pure and the checked fold carries no events
  -- (`LinuxLemmas.Close`), so the memory frame is carried through the fold.
  obtain ⟨same,-⟩ := KernelData.releaseFold_rec (fun x => SameMemory k x ∧ LinuxUserProofs.VM.NoKvm x)
    ⟨.refl _,held.clean⟩ (fun x f v ⟨same,free⟩ _ eq => by
      subst eq
      have kept := KernelData.releaseOpenFile_kept free f
      exact ⟨same.trans ⟨kept.spaces,kept.backing⟩,kept.noKvm⟩)
    (KernelData.releaseOpenFilesChecked_ok ran).1
  exact same

theorem WriteResult.release {k u : KernelData} {base tid e file wait es} (old : WriteResult base tid e k)
    (held : PipeFiles file k) (order : Wait.releaseOrder wait k.openFileHeld = [file].filter (fun f => !k.openFileHeld f))
    (ran : k.releaseOpenFilesChecked (wait.releaseOrder k.openFileHeld) = .ok (u,es)) : WriteResult base tid e u := by
  have same : u.task? tid = k.task? tid := by simp only [KernelData.task?,tasks_after_release ran]
  rcases old with dead | ⟨mem,phase⟩
  · exact .inl (same ▸ dead)
  exact .inr ⟨mem.trans (release_memory held order ran),fun b hit => phase b (same ▸ hit)⟩

/-- The first native attempt either fails without growing the stack, or installs this result. -/
def WriteAttempt (base : KernelData) (tid : Tid) (e : SyscallEntry) (c : Context) : Prop :=
  match (withDriverReleaseOnCompletion tid (resumeStep tid)).run c with
  | .error err => ∀ sid a n rem, err ≠ .input (.grewStack sid a n rem)
  | .ok (_,last) => WriteResult base tid e last.kernel

theorem accepted_write {base tid e c value last t} (hit : c.kernel.task? tid = some t)
    (step : (resumeStep tid).run c = .ok (value,last)) (clean : VM.NoKvm last.kernel)
    (out : WriteResult base tid e last.kernel) : WriteAttempt base tid e c := by
  unfold WriteAttempt
  rw [resume_sweep_ok hit step clean]
  exact out

theorem invalid_write {base tid e c t} (hit : c.kernel.task? tid = some t)
    (step : (resumeStep tid).run c = .error (.input .invalid)) : WriteAttempt base tid e c := by
  have rejected : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .error (.input .invalid) := by
    simp only [withDriverReleaseOnCompletion,StateT.run_bind,StateT.run_get,pure_bind,hit,step]
    rfl
  unfold WriteAttempt
  rw [rejected]
  intro _ _ _ _ eq
  cases eq

end ProvableZdr.Gate.Proof.Sub.PreExec
