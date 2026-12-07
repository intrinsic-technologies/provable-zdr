import ProvableZdr.Gate.Proof.Machine.Extra.ReplyCopy
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Files.Dispatch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem random_copy (k : KernelData) (task : Task) (active : k.currentTask? = some task)
    (args : Getrandom.Arguments) :
    Files.WriteActions.KernelKeeps (fun u => ReplyCopy.Frame k u task.space) (Getrandom.execute args) := by
  apply Procs.random_body_preserves_copy
  · exact fun old copied => old.copy active copied
  · intro u old
    exact ⟨by rw [old.kernel],old.exe,old.peers⟩

/-- The successful byte copy in getrandom can replace mappings of its own task.
Every sleeping peer keeps its saved ranges through the copy and signal delivery. -/
theorem random_reply_step {h s u w tid answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external 318 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let args := Getrandom.Arguments.decode (Engine.syscallArguments call.entry.context)
  have which : catalog.lookup 318 = some (Handler.returning fun raw =>
      growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw))) := rfl
  obtain ⟨v,mid,space,post,acted,returned,sweep,final⟩ := Files.dispatch_return which ran
  have kept : ∃ grown, KernelFrame.Grows s.external grown ∧ ReplyCopy.Frame grown mid.kernel call.task.space := by
    apply KernelFrame.stack_retries (Q := fun _ k => ∃ grown, KernelFrame.Grows s.external grown ∧
      ReplyCopy.Frame grown k call.task.space) _ acted
    intro c last _ growth run
    exact ⟨_,growth,random_copy _ call.task (ReplyCopy.current_of_growth growth call) args (.refl ..) run⟩
  obtain ⟨grown,growth,copied⟩ := kept
  have clean := copied.noKvm growth mi.pid1.noKvm
  change Kvm.releaseUnheld space mid = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  exact ReplyCopy.Frame.finish inv stop mi noStart call returned growth (final ▸ copied) finish

end ProvableZdr.Gate.Proof.Extra.KernelStop
