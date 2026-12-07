import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecPath
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.EngineFile
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.InputRead
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLiveExport
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthersProof
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.VectorsCleared

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.ExecIsolation

/-- At the selected exec the kernel reads the measured path, argument vector and empty
environment from the forked address space. The remaining deployment fields are the caller's
credentials and its process limits after the five setters. -/
theorem committedImage_of_read {h w} {exec : Edge} {tid : Tid} {r : Syscalls.Result}
    {l : Loader.Launch} {lim : ResourceLimits} {minor : Nat} {body sys user : List UInt8}
    (inv : Invariant installed h exec.before w) (mi : MachineInv exec.before) (other : tid ≠ pid1)
    (handler : ExecHandler exec tid r)
    (deployment : l = Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gateElf minor body) sys user)
    (creds : ∀ (call : KernelData.PendingSyscall exec.before.external tid),
      Engine.syscallNumber call.entry.context = 59 → execCredentials call.task.credentials = l.credentials)
    (limits : ∀ {v : ExecRead} {raw ip sp}, v.kernel = exec.before.external →
      v.Holds raw tid ip sp r.kernel → v.fresh.credentials = l.credentials →
      v.process.limits = l.inherited.limits) :
    ∃ ch prior t proc, CommittedImage r tid l ch prior t proc := by
  cases handler with
  | staged _ _ _ source phase _ _ => exact absurd phase (KernelFrame.noExecPhase mi source)
  | direct answers call decision pending nr ran ip sp executes =>
    have src := inv.sourceFacts
    have state := pathState_at_exec inv src other call nr
    have noGrowth := CompleteNoGrowthProof.execNoGrowth call src other state pending nr
    obtain ⟨v, kernel, task, holds⟩ :=
      exec_read mi call nr (by rwa [nr]) executes (S := fun k => k = exec.before.external) rfl
        (fun {c id start count remaining stack} same failed _ =>
          (noGrowth c id start count remaining same failed).elim)
    obtain ⟨S, stable⟩ := execPath call inv mi other pending nr
    have kept : S v.kernel := kernel.symm ▸ stable.1
    have path := stable.2.2 v.kernel kept v.space v.allocation v.path holds.space holds.copied
    obtain ⟨space, vectors⟩ := state.nativeVectors mi other call nr
    obtain ⟨_, argv, env⟩ := ExecNoGrowthProof.facts_of call mi other state nr
    have here : ChildExecPath.NativeVectors v.kernel space := kernel ▸ vectors
    -- lean-x86: the strings are copied after `execve` may clear the caller's RLIMIT_NPROC flag.
    have input : v.input = Llama2c.input := by
      rcases holds.opening with same | cleared
      · exact here.input_of_read v.copying (holds.copying.trans same) (path.trans (by decide)) argv env holds.input
      · exact (here.cleared holds.current holds.found).input_of_read v.copying (holds.copying.trans cleared)
          (path.trans (by decide)) argv env holds.input
    have grows : KernelFrame.Grows exec.before.external v.kernel := kernel.symm ▸ .refl
    have facts := imageFacts_of_files inv mi (fun e mem => (inv.edges e mem).files) stable deployment
      (KfSigkill.pending_quiet KfSigkill.pid1ResumeOthers inv call other) (creds call nr) kept
      grows task holds input (limits kernel holds ((fresh_credentials holds).trans (task ▸ creds call nr)))
    exact ⟨v.choice, v.mid.backing, v.fresh, v.group,
      committedImage inv (congrArg KernelData.fileSystem kernel) executes holds facts⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec
