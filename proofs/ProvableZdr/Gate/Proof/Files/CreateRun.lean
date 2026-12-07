import ProvableZdr.Gate.Proof.Files.DefaultRun
import ProvableZdr.Gate.Proof.Files.SignalActions
import ProvableZdr.Gate.Proof.Files.ForkHistory
import ProvableZdr.Gate.Proof.Files.OpenMetadata
import LinuxUserProofs.VM.ExitGroup

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem fatal_init {s u : KernelState} {status es forced out}
    (root : s.external.hostFacts.nestedPidNamespace = .known false) :
    (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s .namespaceInit status es forced ≠ .next u out := by
  intro ran
  let k := if forced then s.external.clearUnkillable .namespaceInit else s.external
  have same : k.hostFacts = s.external.hostFacts := by unfold k KernelData.clearUnkillable; repeat' first | rfl | split
  have gap := VM.fatal_global_init k .namespaceInit status (by rw [same,root]; rfl)
  rw [fatal_delivery_eq] at ran
  change (match runOutcome k [] (Exit.fatal .namespaceInit status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  rw [gap] at ran; contradiction

private theorem trapped_init {s u : KernelState} {p t trap growth es}
    (ref : KernelData.TaskAt s.external t) (group : ref.task.process = .namespaceInit)
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (actions : ∀ p, s.external.process? .namespaceInit = some p → ∀ sig,
      (p.action sig).handler = Signal.SIG_DFL ∨ (p.action sig).handler = Signal.SIG_IGN) :
    Engine.trapped p s ref trap growth ≠ .next u es := by
  intro ran
  unfold Engine.trapped at ran
  dsimp only [Id.run,bind,pure] at ran
  split at ran <;> try contradiction
  rename_i proc present
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  rename_i sig chosen
  have forced : Engine.forcedHandler proc ref.task sig = none := by
    rcases actions _ (group ▸ present) sig with default | ignored
    · simp [Engine.forcedHandler,default]
    · simp [Engine.forcedHandler,ignored]
  rw [forced] at ran
  change (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s ref.task.process _ _ true = .next u es at ran
  rw [group] at ran
  exact fatal_init root ran

/-- With global init as the sole task, a synchronous trap with a default or
ignored source disposition has no accepted successor, including after retries. -/
theorem single_trap_reject (platform : GeneratedPlatformFrame) {s after u : KernelState} {i tid trap growth es}
    (single : VM.OnlyTask s pid1) (process : Pid1ProcessFacts s.external)
    (actions : ∀ p, s.external.process? .namespaceInit = some p → ∀ sig,
      (p.action sig).handler = Signal.SIG_DFL ∨ (p.action sig).handler = Signal.SIG_IGN)
    (task : KernelData.UserExecution s.external tid) (ran : Attempt.run P s task i = .trap trap after)
    (ref : KernelData.TaskAt after.external tid) : Engine.trapped P after ref trap growth ≠ .next u es := by
  have who := single tid task.task (Option.get_mem task.present)
  subst tid
  obtain ⟨root,groups,threads⟩ := attempt_processes platform i task (.inr (.inr ⟨trap,ran⟩))
  obtain ⟨init,found,group,_,_⟩ := process.task
  have g := threads pid1
  rw [show after.external.task? pid1 = some ref.task from Option.get_mem ref.present,found] at g
  exact trapped_init ref ((Option.some.inj g).trans group) (root.trans process.rootNamespace)
    (fun p lookup => actions p (by simpa only [KernelData.process?,groups] using lookup))

end ProvableZdr.Gate.Proof.Files
