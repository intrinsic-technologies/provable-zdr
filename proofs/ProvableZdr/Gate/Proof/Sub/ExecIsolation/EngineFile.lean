import ProvableZdr.Gate.Proof.Sub.ExecIsolation.EngineFileSource
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ImageFactsOf

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate Spec.Llama2c LinuxUser LinuxUserPrelude LinuxUserProofs

/-- `imageFacts_of` with fact (e') discharged: the `program` premise becomes `files` and `mi`. -/
theorem imageFacts_of_files {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (files : ∀ e ∈ h, OnlyModelFile e) {tid : Tid}
    {call : KernelData.PendingSyscall s.external tid} {S : KernelData → Prop}
    (stable : ExecPathStable s call S)
    {l : Loader.Launch} {lim : ResourceLimits} {minor : Nat} {body sys user : List UInt8}
    (deployment : l = Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gateElf minor body) sys user)
    (quiet : call.task.signalPending = false)
    (creds : execCredentials call.task.credentials = l.credentials)
    {v : ExecRead} {ip sp : Nat} {u : KernelData}
    (held : S v.kernel) (growth : KernelFrame.Grows s.external v.kernel) (same : v.task = call.task)
    (holds : v.Holds (Engine.syscallArguments call.entry.context) tid ip sp u)
    (input : v.input = Llama2c.input)
    (limits : v.process.limits = l.inherited.limits) :
    ImageFacts v l :=
  imageFacts_of inv stable deployment quiet creds held growth same holds input
    (program_of inv mi files growth holds
      (stable.2.2 v.kernel held v.space v.allocation v.path holds.space holds.copied))
    limits

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
