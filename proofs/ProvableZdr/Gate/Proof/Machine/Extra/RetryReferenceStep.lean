import ProvableZdr.Gate.Proof.Machine.Extra.RetryReferences
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Both ends of an accepted PID-1 retry see the same held reference and VSOCK direction
when PID 1 reblocks. The machine invariant supplies all raw source premises. -/
theorem pid1_retry_references {s u : KernelState} {t e old new saved wait answers es}
    (mi : MachineInv s) (prior : s.external.task? pid1 = some t) (before : t.phase = .blocked e old)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (found : u.external.task? pid1 = some new) (blocked : new.phase = .blocked saved wait) :
    old.references.head? = wait.references.head? ∧ ∀ sending, transferFile? sending old = transferFile? sending wait := by
  obtain ⟨g,m,task,entry,reason,pre,post,hit,ph,_,trace,_⟩ := (KernelFrame.resume mi step).trace
  cases Option.some.inj (prior.symm.trans hit)
  cases before.symm.trans ph
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨init,row,group,_,_⟩ := mi.pid1.pid1Process.task
  cases Option.some.inj (prior.symm.trans row)
  exact retryTrace_references (pre.host ▸ mi.pid1.pid1Process.rootNamespace) group
    (facts.waits _ _ _ _ prior before) trace (by simpa only [KernelData.task?,post.tasks] using found) blocked

end ProvableZdr.Gate.Proof.Extra.KernelStop
