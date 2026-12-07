import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialMeasured
import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageProjection

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.ChildTrack Sub.ExecIsolation

/-- The selected incarnation reaches exec after both measured identity changes. -/
def DropSitesAtExec (h : List Edge) (s : KernelState) (tid : Tid) : Prop :=
  ∀ {pre f tail p}, h = pre ++ f :: tail → Birth pre f tid p →
    (∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid) →
    Walk rules tid p f.after tail (.setup 3) s → MeasuredDrops tid tail

/-- Project the final task credentials from the selected fork's own successful setter replies. -/
theorem execCredentials_of_sites {h w e tid} (inv : Invariant installed h e.before w)
    (hit : executed e tid = true) (sites : DropSitesAtExec h e.before tid)
    (call : KernelData.PendingSyscall e.before.external tid)
    (limits : ResourceLimits) (root : RootImage) (sys user : List UInt8) :
    execCredentials call.task.credentials = (Llama2c.deployment limits root sys user).credentials := by
  obtain ⟨s,d,u,es⟩ := e
  cases d <;> try { contradiction }
  case reply answers =>
    have src := inv.sourceFacts
    obtain ⟨pre,f,tail,p,cut,birth,live,walk⟩ := record_at_exec inv src.machine src.extra.childTrack hit
    have found := (pendingSyscall_lookup call).2.1
    have sequence := dropSequence_of_calls inv cut birth live (Pipes.live_at_exec src.machine hit)
      (sites cut birth live walk)
    have row := credentials_at_exec inv cut birth sequence
    rw [credentialRow,found,Option.map_some,Option.some.injEq] at row
    exact (congrArg execCredentials row).trans (credentials_after_drops limits root sys user)
  all_goals simp [executed,Id.run,pure] at hit

end ProvableZdr.Gate.Proof.Sub.ChildExec
