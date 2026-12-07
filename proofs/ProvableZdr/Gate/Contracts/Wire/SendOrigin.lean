import ProvableZdr.Gate.Contracts.Wire.CallUniqueness
import ProvableZdr.Gate.Contracts.Wire.PublicWrite
import ProvableZdr.Gate.Contracts.Wire.ClassifiedDecision

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

private theorem same_channel {a b : SessionFd} {m e c} (left : SessionFd.call a m e c)
    (right : SessionFd.call b m e c) : a = b := by
  obtain ⟨fd,ofd,file,seen,socket,_⟩ := left
  obtain ⟨fd',ofd',file',seen',socket',_⟩ := right
  cases Option.some.inj (seen.symm.trans seen')
  cases a
  cases b
  congr 1
  · exact fd.symm.trans fd'
  · exact Option.some.inj (ofd.symm.trans ofd')
  · exact Option.some.inj (socket.symm.trans socket')

/-- A transport proof for one archived send is sufficient. The universal
quantifier in WriteCoverage adds no obligation to reconstruct the CALL,
socket, or outcome for another choice of the invariant witnesses. -/
theorem writeCoverage_iff_outcome {h e c w pre issued old ch f next b j}
    (pending : PendingSend installed h e c w pre issued old ch f next b j) :
    WriteCoverage h w e c ↔ WriteOutcome h pre issued e c ch f := by
  constructor
  · exact fun all => all pre issued old ch f next b j pending
  · intro outcome pre' issued' old' ch' f' next' b' j' other
    obtain ⟨rfl,rfl⟩ := last_wire_call_unique pending.origin other.origin
    have frame := (Phase.sending.inj (pending.phase.symm.trans other.phase)).1
    have channel := same_channel pending.fd other.fd
    cases frame
    cases channel
    exact outcome

theorem sendDecision_of_outcome {h s d u es c w pre issued old ch f next b j}
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 1)
    (pending : PendingSend installed h ⟨s,d,u,es⟩ c w pre issued old ch f next b j)
    (outcome : WriteOutcome h pre issued ⟨s,d,u,es⟩ c ch f) : DecisionCoverage h s w d (SendCall h w) := by
  apply DecisionCoverage.kernel
  rw [step]
  exact ⟨c,call,pid,nr,(writeCoverage_iff_outcome pending).2 outcome⟩

end ProvableZdr.Gate.Contracts.Wire
