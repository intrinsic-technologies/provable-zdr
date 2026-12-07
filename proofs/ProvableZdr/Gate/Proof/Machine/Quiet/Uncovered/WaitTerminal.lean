import ProvableZdr.Gate.Proof.Sub.MTruncate.Gone
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitGone
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitTerminal
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotDefs

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Attempt Launch Sub.MTruncate

/-- The monitor has already entered its terminal phase at every invariant endpoint
following the failed wait, including a status-copy fault after reaping. -/
theorem terminal_of_failedWait {h s w tid} (inv : Invariant installed h s w)
    (failed : FailedOn h tid) : isTerminalPhase (monAt installed h).session.phase = true := by
  obtain ⟨k,e,c,n,at_,call,who,nr,result,neg,_⟩ := failed
  have valid := monAt_valid_take inv.endpoint.monitor (k + 1)
  rw [monAt_take_succ installed h at_] at valid
  have first : isTerminalPhase (monAt installed (h.take (k+1))).session.phase = true := by
    rw [monAt_take_succ installed h at_]
    exact observe_wait_failed_terminal call who nr result neg valid
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  simpa using terminal_persists inv.endpoint.monitor
    (fun j hj => send82Quiet_of_invariant inv j (Nat.le_of_lt hj)) first h.length (by omega)

/-- The parent cannot enter another record read after a failed wait. -/
theorem noRecord_of_failedWait {h s w tid} (inv : Invariant installed h s w)
    (failed : FailedOn h tid) : ¬ AtRecord s := by
  intro atRecord
  have mem := inv.endpoint.memory.record atRecord
  have terminal := terminal_of_failedWait inv failed
  cases ph : (monAt installed h).session.phase <;>
    simp [ph, isTerminalPhase, RecordMemory] at terminal mem

end ProvableZdr.Gate.Proof.QuietRest
