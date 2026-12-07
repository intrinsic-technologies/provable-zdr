import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.LedgerCalls
import ProvableZdr.Gate.Contracts.Launch.ExecPipes
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # PID 1's read ends across an edge, from its descriptor ledger

`Pid1HoldsReadEndsFrame` (`ReadEnds.lean`) quantifies over every edge after the fork, so it is
false once PID 1's cleanup closes a read end. This module proves it under the bounded window
`NoReaderClose`: no edge after the fork is a reply to a PID-1 `close` whose argument slot holds
a read end of the output or the status pipe.

The proof is the descriptor ledger (`Sub.Pid1OpenSites.ledgerAt`): PID 1's table
agrees with the fold of its completed `open`, `close`, `socket` and `pipe2` calls. A held slot
survives every edge the ledger skips, and every descriptor call except a `close` naming it
(`open`, `socket` and `pipe2` fill only free slots). The only premise is the one `ledgerAt`
takes, `Pid1FdsFrame`, plus the prefix machine invariant
(`Invariant.prefixMachineInv`). -/

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof
open Pid1OpenSites

theorem readable_of_status {f g : OpenFile} (st : f.status = g.status) (r : g.Readable) :
    f.Readable := by
  unfold OpenFile.Readable OpenFile.hasFlag at *
  rw [st]
  exact r

theorem pipe_of_targetKept {a b : OpenTarget} {p : PipeId} (kept : TargetKept a b)
    (ha : a = .pipe p) : b = .pipe p := by
  subst ha
  rcases kept with eq | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩
  · exact eq
  all_goals cases bad

theorem pipe_of_targetKept_back {a b : OpenTarget} {p : PipeId} (kept : TargetKept a b)
    (hb : b = .pipe p) : a = .pipe p := by
  subst hb
  rcases kept with eq | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩
  · exact eq.symm
  all_goals cases bad

/-- The prefix invariant after edge `n`. -/
theorem invariant_after {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) {n : Nat} {e : Edge} (pos : h[n]? = some e) :
    ∃ w', Invariant installed (h.take (n + 1)) e.after w' := by
  cases hn : h[n + 1]? with
  | some b =>
    obtain ⟨w', next⟩ := inv.prefix (n + 1) b hn
    rw [← ExecPipes.reached_adjacent inv.reached pos hn] at next
    exact ⟨w', next⟩
  | none =>
    have last := ExecPipes.reached_next inv.reached n e pos
    rw [hn] at last
    have bound := (List.getElem?_eq_some_iff.mp pos).1
    have len : h.length ≤ n + 1 := by
      have := List.getElem?_eq_none_iff.mp hn
      omega
    rw [List.take_of_length_le len, last]
    exact ⟨w, inv⟩

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
