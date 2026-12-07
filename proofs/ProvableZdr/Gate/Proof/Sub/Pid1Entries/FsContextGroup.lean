import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextExit
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextSteps

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Syscalls
open FsContexts

/-- The inline path through signal death, group exit and exec cleanup can erase a context.
The contexts it retains all satisfy the source predicate. -/
theorem FsContextExit.Edit.retained {k u : KernelData} {q : FsContext → Prop}
    (edits : FsContextExit.Edit k u) (all : All q k) (net : OnlyVsockSockets k) :
    All q u ∧ OnlyVsockSockets u := by
  induction edits with
  | @tables a b eq =>
    have contexts : b.fsContexts = a.fsContexts := congrArg (fun p => p.2.1) eq
    have sockets : b.sockets = a.sockets := congrArg (fun p => p.2.2) eq
    exact ⟨of_table_eq contexts all, fun id socket found => net id socket
      (by simpa only [KernelData.socket?, sockets] using found)⟩
  | stores h =>
    cases Procs.MemoryFrame.of_stores h
    exact ⟨all, net⟩
  | release ran => exact all.releaseDeparted net ran
  | install _ _ _ _ _ _ _ _ _ _ _ _ contexts sockets =>
    exact ⟨of_table_eq contexts all, fun id socket found => net id socket
      (by simpa only [KernelData.socket?, sockets] using found)⟩
  | trans _ _ first last =>
    obtain ⟨middle, sockets⟩ := first all net
    exact last middle sockets

namespace FsContexts

private theorem dispatch {q : FsContext → Prop} {k : KernelData} {nr raw answers cpu r handler}
    (site : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out, last) →
      All q last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : All q r.kernel := by
  unfold Syscalls.execute at ran
  rw [site] at ran
  obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok ran
  rw [kernel]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out, mid, actual, rest⟩ := run_bind_ok whole
  have keep := body actual
  dsimp only at rest
  split at rest
  · obtain ⟨_, c, got, tail⟩ := run_bind_ok rest
    obtain ⟨rfl, _⟩ := run_getCurrentTask got
    obtain ⟨_, _, sweep, finish⟩ := run_bind_ok tail
    obtain ⟨_, same⟩ := Prod.mk.inj (Except.ok.inj finish)
    subst last
    exact of_table_eq (Files.driver_fs_contexts sweep) keep
  · obtain ⟨_, same⟩ := Prod.mk.inj (Except.ok.inj rest)
    subst last
    exact keep

/-- Row 231 can run every exit stage inside the reply. -/
theorem group_rawRows (q : FsContext → Prop) : RawRows q [231] := by
  intro h s w tid answers r call _ src _ member ran old
  have nr : Engine.syscallNumber call.entry.context = 231 :=
    BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)
  rw [nr] at ran
  refine dispatch (q := q)
    (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ?_ ran
  intro last out wrapped
  apply stack_retries (Q := fun _ k => All q k) _ wrapped
  intro c last out grows actual
  have sockets := grows.induct_state (A := OnlyVsockSockets) src.machine.sockets (by
    intro k id start n region _ before
    unfold StackGrowth.grow
    split <;> exact before)
  have edits := FsContextExit.group c.kernel _ (ctx := c) (.tables rfl) actual
  exact (edits.retained (of_table_eq (grows_table grows) old) sockets).1

end FsContexts
end ProvableZdr.Gate.Proof.Pid1Entries
