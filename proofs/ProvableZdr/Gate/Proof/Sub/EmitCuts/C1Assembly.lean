/- `C1.C1Classify` from the cleanup issue PC and the per-call handler facts. -/
import ProvableZdr.Gate.Proof.Sub.EmitCuts.Classify

/-! # C1 by issue PC

`CleanupIssuedPc` (closed in the main proof by `Pid1Sites.cleanupIssuedPc` with
`Kept.Overflow.overflow_chain`, `launchReturnChain` and `launchReturnBranch`) puts the issue PC of
an emitting cleanup call at one of the six cleanup syscall sites. Each site's measured row fixes
the call number:

| PC | number | case |
|---|---|---|
| `0x4000ae` | 34 `pause` | impossible: a reply of `pause` is a release turn; a resumed `pause` waits on `.pause` |
| `0x400232` | 3 `close` | `CloseInput`: an emitting cleanup close is the input-writer close (excluded) |
| `0x400270` | 61 `wait4` | `ChildReturn` (`WaitChildReturn`) |
| `0x400295` | 62 `kill` | `ChildReturn` (`KillResult`, `ChildReturnSilence`) |
| `0x400349` | 230 `clock_nanosleep` | retry (`RetryWake`, `RetryPhase`, `RetryRemaining`, `RetryNoGatePipes`) |
| `0x4003e6` | 2 `open` | open (`OpenReply`, `OpenCallArgs`, `OpenPhase`, `OpenNoGatePipes`) | -/

namespace ProvableZdr.Gate.Proof.Cleanup.C1
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- NAMED INPUT. An emitting cleanup `close` is the last-writer
close of the active attempt's input pipe. Why true: cleanup closes only the active attempt's
pipe slots (`PipeSlots`, `CloseFdIdentity`), and the monitor's `close` observation changes only
`inputClosed` on the last writer of `pipes[0]`; any other close emits nothing. -/
def CloseInput : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 3 →
    InputClose h ⟨s,d,u,es⟩

/-- NAMED INPUT. An emitting cleanup `open` is a reply: the
`open` handler of a regular file never blocks, so PID 1 never waits with an `open` entry. -/
def OpenReply : Prop := ∀ {h s w d u es c},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s d = .cleanup → Engine.step P s d = .next u es →
    Emitting h s d → IssuedCall h ⟨s,d,u,es⟩ c → c.nr = 2 →
    ∃ answers, d = .reply answers

/-- `pid1_pause_wait inv.prefixMachineInv inv` (`Machine/Pid1PauseWait.lean`). -/
def PauseWaitsAt : Prop := ∀ {h s w}, Invariant installed h s w →
    ∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      Engine.syscallNumber entry.context = 34 → wait = .pause

private theorem rows_unique : Coverage.syscallRows.all (fun a =>
    Coverage.syscallRows.all (fun b => a.1 != b.1 || a.2 == b.2)) = true := by
  decide +kernel

private theorem row_number {pc n m : Nat} (a : (pc, n) ∈ Coverage.syscallRows)
    (b : (pc, m) ∈ Coverage.syscallRows) : n = m := by
  have := List.all_eq_true.mp (List.all_eq_true.mp rows_unique _ a) _ b
  simpa using this

/-- The call number at each cleanup syscall site. -/
private theorem cleanup_number {pc : Nat} {n : Nat} (row : (pc, n) ∈ Coverage.syscallRows)
    (mem : pc ∈ [0x4000ae, 0x400232, 0x400270, 0x400295, 0x400349, 0x4003e6]) :
    (pc = 0x4000ae ∧ n = 34) ∨ n = 3 ∨ n = 61 ∨ n = 62 ∨ n = 230 ∨ n = 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, row_number row (by decide +kernel)⟩
  · exact .inr (.inl (row_number row (by decide +kernel)))
  · exact .inr (.inr (.inl (row_number row (by decide +kernel))))
  · exact .inr (.inr (.inr (.inl (row_number row (by decide +kernel)))))
  · exact .inr (.inr (.inr (.inr (.inl (row_number row (by decide +kernel))))))
  · exact .inr (.inr (.inr (.inr (.inr (row_number row (by decide +kernel))))))

theorem c1Classify_of (issuedPc : CleanupIssuedPc) (pauseWaits : PauseWaitsAt)
    (closeInput : CloseInput) (wait : WaitChildReturn) (killResult : KillResult)
    (silence : ChildReturnSilence) (wake : RetryWake) (retryPhase : RetryPhase)
    (remaining : RetryRemaining) (retryPipes : RetryNoGatePipes) (openReply : OpenReply)
    (args : OpenCallArgs) (openPhase : OpenPhase) (openPipes : OpenNoGatePipes) :
    C1Classify := by
  intro h s w d u es c inv source target net engine site step emit covered issued closed
  obtain ⟨_, _, _, _, pc, _, _, _, _, _, mem, regs⟩ :=
    issuedPc inv source target net engine site step emit covered issued
  rcases cleanup_number regs.row mem with ⟨_, n34⟩ | n3 | n61 | n62 | n230 | n2
  · exfalso
    rcases issued.packet with ⟨_, _, _, ne⟩ | ⟨_, task, entry, wt, _, found, blocked, _, _, nonpause, num, _⟩
    · exact ne n34
    · have number : Engine.syscallNumber entry.context = 34 := by
        apply BitVec.eq_of_toNat_eq
        rw [← num, n34]; rfl
      exact nonpause (pauseWaits inv task entry wt found blocked number)
  · exact (closed (closeInput inv source target site step emit issued n3)).elim
  · exact wait_case_of_facts inv source target site step emit issued n61 wait
  · exact kill_case_of_facts inv source target site step emit issued n62 killResult silence
  · exact retry_case_of_facts inv source target site step emit issued n230 wake retryPhase
      remaining retryPipes
  · obtain ⟨answers, rfl⟩ := openReply inv source target site step emit issued n2
    exact open_case_of_facts inv source target site step emit issued n2 args openPhase openPipes

end ProvableZdr.Gate.Proof.Cleanup.C1
