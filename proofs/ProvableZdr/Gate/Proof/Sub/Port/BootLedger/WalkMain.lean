import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.StartWalk.Start
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.StartWalk.Session

/-! # Boot ledger: the walk through `_start` and `gate_main`

A selected PID-1 instruction at a row of `entryRow` (no caller) or `mainRow` (caller 0x40000a)
reaches a position whose boot row holds. CALLs enter the callee's row (`connectRow`,
`heartbeatRow`, `wrapperRow`); the RET at 0x4009b4 returns to `entryRow` at 0x40000f.

The cases live under `BootLedger/StartWalk/`: `Plain` (one kernel check over the census entries of
`gate_main` for the PCs whose rows carry no register facts), `Edges` (the six CALLs into the
marker and NSM wrappers), `Start` (`_start`, the failure RET, the fall into the first framed
read), `Proto` (the socket-protocol PCs 0x400aa2..0x400ac9). -/

set_option linter.deprecated false

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

namespace W1

theorem mainRow_range {h : List Edge} {s : KernelState} {ctx : ThreadContext}
    (row : mainRow h s ctx) : 0x400980 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x400b56 := by
  dsimp only [mainRow] at row
  generalize ctx.RIP.toNat = pc at row ⊢
  repeat' (split at row)
  all_goals first | exact row.elim | omega

/-- The `gate_main` PCs whose rows or successor rows carry register or branch facts. -/
def specials : List Nat :=
  [0x400990, 0x4009e9, 0x400a4b, 0x400a6c, 0x400a7a, 0x400a88, 0x4009b4, 0x400aa2, 0x400aa7,
   0x400aac, 0x400aae, 0x400ab4, 0x400ab7, 0x400abc, 0x400abe, 0x400ac4, 0x400ac9, 0x400ace, 0x400ad2, 0x400ad8, 0x400b56] ++ sessionStores

set_option maxRecDepth 100000 in
theorem main_cover : ∀ n < 0x1d7, ReleasePC.reached (0x400980 + n) = true →
    (0x400980 + n) ∈ plainPCs ∨ (0x400980 + n) ∈ specials := by
  decide +kernel

end W1

/-- Step lemma for `bootLedger_step`. -/
theorem walk_main {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (target : MachineInv u) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (enterU : enterSite u = none)
    (chain : callers h = [] ∨ callers h = [0x40000a])
    (row : bootRow h s .running (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have mi := parts.machine
  rcases chain with c | c
  · rw [W1.bootRow_entry c] at row
    exact W1.start_step inv mi active step enterU c row
  rw [W1.bootRow_main c] at row
  have range := W1.mainRow_range row
  rw [W1.capture_rip] at range
  have reached := Census.gate_reached_of_gateInstruction
    (inv.endpoint.refined.machine.gateAt active (by omega) (by omega))
  obtain ⟨n, hn⟩ : ∃ n, s.RIP.toNat = 0x400980 + n := ⟨s.RIP.toNat - 0x400980, by omega⟩
  have cover := W1.main_cover n (by omega) (hn ▸ reached)
  rw [← hn] at cover
  rcases cover with plain | sp
  · exact W1.plain_step inv mi active step c plain row
  rw [W1.specials, List.mem_append] at sp
  rcases sp with sp | late
  case inr => exact W1.step_sessionStore inv mi active step c row late
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at sp
  rcases sp with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals first
    | exact W1.wrapper_call inv mi active step c row (by rw [p]; decide)
    | exact W1.ret_step inv parts active step c p
    | exact W1.tail_step inv active step enterU p
    | exact W1.step_aa2 inv mi active step c p row
    | exact W1.step_aa7 inv mi active step c p row
    | exact W1.step_aac inv mi active step c p row
    | exact W1.step_aae inv mi active step c p row
    | exact W1.step_ab4 inv mi active step c p row
    | exact W1.step_ab7 inv mi active step c p row
    | exact W1.step_abc inv mi active step c p row
    | exact W1.step_abe inv mi active step c p row
    | exact W1.step_ac4 inv mi active step c p row
    | exact W1.step_ac9 inv mi active step c p row
    | exact W1.step_ace inv mi active step c row p
    | exact W1.step_ad2 inv mi active step c row p
    | exact W1.step_ad8 inv mi active step c row p

end ProvableZdr.Gate.Proof.Boot
