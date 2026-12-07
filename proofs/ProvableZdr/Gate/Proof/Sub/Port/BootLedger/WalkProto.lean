import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.ConnB
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.ConnC
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.HbA
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.HbD
import ProvableZdr.Gate.Census.All

/-! # Boot ledger: the walk through `boot::connect` and `boot::heartbeat`

A selected PID-1 instruction at a row of `connectRow` (callers 0x400aa7 or 0x400ac9) or
`heartbeatRow` (caller 0x400ab7) reaches a position whose boot row holds. CALLs enter
`wrapperRow`; the RETs (0x40055b, 0x4005db, 0x4005e5) return to `mainRow`. The eight protocol
branches use the `Branch` facts of their rows.

PID 1 stays selected (no `SYSCALL` in these functions), so the target position is its live
context. The per-instruction steps are in `BootLedger/ConnectHeartbeatWalk/` (`Conn*`, `Hb*`); this file reads the
PC off the row and the measured instruction boundaries, and dispatches. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

namespace W2
open X86 X86Proofs Census

/-- The instruction boundaries of `boot::connect`. -/
def connPCs : List Nat :=
  [0x400510, 0x400511, 0x400512, 0x400516, 0x400518, 0x40051d, 0x400520, 0x400523, 0x400525,
   0x40052d, 0x400531, 0x40053a, 0x40053f, 0x400542, 0x400547, 0x40054b, 0x40054d, 0x400552,
   0x400555, 0x400559, 0x40055a, 0x40055b]

/-- The instruction boundaries of `boot::heartbeat`. -/
def hbPCs : List Nat :=
  [0x400560, 0x400562, 0x400563, 0x400564, 0x400567, 0x400570, 0x400575, 0x400578, 0x40057f,
   0x400584, 0x400588, 0x40058a, 0x40058e, 0x400590, 0x400595, 0x40059a, 0x4005a0, 0x4005a5,
   0x4005a8, 0x4005ab, 0x4005b0, 0x4005b4, 0x4005b6, 0x4005b9, 0x4005bb, 0x4005bf, 0x4005c1,
   0x4005c6, 0x4005c8, 0x4005cb, 0x4005d0, 0x4005d4, 0x4005d8, 0x4005d9, 0x4005db, 0x4005dc,
   0x4005de, 0x4005e2, 0x4005e3, 0x4005e5]

theorem conn_table : ((List.range 0x4c).all fun q =>
    !ReleasePC.reached (0x400510 + q) || decide (0x400510 + q ∈ connPCs)) = true := by decide +kernel

theorem conn_boundaries : ∀ q < 0x4c, ReleasePC.reached (0x400510 + q) = true →
    0x400510 + q ∈ connPCs := by
  intro q lt r
  have := List.all_eq_true.mp conn_table q (List.mem_range.mpr lt)
  simpa [r] using this

theorem hb_table : ((List.range 0x86).all fun q =>
    !ReleasePC.reached (0x400560 + q) || decide (0x400560 + q ∈ hbPCs)) = true := by decide +kernel

theorem hb_boundaries : ∀ q < 0x86, ReleasePC.reached (0x400560 + q) = true →
    0x400560 + q ∈ hbPCs := by
  intro q lt r
  have := List.all_eq_true.mp hb_table q (List.mem_range.mpr lt)
  simpa [r] using this

theorem syscall_low_map : ∀ x ∈ syscallPCs.map BitVec.toNat, x < 0x400400 := by decide +kernel

theorem syscall_low {x : BitVec 64} (mem : x ∈ syscallPCs) : x.toNat < 0x400400 :=
  syscall_low_map _ (List.mem_map_of_mem mem)

theorem connectRow_range {second : Bool} {h : List Edge} {s : KernelState} {ctx : ThreadContext}
    (row : connectRow second h s ctx) :
    0x400510 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x40055b := by
  unfold connectRow at row
  simp only at row
  repeat' (first | omega | exact row.elim | split at row)

theorem heartbeatRow_range {h : List Edge} {s : KernelState} {ctx : ThreadContext}
    (row : heartbeatRow h s ctx) :
    0x400560 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x4005e5 := by
  unfold heartbeatRow at row
  simp only at row
  repeat' (first | omega | exact row.elim | split at row)

end W2

open W2 in
/-- Step lemma for `bootLedger_step`. -/
theorem walk_proto {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (target : MachineInv u) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (enterU : enterSite u = none)
    (chain : callers h = [0x400aa7, 0x40000a] ∨ callers h = [0x400ac9, 0x40000a] ∨
      callers h = [0x400ab7, 0x40000a])
    (row : bootRow h s .running (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have R : Run h s w i u es := ⟨inv, parts, active, step⟩
  -- The PC lies in one of the two functions, at a measured boundary.
  have range : (0x400510 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x40055b) ∨
      (0x400560 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4005e5) := by
    rcases chain with c | c | c <;> simp only [bootRow, c] at row
    · exact .inl (connectRow_range row)
    · exact .inl (connectRow_range row)
    · exact .inr (heartbeatRow_range row)
  have reached : ReleasePC.reached s.RIP.toNat = true :=
    reached_at R.m active (by omega) (by omega)
  -- PID 1 stays selected.
  have selU : Control.selected u := by
    obtain ⟨kind, _, specFn⟩ := Proof.Census.All.stepSpec_of_reached (pc := s.RIP) reached
    have spec := specFn inv active rfl step
    cases kind with
    | sys =>
      obtain ⟨_, _, _, _, issued, _⟩ := spec
      have := syscall_low issued.site
      omega
    | ord se np =>
      obtain ⟨rr, _, _⟩ := spec
      exact selected_of_runRow active rr
  refine Pid1Positions.of_selected selU ?_
  rcases chain with c | c | c
  · -- `boot::connect` for port 9000
    simp only [bootRow, c] at row
    have cs : callers h = [connCaller false, 0x40000a] := c
    have hr := connectRow_range row
    rw [capture_rip] at hr
    have mem := conn_boundaries (s.RIP.toNat - 0x400510) (by omega)
      (by rw [show 0x400510 + (s.RIP.toNat - 0x400510) = s.RIP.toNat by omega]; exact reached)
    rw [show 0x400510 + (s.RIP.toNat - 0x400510) = s.RIP.toNat by omega] at mem
    simp only [connPCs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p |
      p | p
    · exact conn_pro false R cs (.inl p) row
    · exact conn_pro false R cs (.inr (.inl p)) row
    · exact conn_pro false R cs (.inr (.inr p)) row
    · exact conn_516 false R cs p row
    · exact conn_518 false R cs p row
    · exact conn_51d false R cs p row
    · exact conn_520 false R cs p row
    · exact conn_523 false R cs p row
    · exact conn_525 false R cs p row
    · exact conn_52d false R cs p row
    · exact conn_531 false R cs p row
    · exact conn_53a false R cs p row
    · exact conn_53f false R cs p row
    · exact conn_542 false R cs p row
    · exact conn_547 false R cs p row
    · exact conn_54b false R cs p row
    · exact conn_54d false R cs p
    · exact conn_552 false R cs p row
    · exact conn_epi false R cs (.inl p) row
    · exact conn_epi false R cs (.inr (.inl p)) row
    · exact conn_epi false R cs (.inr (.inr p)) row
    · exact conn_55b false R cs p row
  · -- `boot::connect` for port 5000
    simp only [bootRow, c] at row
    have cs : callers h = [connCaller true, 0x40000a] := c
    have hr := connectRow_range row
    rw [capture_rip] at hr
    have mem := conn_boundaries (s.RIP.toNat - 0x400510) (by omega)
      (by rw [show 0x400510 + (s.RIP.toNat - 0x400510) = s.RIP.toNat by omega]; exact reached)
    rw [show 0x400510 + (s.RIP.toNat - 0x400510) = s.RIP.toNat by omega] at mem
    simp only [connPCs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p |
      p | p
    · exact conn_pro true R cs (.inl p) row
    · exact conn_pro true R cs (.inr (.inl p)) row
    · exact conn_pro true R cs (.inr (.inr p)) row
    · exact conn_516 true R cs p row
    · exact conn_518 true R cs p row
    · exact conn_51d true R cs p row
    · exact conn_520 true R cs p row
    · exact conn_523 true R cs p row
    · exact conn_525 true R cs p row
    · exact conn_52d true R cs p row
    · exact conn_531 true R cs p row
    · exact conn_53a true R cs p row
    · exact conn_53f true R cs p row
    · exact conn_542 true R cs p row
    · exact conn_547 true R cs p row
    · exact conn_54b true R cs p row
    · exact conn_54d true R cs p
    · exact conn_552 true R cs p row
    · exact conn_epi true R cs (.inl p) row
    · exact conn_epi true R cs (.inr (.inl p)) row
    · exact conn_epi true R cs (.inr (.inr p)) row
    · exact conn_55b true R cs p row
  · -- `boot::heartbeat`
    simp only [bootRow, c] at row
    have hr := heartbeatRow_range row
    rw [capture_rip] at hr
    have mem := hb_boundaries (s.RIP.toNat - 0x400560) (by omega)
      (by rw [show 0x400560 + (s.RIP.toNat - 0x400560) = s.RIP.toNat by omega]; exact reached)
    rw [show 0x400560 + (s.RIP.toNat - 0x400560) = s.RIP.toNat by omega] at mem
    simp only [hbPCs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p |
      p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    · exact hb_pro R c (.inl p) row
    · exact hb_pro R c (.inr (.inl p)) row
    · exact hb_pro R c (.inr (.inr p)) row
    · exact hb_564 R c p row
    · exact hb_567 R c p row
    · exact hb_570 R c p row
    · exact hb_575 R c p row
    · exact hb_578 R c p row
    · exact hb_57f R c p row
    · exact hb_584 R c p row
    · exact hb_588 R c p row
    · exact hb_58a R c p row
    · exact hb_58e R c p row
    · exact hb_590 R c p row
    · exact hb_595 R c p row
    · exact hb_args R c (.inl p) row
    · exact hb_args R c (.inr (.inl p)) row
    · exact hb_args R c (.inr (.inr (.inl p))) row
    · exact hb_args R c (.inr (.inr (.inr p))) row
    · exact hb_5ab R c p row
    · exact hb_5b0 R c p row
    · exact hb_5b4 R c p row
    · exact hb_5b6 R c p row
    · exact hb_5b9 R c p row
    · exact hb_5bb R c p row
    · exact hb_5bf R c p row
    · exact hb_5c1 R c p row
    · exact hb_5c6 R c p row
    · exact hb_5c8 R c p row
    · exact hb_5cb R c p row
    · exact hb_5d0 R c p row
    · exact hb_epi R c (.inl p) row
    · exact hb_epi R c (.inr (.inl p)) row
    · exact hb_epi R c (.inr (.inr (.inl p))) row
    · exact hb_ret R c (.inl p) row
    · exact hb_5dc R c p
    · exact hb_epi R c (.inr (.inr (.inr (.inl p)))) row
    · exact hb_epi R c (.inr (.inr (.inr (.inr (.inl p))))) row
    · exact hb_epi R c (.inr (.inr (.inr (.inr (.inr p))))) row
    · exact hb_ret R c (.inr p) row

end ProvableZdr.Gate.Proof.Boot
