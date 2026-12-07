import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.StartWalk.Plain
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Table
import ProvableZdr.Gate.Contracts.CallSetup.ReturnSlots
import ProvableZdr.Gate.Contracts.CallSetup.CallOrigins

/-! # Boot ledger walk: `_start`, the marker-wrapper CALLs, the RET and the exits

`_start` keeps the entry row up to its CALL into `gate_main`; the six CALLs of `gate_main` into
the raw wrappers before the socket protocol enter the wrapper rows; the failure RET at 0x4009b4
returns to 0x40000f; the jump to `gate_stop` and the fall into the first framed read enter a
site, which the target excludes. -/

set_option linter.deprecated false

namespace ProvableZdr.Gate.Proof.Boot.W1
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup Census

/-- The common shape of a direct CALL step. -/
theorem call_step {h s w i u es} {pc T : BitVec 64}
    (spec : StepSpec pc (.ord (.callPush 5) (.callDirect T)))
    (inv : Invariant installed h s w) (active : Control.selected s) (atPC : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ callers (h ++ [⟨s, .run i, u, es⟩]) = pc.toNat :: callers h ∧
      u.RIP = T := by
  obtain ⟨rr, ⟨_, push⟩, rip, _⟩ := spec inv active atPC step
  refine ⟨selected_of_runRow rr active, ?_, rip⟩
  rw [callers_push push]
  show s.RIP.toNat :: _ = _
  rw [atPC]

/-- A direct CALL keeps `rdi`. -/
theorem call_rdi {h s w i u es} {pc : BitVec 64} (len : gateCallLength pc.toNat = some 5)
    (inv : Invariant installed h s w) (active : Control.selected s) (atPC : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .rdi = s.regValue .rdi := by
  obtain ⟨row, _, ip, _⟩ := gateCallSite_of_length (atPC ▸ len)
  obtain ⟨holds, _⟩ := row.effect inv.endpoint.refined.machine active ip step
  exact holds.agrees.agree (.reg 7) (by simp) rfl

theorem bootRow_chain2 {h : List Edge} {s mode ctx} {a : Nat} (c : callers h = [a, 0x40000a])
    (na : a ≠ 0x400aa7 ∧ a ≠ 0x400ac9 ∧ a ≠ 0x400ab7) :
    bootRow h s mode ctx = wrapperRow [a, 0x40000a] mode h s ctx := by
  unfold bootRow; rw [c]
  split <;> simp_all


/-- The six CALLs of `gate_main` into the marker and NSM wrappers. -/
theorem wrapper_call {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (row : mainRow h s (ThreadContext.capture s))
    (p : s.RIP.toNat ∈ [0x400990, 0x4009e9, 0x400a4b, 0x400a6c, 0x400a7a, 0x400a88]) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have mv := moves inv mi active step
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at p
  rcases p with p | p | p | p | p | p
  · obtain ⟨sel, c', rip⟩ := call_step F400980P0.step400990 inv active (BitVec.eq_of_toNat_eq p) step
    rw [c] at c'
    have x := (level_of_mainRow (l := 2) (by rw [capture_rip, p]; rfl) row).move mv
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_chain2 c' (by decide)]
    simp only [wrapperRow, capture_rip, rip]
    exact ⟨by decide, by decide, x.1, x.2, fun e => absurd e (by decide), rfl⟩
  · obtain ⟨sel, c', rip⟩ := call_step F400980P0.step4009e9 inv active (BitVec.eq_of_toNat_eq p) step
    rw [c] at c'
    have x := (level_of_mainRow (l := 2) (by rw [capture_rip, p]; rfl) row).move mv
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_chain2 c' (by decide)]
    simp only [wrapperRow, capture_rip, rip]
    exact ⟨by decide, by decide, x.1, x.2, fun e => absurd e (by decide), rfl⟩
  · obtain ⟨sel, c', rip⟩ := call_step F400980P0.step400a4b inv active (BitVec.eq_of_toNat_eq p) step
    rw [c] at c'
    have x := (level_of_mainRow (l := 2) (by rw [capture_rip, p]; rfl) row).move mv
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_chain2 c' (by decide)]
    simp only [wrapperRow, capture_rip, rip]
    exact ⟨by decide, by decide, x.1, x.2, fun e => absurd e (by decide), rfl⟩
  · obtain ⟨sel, c', rip⟩ := call_step F400980P0.step400a6c inv active (BitVec.eq_of_toNat_eq p) step
    rw [c] at c'
    have x := (level_of_mainRow (l := 2) (by rw [capture_rip, p]; rfl) row).move mv
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_chain2 c' (by decide)]
    simp only [wrapperRow, capture_rip, rip]
    exact ⟨by decide, by decide, x.1, x.2, fun e => absurd e (by decide), rfl⟩
  · obtain ⟨sel, c', rip⟩ := call_step F400980P0.step400a7a inv active (BitVec.eq_of_toNat_eq p) step
    rw [c] at c'
    have x := (level_of_mainRow (l := 2) (by rw [capture_rip, p]; rfl) row).move mv
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_chain2 c' (by decide)]
    simp only [wrapperRow, capture_rip, rip]
    exact ⟨by decide, by decide, x.1, x.2, fun e => absurd e (by decide), rfl⟩
  · obtain ⟨sel, c', rip⟩ := call_step F400980P0.step400a88 inv active (BitVec.eq_of_toNat_eq p) step
    rw [c] at c'
    have x := (level_of_mainRow (l := 1) (by rw [capture_rip, p]; rfl) row).move mv
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_chain2 c' (by decide)]
    simp only [wrapperRow, capture_rip, rip]
    exact ⟨by decide, by decide, x, fun e => absurd e (by decide), rfl⟩

end ProvableZdr.Gate.Proof.Boot.W1
