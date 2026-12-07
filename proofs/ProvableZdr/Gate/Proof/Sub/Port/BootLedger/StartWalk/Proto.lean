import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.StartWalk.Edges
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause

/-! # Boot ledger walk: the socket-protocol PCs of `gate_main` (0x400aa2..0x400ac9)

The port loads before the two `boot::connect` CALLs, the CALL into `boot::heartbeat`, the two
result tests (whose exact flag effects establish the `Branch` facts) and the two protocol jumps
(whose exact effects keep the registers and take the fall only when the branch fact fails). -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ProvableZdr.Gate.Proof.Boot.W1
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup Census X86Proofs

/-- Evaluate the PC tests of a row at a literal PC. -/
macro "rowsimp" : tactic => `(tactic| simp only [Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff,
  ite_true, ite_false, and_false, and_true, false_and, true_and, true_implies, false_implies,
  implies_true, Bool.false_eq_true, ↓reduceIte])
macro "rowsimp" " at " h:ident : tactic => `(tactic| simp only [Nat.reduceLT, Nat.reduceLeDiff,
  Nat.reduceEqDiff, ite_true, ite_false, and_false, and_true, false_and, true_and, true_implies,
  false_implies, implies_true, Bool.false_eq_true, ↓reduceIte] at $h:ident)

theorem bootRow_connect {h : List Edge} {s mode ctx} (c : callers h = [0x400aa7, 0x40000a]) :
    bootRow h s mode ctx = connectRow false h s ctx := by
  unfold bootRow; rw [c]; rfl

theorem bootRow_connect2 {h : List Edge} {s mode ctx} (c : callers h = [0x400ac9, 0x40000a]) :
    bootRow h s mode ctx = connectRow true h s ctx := by
  unfold bootRow; rw [c]; rfl

theorem bootRow_heartbeat {h : List Edge} {s mode ctx} (c : callers h = [0x400ab7, 0x40000a]) :
    bootRow h s mode ctx = heartbeatRow h s ctx := by
  unfold bootRow; rw [c]; rfl

theorem lsb_test (x : BitVec 64) : (!((x.setWidth 8 &&& 1#8) == 0#8)) = x.getLsbD 0 := by
  have key : ∀ y : BitVec 8, (!((y &&& 1#8) == 0#8)) = y.getLsbD 0 := by decide
  rw [key]
  simp [BitVec.getLsbD_setWidth]

theorem al_test (x : BitVec 64) :
    (!((x.setWidth 8 &&& x.setWidth 8) == 0#8)) = true ↔ x.toNat % 256 ≠ 0 := by
  rw [BitVec.and_self]
  constructor
  · intro hz e
    have : x.setWidth 8 = 0#8 := BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth]; omega)
    simp [this] at hz
  · intro hz
    have : x.setWidth 8 ≠ 0#8 := fun e => hz (by
      have := congrArg BitVec.toNat e
      simpa [BitVec.toNat_setWidth] using this)
    simpa using this


variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}
  {es : List Event}

/-- 0x400aa2 `mov edi, 0x2328`: the port of the first connect. -/
theorem step_aa2 (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x400aa2)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have atPC : s.RIP = 0x400aa2 := BitVec.eq_of_toNat_eq p
  have mv := moves inv mi active step
  obtain ⟨rr, ⟨_, keep⟩, rip, _⟩ := F400980P0.step400aa2 inv active atPC step
  obtain ⟨holds, _⟩ := F400980P0.row400aa2.step inv.endpoint.refined.machine active atPC step
  have rdi : u.regValue .rdi = (0x2328 : BitVec 32).setWidth 64 := holds.writes
  have x : Stage.fresh.Holds h := level_of_mainRow (l := 1) (by rw [capture_rip, p]; rfl) row
  refine Pid1Positions.of_selected (selected_of_runRow rr active) ?_
  rw [bootRow_main ((callers_keep keep).trans c)]
  have hq : (ThreadContext.capture u).RIP.toNat = 0x400aa7 := by rw [capture_rip, rip]; rfl
  dsimp only [mainRow]; rw [hq]; rowsimp
  refine ⟨mv.stage _ x, ?_⟩
  show (u.regValue .rdi).toNat % 2^32 = 9000
  rw [rdi]; rfl

/-- 0x400aa7: the first `boot::connect` CALL. -/
theorem step_aa7 (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x400aa7)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have atPC : s.RIP = 0x400aa7 := BitVec.eq_of_toNat_eq p
  have mv := moves inv mi active step
  obtain ⟨sel, c', rip⟩ := call_step F400980P0.step400aa7 inv active atPC step
  rw [c] at c'
  have rdi := call_rdi (by decide +kernel) inv active atPC step
  have hp : (ThreadContext.capture s).RIP.toNat = 0x400aa7 := p
  dsimp only [mainRow] at row; rw [hp] at row; rowsimp at row
  refine Pid1Positions.of_selected sel ?_
  rw [bootRow_connect c']
  have hq : (ThreadContext.capture u).RIP.toNat = 0x400510 := by rw [capture_rip, rip]; rfl
  dsimp only [connectRow]; rw [hq]; rowsimp
  refine ⟨mv.stage _ row.1, ?_⟩
  show (u.regValue .rdi).toNat % 2^32 = 9000
  rw [rdi]; exact row.2


/-- 0x400aac `test al, 1`: the `Branch` fact of the jump at 0x400aae. -/
theorem step_aac (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x400aac)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have atPC : s.RIP = 0x400aac := BitVec.eq_of_toNat_eq p
  have mv := moves inv mi active step
  obtain ⟨rr, ⟨_, keep⟩, rip, _⟩ := F400980P0.step400aac inv active atPC step
  obtain ⟨holds, _⟩ := F400980P0.row400aac.step inv.endpoint.refined.machine active atPC step
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (((s.regValue .rax).setWidth 8 &&& 1#8) == 0#8) :=
    holds.flags.2.2.2.1
  have ra : u.regValue .rax = s.regValue .rax := holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  have rd : u.regValue .rdx = s.regValue .rdx := holds.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl
  have hp : (ThreadContext.capture s).RIP.toNat = 0x400aac := p
  dsimp only [mainRow] at row; rw [hp] at row; rowsimp at row
  refine Pid1Positions.of_selected (selected_of_runRow rr active) ?_
  rw [bootRow_main ((callers_keep keep).trans c)]
  have hq : (ThreadContext.capture u).RIP.toNat = 0x400aae := by rw [capture_rip, rip]; rfl
  dsimp only [mainRow]; rw [hq]; rowsimp
  refine ⟨fun lsb => ?_, ?_⟩
  · have hb := mv.heartbeat (row (by rw [capture_get, ← ra, ← capture_get]; exact lsb))
    show HeartbeatAt _ _ _ (u.regValue .rdx).toNat
    rw [rd]; exact hb
  · show condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = true ↔ (u.regValue .rax).getLsbD 0 = true
    rw [condHolds_5, z, lsb_test, ra]

/-- 0x400aae `jne`: the fall to 0x400ab4 sees bit 0 of the connect result clear. -/
theorem step_aae (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x400aae)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have atPC : s.RIP = 0x400aae := BitVec.eq_of_toNat_eq p
  have mv := moves inv mi active step
  obtain ⟨rr, ⟨_, keep⟩, _⟩ := F400980P0.step400aae inv active atPC step
  have sel := selected_of_runRow rr active
  have c' := (callers_keep keep).trans c
  obtain ⟨_, gpr, _, rip⟩ := Sub.MTruncate.jcc32_exec (cc := 5) (d := 0xfffffef2) (T := 0x4009a6)
    (F := 0x400ab4) inv.endpoint.refined.machine active atPC (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) step
  have hp : (ThreadContext.capture s).RIP.toNat = 0x400aae := p
  dsimp only [mainRow] at row; rw [hp] at row; rowsimp at row
  by_cases cond : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  · rw [if_pos cond] at rip
    exact target_plain (l := 0) sel c' rip (by decide) trivial
  · rw [if_neg cond] at rip
    have lsb : ((ThreadContext.capture s).get .rax).getLsbD 0 = false := by
      cases e : ((ThreadContext.capture s).get .rax).getLsbD 0
      · rfl
      · exact absurd (row.2.mpr e) cond
    have hb := mv.heartbeat (row.1 lsb)
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_main c']
    have hq : (ThreadContext.capture u).RIP.toNat = 0x400ab4 := by rw [capture_rip, rip]; rfl
    dsimp only [mainRow]; rw [hq]; rowsimp
    show HeartbeatAt _ _ _ (u.regValue .rdx).toNat
    rw [Sub.MTruncate.reg_of_gpr gpr]; exact hb

/-- 0x400ab4 `mov rdi, rdx`: the heartbeat descriptor moves to the argument register. -/
theorem step_ab4 (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x400ab4)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have atPC : s.RIP = 0x400ab4 := BitVec.eq_of_toNat_eq p
  have mv := moves inv mi active step
  obtain ⟨rr, ⟨_, keep⟩, rip, _⟩ := F400980P0.step400ab4 inv active atPC step
  obtain ⟨holds, _⟩ := F400980P0.row400ab4.step inv.endpoint.refined.machine active atPC step
  have rdi : u.regValue .rdi = s.regValue .rdx := holds.writes
  have hp : (ThreadContext.capture s).RIP.toNat = 0x400ab4 := p
  dsimp only [mainRow] at row; rw [hp] at row; rowsimp at row
  refine Pid1Positions.of_selected (selected_of_runRow rr active) ?_
  rw [bootRow_main ((callers_keep keep).trans c)]
  have hq : (ThreadContext.capture u).RIP.toNat = 0x400ab7 := by rw [capture_rip, rip]; rfl
  dsimp only [mainRow]; rw [hq]; rowsimp
  show HeartbeatAt _ _ _ (u.regValue .rdi).toNat
  rw [rdi]; exact mv.heartbeat row

/-- 0x400ab7: the CALL into `boot::heartbeat`. -/
theorem step_ab7 (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x400ab7)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have atPC : s.RIP = 0x400ab7 := BitVec.eq_of_toNat_eq p
  have mv := moves inv mi active step
  obtain ⟨sel, c', rip⟩ := call_step F400980P0.step400ab7 inv active atPC step
  rw [c] at c'
  have rdi := call_rdi (by decide +kernel) inv active atPC step
  have hp : (ThreadContext.capture s).RIP.toNat = 0x400ab7 := p
  dsimp only [mainRow] at row; rw [hp] at row; rowsimp at row
  refine Pid1Positions.of_selected sel ?_
  rw [bootRow_heartbeat c']
  have hq : (ThreadContext.capture u).RIP.toNat = 0x400560 := by rw [capture_rip, rip]; rfl
  dsimp only [heartbeatRow]; rw [hq]; rowsimp
  show HeartbeatAt _ _ _ (u.regValue .rdi).toNat
  rw [rdi]; exact mv.heartbeat row


/-- 0x400abc `test al, al`: the `Branch` fact of the jump at 0x400abe. -/
theorem step_abc (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x400abc)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have atPC : s.RIP = 0x400abc := BitVec.eq_of_toNat_eq p
  have mv := moves inv mi active step
  obtain ⟨rr, ⟨_, keep⟩, rip, _⟩ := F400980P0.step400abc inv active atPC step
  obtain ⟨holds, _⟩ := F400980P0.row400abc.step inv.endpoint.refined.machine active atPC step
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (((s.regValue .rax).setWidth 8 &&& (s.regValue .rax).setWidth 8) == 0#8) :=
    holds.flags.2.2.2.1
  have ra : u.regValue .rax = s.regValue .rax := holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  have hp : (ThreadContext.capture s).RIP.toNat = 0x400abc := p
  dsimp only [mainRow] at row; rw [hp] at row; rowsimp at row
  refine Pid1Positions.of_selected (selected_of_runRow rr active) ?_
  rw [bootRow_main ((callers_keep keep).trans c)]
  have hq : (ThreadContext.capture u).RIP.toNat = 0x400abe := by rw [capture_rip, rip]; rfl
  dsimp only [mainRow]; rw [hq]; rowsimp
  refine ⟨fun zero => mv.stage _ (row (by rw [capture_get, ← ra, ← capture_get]; exact zero)), ?_⟩
  show condHolds 5 (StatusFlags.ofRFLAGS u.RFLAGS) = true ↔ (u.regValue .rax).toNat % 256 ≠ 0
  rw [condHolds_5, z, al_test, ra]

/-- 0x400abe `jne`: the fall to 0x400ac4 sees a zero heartbeat result. -/
theorem step_abe (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x400abe)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have atPC : s.RIP = 0x400abe := BitVec.eq_of_toNat_eq p
  have mv := moves inv mi active step
  obtain ⟨rr, ⟨_, keep⟩, _⟩ := F400980P0.step400abe inv active atPC step
  have sel := selected_of_runRow rr active
  have c' := (callers_keep keep).trans c
  obtain ⟨_, _, _, rip⟩ := Sub.MTruncate.jcc32_exec (cc := 5) (d := 0xfffffee2) (T := 0x4009a6)
    (F := 0x400ac4) inv.endpoint.refined.machine active atPC (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) step
  have hp : (ThreadContext.capture s).RIP.toNat = 0x400abe := p
  dsimp only [mainRow] at row; rw [hp] at row; rowsimp at row
  by_cases cond : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  · rw [if_pos cond] at rip
    exact target_plain (l := 0) sel c' rip (by decide) trivial
  · rw [if_neg cond] at rip
    have zero : ((ThreadContext.capture s).get .rax).toNat % 256 = 0 :=
      Classical.byContradiction fun nz => cond (row.2.mpr nz)
    have closed := mv.stage _ (row.1 zero)
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_main c']
    have hq : (ThreadContext.capture u).RIP.toNat = 0x400ac4 := by rw [capture_rip, rip]; rfl
    dsimp only [mainRow]; rw [hq]; rowsimp
    exact closed

/-- 0x400ac4 `mov edi, 0x1388`: the port of the second connect. -/
theorem step_ac4 (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x400ac4)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have atPC : s.RIP = 0x400ac4 := BitVec.eq_of_toNat_eq p
  have mv := moves inv mi active step
  obtain ⟨rr, ⟨_, keep⟩, rip, _⟩ := F400980P0.step400ac4 inv active atPC step
  obtain ⟨holds, _⟩ := F400980P0.row400ac4.step inv.endpoint.refined.machine active atPC step
  have rdi : u.regValue .rdi = (0x1388 : BitVec 32).setWidth 64 := holds.writes
  have hp : (ThreadContext.capture s).RIP.toNat = 0x400ac4 := p
  dsimp only [mainRow] at row; rw [hp] at row; rowsimp at row
  refine Pid1Positions.of_selected (selected_of_runRow rr active) ?_
  rw [bootRow_main ((callers_keep keep).trans c)]
  have hq : (ThreadContext.capture u).RIP.toNat = 0x400ac9 := by rw [capture_rip, rip]; rfl
  dsimp only [mainRow]; rw [hq]; rowsimp
  refine ⟨mv.stage _ row, ?_⟩
  show (u.regValue .rdi).toNat % 2^32 = 5000
  rw [rdi]; rfl

/-- 0x400ac9: the second `boot::connect` CALL. -/
theorem step_ac9 (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x400ac9)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have atPC : s.RIP = 0x400ac9 := BitVec.eq_of_toNat_eq p
  have mv := moves inv mi active step
  obtain ⟨sel, c', rip⟩ := call_step F400980P0.step400ac9 inv active atPC step
  rw [c] at c'
  have rdi := call_rdi (by decide +kernel) inv active atPC step
  have hp : (ThreadContext.capture s).RIP.toNat = 0x400ac9 := p
  dsimp only [mainRow] at row; rw [hp] at row; rowsimp at row
  refine Pid1Positions.of_selected sel ?_
  rw [bootRow_connect2 c']
  have hq : (ThreadContext.capture u).RIP.toNat = 0x400510 := by rw [capture_rip, rip]; rfl
  dsimp only [connectRow]; rw [hq]; rowsimp
  refine ⟨mv.stage _ row.1, ?_⟩
  show (u.regValue .rdi).toNat % 2^32 = 5000
  rw [rdi]; exact row.2

end ProvableZdr.Gate.Proof.Boot.W1
