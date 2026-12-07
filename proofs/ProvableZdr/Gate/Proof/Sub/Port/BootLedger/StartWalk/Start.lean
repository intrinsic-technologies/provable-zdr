import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.StartWalk.Edges
import ProvableZdr.Gate.Proof.Sub.Kept.InCall

/-! # Boot ledger walk: `_start`, the failure RET and the fall into the first framed read -/

set_option linter.deprecated false

namespace ProvableZdr.Gate.Proof.Boot.W1
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup Census

/-- PID 1 is not inside a crypto call while no frame is live. -/
theorem gate_of_empty {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (c : callers h = []) : Control.GateInstruction s := by
  rcases inv.endpoint.refined.machine.control active with gate | liveC
  · exact gate
  · obtain ⟨_, e, _, _, _, _, _, cs, _⟩ := Sub.Kept.liveCrypto_window inv liveC
    simp [callers, cs] at c

set_option maxRecDepth 100000 in
theorem start_reached : ∀ n < 0x10, ReleasePC.reached (0x400000 + n) = true →
    n = 0 ∨ n = 3 ∨ n = 0xa ∨ n = 0xf := by
  decide +kernel

/-- A step at a `_start` row. -/
theorem start_step {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (enterU : enterSite u = none) (c : callers h = [])
    (row : entryRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have mv := moves inv mi active step
  have reached := Census.gate_reached_of_gateInstruction (gate_of_empty inv active c)
  have lo := (LiveCryptoDF.reached_bounds reached).1
  dsimp only [entryRow] at row
  have hpc : (ThreadContext.capture s).RIP.toNat = s.RIP.toNat := rfl
  have hi : s.RIP.toNat ≤ 0x40000f := by
    by_cases a : (ThreadContext.capture s).RIP.toNat ≤ 0x40000a
    · omega
    · rw [if_neg a] at row; omega
  obtain ⟨n, hn⟩ : ∃ n, s.RIP.toNat = 0x400000 + n := ⟨s.RIP.toNat - 0x400000, by omega⟩
  rw [hn] at reached
  rcases start_reached n (by omega) reached with rfl | rfl | rfl | rfl
  · have atPC : s.RIP = 0x400000 := BitVec.eq_of_toNat_eq hn
    rw [if_pos (show (ThreadContext.capture s).RIP.toNat ≤ 0x40000a by omega)] at row
    obtain ⟨rr, ⟨_, keep⟩, rip, _⟩ := F400000.step400000 inv active atPC step
    refine Pid1Positions.of_selected (selected_of_runRow rr active) ?_
    rw [bootRow_entry ((callers_keep keep).trans c)]
    dsimp only [entryRow]
    rw [if_pos (show (ThreadContext.capture u).RIP.toNat ≤ 0x40000a by rw [capture_rip, rip]; decide)]
    exact ⟨mv.stage _ row.1, mv.marker row.2⟩
  · have atPC : s.RIP = 0x400003 := BitVec.eq_of_toNat_eq hn
    rw [if_pos (show (ThreadContext.capture s).RIP.toNat ≤ 0x40000a by omega)] at row
    obtain ⟨rr, ⟨_, keep⟩, rip, _⟩ := F400000.step400003 inv active atPC step
    refine Pid1Positions.of_selected (selected_of_runRow rr active) ?_
    rw [bootRow_entry ((callers_keep keep).trans c)]
    dsimp only [entryRow]
    rw [if_pos (show (ThreadContext.capture u).RIP.toNat ≤ 0x40000a by rw [capture_rip, rip]; decide)]
    exact ⟨mv.stage _ row.1, mv.marker row.2⟩
  · have atPC : s.RIP = 0x40000a := BitVec.eq_of_toNat_eq hn
    rw [if_pos (show (ThreadContext.capture s).RIP.toNat ≤ 0x40000a by omega)] at row
    obtain ⟨sel, c', rip⟩ := call_step F400000.step40000a inv active atPC step
    rw [c] at c'
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_main c']
    exact mainRow_of_level (l := 2) (by rw [capture_rip, rip]; rfl)
      ⟨mv.stage _ row.1, mv.marker row.2⟩
  · have atPC : s.RIP = 0x40000f := BitVec.eq_of_toNat_eq hn
    obtain ⟨rr, -, npH⟩ := F400000.step40000f inv active atPC step
    obtain ⟨_, _, _, _, dest⟩ := npH
    rcases dest with d | ⟨_, d, _⟩
    · exact (exit_false (selected_of_runRow rr active) enterU (.inl (by rw [d]; rfl))).elim
    · cases d

/-- The fall from 0x400b56 into the first framed read enters a site. -/
theorem tail_step {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (enterU : enterSite u = none) (p : s.RIP.toNat = 0x400b56) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  obtain ⟨rr, -, npH⟩ := F400980P0.step400b56 inv active (BitVec.eq_of_toNat_eq p) step
  exact (exit_false (selected_of_runRow rr active) enterU (.inr (by rw [npH.1]; rfl))).elim

/-- The failure RET of `gate_main` returns to 0x40000f in `_start`. -/
theorem ret_step {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat = 0x4009b4) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  obtain ⟨rr, ⟨_, pop⟩, ⟨⟨lo, hi, op⟩, rip⟩⟩ :=
    F400980P0.step4009b4 inv active (BitVec.eq_of_toNat_eq p) step
  obtain ⟨f, tail, cs, rsp⟩ := Sub.Pid1Stack.retAligned parts.stack.toSS inv active lo hi op
  have mem : f ∈ callStack h := by rw [cs]; exact List.mem_cons_self
  have top := (parts.liveFrames f mem).stackTop_eq active rsp
  have hc : callers h = f.edge.before.RIP.toNat :: tail.map fun g => g.edge.before.RIP.toNat := by
    simp [callers, cs]
  rw [c] at hc
  have pcF : f.edge.before.RIP.toNat = 0x40000a := (List.cons.inj hc).1.symm
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin mem
  rw [pcF] at len
  have len5 : f.length = 5 := by
    have : gateCallLength 0x40000a = some 5 := by decide +kernel
    exact Option.some.inj (len.symm.trans this)
  have cont : f.continuation = 0x40000f := by
    unfold CallFrame.continuation
    have hrip : f.edge.before.RIP = 0x40000a := BitVec.eq_of_toNat_eq pcF
    rw [len5, hrip]
    rfl
  have c' : callers (h ++ [⟨s, .run i, u, es⟩]) = [] := by rw [callers_pop pop, c]; rfl
  refine Pid1Positions.of_selected (selected_of_runRow rr active) ?_
  rw [bootRow_entry c']
  have r : (ThreadContext.capture u).RIP.toNat = 0x40000f := by rw [capture_rip, rip, top, cont]; rfl
  dsimp only [entryRow]
  rw [if_neg (by rw [r]; decide)]
  exact r

end ProvableZdr.Gate.Proof.Boot.W1
