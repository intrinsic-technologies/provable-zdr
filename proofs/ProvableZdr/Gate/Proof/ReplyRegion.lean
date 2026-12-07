import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser X86 X86Proofs Census CallSetup

/-- The dispatcher instruction intervals that can reach the REP seal CALL
before returning. The cold read and cleanup blocks rejoin its main body. -/
def inReplyRegion (pc : BitVec 64) : Bool :=
  let n := pc.toNat
  (0x402bdf ≤ n && n ≤ 0x402d1b) || (0x4032c7 ≤ n && n ≤ 0x403415) ||
    (0x4036a8 ≤ n && n ≤ 0x40398b) || (0x403a61 ≤ n && n ≤ 0x403af3) ||
    (0x405734 ≤ n && n ≤ 0x4057ce) || (0x405cea ≤ n && n ≤ 0x405d3c) ||
    (0x405d48 ≤ n && n ≤ 0x405d86)

private def nextTargets (pc : BitVec 64) : NextPC → List (BitVec 64)
  | .fall p | .callDirect p | .callIndirect p => [p]
  | .rep p => [pc,p]
  | .branch p other => p :: other.toList
  | .switch j => (List.range j.count).map (fun k => rodataTarget (j.offset + 8*k))
  | .ret => []

private def ingressOK (src dst : BitVec 64) : Bool :=
  !inReplyRegion dst || (gateKeepsFrames src.toNat &&
    (inReplyRegion src || (src == 0x4012b3 && dst == 0x402bdf)))

private def rowOK (row : BitVec 64 × StepKind) : Bool :=
  match row.2 with
  | .sys => true
  | .ord se .ret => se == .retPop
  | .ord _ np => (nextTargets row.1 np).all (ingressOK row.1)

set_option maxRecDepth 65536 in
private theorem reply_region_rows : All.allEntries.all rowOK = true := by decide +kernel

private theorem nextTargets_mem {pc : BitVec 64} {np : NextPC}
    {h s w u} (bound : Census.SwitchAt h s) (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (holds : np.Holds s u) (nonret : np ≠ .ret) : u.RIP ∈ nextTargets pc np := by
  cases np with
  | fall p | callDirect p | callIndirect p => exact List.mem_singleton.mpr holds.1
  | rep p =>
    rcases holds.2.2.2 with again | done
    · exact List.mem_cons.mpr (.inl (again.trans ip))
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr done)
  | branch p other =>
    rcases holds.2.2.2.2 with dest | ⟨f,eq,dest,_⟩
    · exact List.mem_cons.mpr (.inl dest)
    · rw [eq]; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr dest)
  | switch j =>
    have lt := bound inv sel j holds.1
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr lt,(holds.2 lt).1.symm⟩
  | ret => exact (nonret rfl).elim

/-- `reply_region_arrival` with the jump-table bounds at its own state only. -/
theorem reply_region_arrival_at {h s w i u es p} (bound : Census.SwitchAt h s)
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (atP : parentAt u p) (zone : inReplyRegion p = true) :
    (stackChange ⟨s,.run i,u,es⟩ = .keep ∧
      (inReplyRegion s.RIP = true ∨ (s.RIP = 0x4012b3 ∧ p = 0x402bdf))) ∨
    (Pid1Phase.RetSuccessor s ∧ stackChange ⟨s,.run i,u,es⟩ = .pop) := by
  rcases inv.endpoint.refined.machine.control sel with gate | live
  · obtain ⟨kind,mem,cert⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
    have ok := List.all_eq_true.mp reply_region_rows _ mem
    have exec := cert inv sel rfl step
    cases kind with
    | sys =>
      obtain ⟨task,entry,found,phase,_⟩ := exec
      obtain ⟨ctx,seen,_⟩ := atP
      simp [Control.scrubContext,found,phase,bind,Option.bind] at seen
    | ord se np =>
      obtain ⟨row,frame,flow⟩ := exec
      have on : Control.selected u := ⟨row.current.trans sel.1,row.task ▸ sel.2⟩
      obtain ⟨ctx,seen,ip⟩ := atP
      cases Option.some.inj ((Control.activeContext on.1 on.2).symm.trans seen)
      change u.RIP = p at ip
      by_cases ret : np = .ret
      · subst np
        have pop : se = .retPop := beq_iff_eq.mp (show (se == .retPop) = true from ok)
        subst se
        exact .inr ⟨flow.1,frame.2⟩
      · have allowed : (nextTargets s.RIP np).all (ingressOK s.RIP) = true := by
          cases np <;> first | exact ok | exact (ret rfl).elim
        have checked := List.all_eq_true.mp allowed _ (ip ▸ nextTargets_mem bound inv sel rfl flow ret)
        simp only [ingressOK,zone,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at checked
        exact .inl ⟨stackChange_of_keepPC (e := ⟨s,.run i,u,es⟩) checked.1,checked.2⟩
  · have limits : 0x400000 ≤ p.toNat ∧ p.toNat < 0x407000 := by
      simp only [inReplyRegion,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at zone
      omega
    rcases live_gate_arrival live step atP limits.1 limits.2 with ⟨quiet,_⟩ | ⟨_,_,_,_,_,prior⟩
    · simp [parentInstruction,sel.1,sel.2] at quiet
    · have outside : ReleasePC.cryptoCalls.all (fun r => !inReplyRegion (BitVec.ofNat 64 r.2.2)) = true := by
        decide +kernel
      have no := List.all_eq_true.mp outside _ prior.call
      simp [zone] at no

/-- The only non-return entrance from outside the REP dispatcher blocks is
the measured opcode branch. Every non-return step landing there preserves frames. -/
theorem reply_region_arrival (bounds : SwitchBounds) {h s w i u es p}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (atP : parentAt u p) (zone : inReplyRegion p = true) :
    (stackChange ⟨s,.run i,u,es⟩ = .keep ∧
      (inReplyRegion s.RIP = true ∨ (s.RIP = 0x4012b3 ∧ p = 0x402bdf))) ∨
    (Pid1Phase.RetSuccessor s ∧ stackChange ⟨s,.run i,u,es⟩ = .pop) :=
  reply_region_arrival_at (fun inv' sel' => bounds inv' sel') inv sel step atP zone

end ProvableZdr.Gate.Proof
