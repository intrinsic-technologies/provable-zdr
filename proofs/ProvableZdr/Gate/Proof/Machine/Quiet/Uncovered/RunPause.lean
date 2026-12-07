import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.RunScrub
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Proof.Machine.TransferCoverage
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Contracts.Cleanup.PauseEntry
import ProvableZdr.Gate.Contracts.CallSetup.ReverseCensus

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

private theorem pause_predecessors : ∀ n ∈ ReleasePC.pauseLoop,
    0x400000 < n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets ∧
    (∀ p ∈ (previousStart n).toList, p = 0x4000a7 ∨ p ∈ ReleasePC.pauseLoop) ∧
    (∀ p ∈ gateDirectSources n, ReleasePC.reached p = true → p ∈ ReleasePC.pauseLoop) := by
  decide +kernel

private theorem frame_off_pause {h f} (mem : f ∈ callStack h) :
    f.continuation.toNat ∉ ReleasePC.pauseLoop := by
  obtain ⟨_,_,_,_,_,size⟩ := callStack_origin mem
  obtain ⟨row,listed,pc,len⟩ := gateCallSite_of_length size
  let addr (r : GateCallSite) := (BitVec.add r.pc (BitVec.ofNat 64 r.form.length)).toNat
  have checked : (gateCallSites.map addr).all (fun n => decide (n ∉ ReleasePC.pauseLoop)) := by
    decide +kernel
  have ok := List.all_eq_true.mp checked _ (List.mem_map_of_mem (f := addr) listed)
  simpa only [CallFrame.continuation,pc,←len,addr] using (of_decide_eq_true ok)

private theorem arrived_pause {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (gate : Control.GateInstruction s) (after : Control.selected u)
    (step : Engine.step P s (.run i) = .next u es) (off : s.RIP ≠ 0x4000a7)
    (ordinary : s.RIP ∉ syscallPCs) (paused : Control.AtPause u) : Control.AtPause s := by
  obtain ⟨c,found,atPC⟩ := paused
  cases Option.some.inj ((Control.activeContext after.1 after.2).symm.trans found)
  change u.RIP.toNat ∈ ReleasePC.pauseLoop at atPC
  have reached := Census.gate_reached_of_gateInstruction gate
  have noLive : ¬ Control.LiveCrypto h s := fun live =>
    Bool.noConfusion ((Census.LiveCryptoDF.liveCrypto_step_core inv live on step).2.2.2.2.1.symm.trans reached)
  obtain ⟨lo,hi,single,directOnly,adjacent,jumps⟩ := pause_predecessors _ atPC
  have bounds := Census.switch_bound_of_prior_local Receive.pid1VisibleKept_closed src.prefixMachine
    src.extra.transfers inv on
  refine ⟨_,Control.activeContext on.1 on.2,?_⟩
  change s.RIP.toNat ∈ ReleasePC.pauseLoop
  cases Census.strict_run_census_at inv on step bounds with
  | syscall _ _ _ _ issued => exact (ordinary issued.site).elim
  | ordinary _ next =>
    rcases next with live | (prev | ⟨low,high,encoded⟩ | rpt | target) | ⟨low,high,opcode⟩
    · exact (noLive live).elim
    · exact (adjacent _ (by simp [prev])).resolve_left (fun eq => off (BitVec.eq_of_toNat_eq eq))
    · exact jumps _ (relative_source_listed low high (Nat.le_of_lt lo) hi encoded) reached
    · exact (single rpt).elim
    · exact (directOnly target).elim
    · obtain ⟨history,_,saved,aligned⟩ := src.machine.pid1Stack.frames
      obtain ⟨frame,tail,frames,top⟩ := aligned on low high opcode
      have member : frame ∈ callStack history := frames ▸ List.mem_cons_self
      have ip := (gate_ret_step inv.endpoint.refined.machine on low high opcode step).1.trans
        ((saved frame member).stackTop_eq on top)
      exact (frame_off_pause member (ip ▸ atPC)).elim

private theorem pause_external {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (ord : s.RIP ∉ syscallPCs) (loop : s.RIP.toNat ∈ ReleasePC.pauseLoop) : u.external = s.external := by
  simp only [ReleasePC.pauseLoop,List.mem_cons,List.not_mem_nil,or_false] at loop
  rcases loop with p | p | p
  · obtain ⟨_,ran,_,_,ext,_⟩ := Cleanup.pause_number_step inv on (BitVec.eq_of_toNat_eq p) i
    cases (Step.Result.next.inj (step.symm.trans ran)).1
    exact ext
  · have pc : s.RIP = 0x4000ae := BitVec.eq_of_toNat_eq p
    exact (ord (by rw [pc]; decide)).elim
  · have pc : s.RIP = 0x4000b0 := BitVec.eq_of_toNat_eq p
    exact ((JumpForm.jmp8 0xf7).step inv.endpoint.refined.machine on (pc ▸ (by decide)) (pc ▸ (by decide))
      (pc ▸ (by decide +kernel)) step).1

/-- A gate run only needs new wipe evidence at an actual STOS. The incoming edge into a pause is
either the terminal STOS or a pause-loop edge. Once the pause appears, ordinary instructions
in that loop preserve the backing store. The machine cut supplies the pause guard. -/
theorem parent_run_scrub {h s w i u} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (gate : Control.GateInstruction s) (after : Control.selected u)
    (step : Engine.step P s (.run i) = .next u []) (cut : CutArrival h s (.run i) u [] w)
    (ordinary : s.RIP ∉ syscallPCs) (off : s.RIP ≠ 0x4000a7)
    (wipe : u.RIP.toNat ∈ ReleasePC.stos → ∃ start count byte,
      Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u (Machine.ThreadContext.capture u) start count byte) :
    Control.ScrubProgress (h ++ [⟨s,.run i,u,[]⟩]) u := by
  apply Successor.scrub_run_since inv.endpoint.refined.machine.scrub on.1
  · intro c found atStos
    cases Option.some.inj ((Control.activeContext after.1 after.2).symm.trans found)
    exact wipe atStos
  · exact fun paused => .inl (arrived_pause inv src on gate after step off ordinary paused)
  · intro seen filled
    have frozen : Absorbed s := seen.elim Absorbed.of_atPause (pause_absorbed src.prefixMachine inv)
    have ext := pause_external inv on step ordinary (frozen.live on)
    simpa only [Control.filled,Control.gateByte,ext] using filled
  · intro test
    apply (cut inv.endpoint.memory).terminalPause
    rcases test with ⟨c,found,pc | atLoop⟩ | ⟨task,entry,row,ph,num⟩
    · exact .inl ⟨c,found,List.mem_cons.mpr (.inl (congrArg BitVec.toNat pc))⟩
    · exact .inl ⟨c,found,List.mem_cons_of_mem _ atLoop⟩
    · have user := after.2
      rcases ph with ph | ph <;> simp [row,ph,Task.Phase.isUser] at user

end ProvableZdr.Gate.Proof.QuietRest.Uncovered
