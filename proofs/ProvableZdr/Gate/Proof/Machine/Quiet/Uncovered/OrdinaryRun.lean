import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.CertifiedRun
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.RunPause
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.PhaseStack
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.RunReadyRows
import ProvableZdr.Gate.Proof.Machine.Quiet.RestSwitchFetch
import ProvableZdr.Gate.Proof.Machine.Quiet.RestReturnControl
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Assemble

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem dispatch_after {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.run i) = .next u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : ReleasePC.reached u.RIP.toNat = true)
    (exceptions : dispatcherCut u.RIP.toNat → Control.DispatcherFrame u) : Control.DispatcherFrame u := by
  by_cases special : dispatcherCut u.RIP.toNat
  · exact exceptions special
  have ctx := Control.activeContext on.1 on.2
  constructor
  · intro c found range
    cases Option.some.inj (ctx.symm.trans found)
    exact phase_stack_after inv src step on pc range
  · intro c found band
    cases Option.some.inj (ctx.symm.trans found)
    rcases band with clock | equal
    · exact (special (.inl clock)).elim
    · exact (special (.inr (by change u.RIP = _ at equal; rw [equal]; decide))).elim
  · exact fun _ _ _ _ _ a lo hi => (cut inv.endpoint.memory).lowPagesClear a lo hi
  all_goals intro c found equal
  all_goals cases Option.some.inj (ctx.symm.trans found)
  all_goals apply False.elim (special (.inr ?_))
  all_goals change u.RIP = _ at equal
  all_goals rw [equal]; decide

private theorem clean_returns : ∀ n ∈ ordinaryRets, n ∉ ReleasePC.repeatString ∧
    n ∉ ReleasePC.stos ∧ ¬ dispatcherCut n := by
  unfold dispatcherCut
  decide +kernel

/-- Ordinary run successors already have the architectural, stack and memory fields. The remaining
instruction-specific evidence is the framed operand guard, the active STOS, and the
dispatcher values at the clock and four call-preparation cuts (`Guard.run_after`). Measured
wrapper RETs supply all three directly from the target return stack. -/
theorem ordinary_run_machine {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (on : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) (cut : CutArrival h s (.run i) u es w)
    (ordinary : s.RIP ∉ CallSetup.syscallPCs) (off : s.RIP ≠ 0x4000a7)
    (notCall : ¬ ∃ row ∈ ReleasePC.cryptoCalls, row.1 = s.RIP.toNat) :
    Control.MachineControl (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨_,ran,post⟩ := Ready.gate inv.endpoint.refined.machine on gate i
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  rcases Census.pid1_run_row_or_syscall inv on step with row | ⟨_,_,_,_,issued⟩
  case inr => exact (ordinary issued.site).elim
  have after : Control.selected u := ⟨row.current.trans on.1,row.task ▸ on.2⟩
  obtain ⟨mid,repeatPC⟩ := post after
  obtain ⟨layout,anon⟩ := parent_run_layout inv src target on.1 step
  obtain ⟨pages,disjoint⟩ := return_pages inv src target step
  have finish (g : Control.GateInstruction u)
      (wipe : u.RIP.toNat ∈ ReleasePC.stos → ∃ start count byte,
        Control.StosProgress (h ++ [⟨s,.run i,u,[]⟩]) u (Machine.ThreadContext.capture u) start count byte)
      (dispatch : dispatcherCut u.RIP.toNat → Control.DispatcherFrame u) :
      Control.MachineControl (h ++ [⟨s,.run i,u,[]⟩]) u := by
    have scrub := parent_run_scrub inv src on gate after step cut ordinary off wipe
    exact Successor.machine_of_layout layout scrub
      (dispatch_after inv src step cut after (Census.gate_reached_of_gateInstruction g) dispatch)
      ⟨anon,fun sp row a m pb mapped _ back => disjoint sp row a m pb mapped back⟩
      pages (fun _ => (processor_after inv src step).2) (fun _ => .inl g)
  by_cases ret : u.RIP.toNat ∈ ordinaryRets
  · obtain ⟨single,stos,dispatch⟩ := clean_returns _ ret
    have clear : u.Repeat_String_Operation = false := by
      cases flag : u.Repeat_String_Operation
      · rfl
      · exact (single (repeatPC flag)).elim
    exact finish (ordinary_ret_instruction target after ret (mid.of_inputs.ready clear))
      (fun h => (stos h).elim) (fun h => (dispatch h).elim)
  · obtain ⟨operands,wipes,dispatch⟩ :=
      Guard.run_after ⟨inv,src,target,on,gate,step,cut,ordinary,off,notCall⟩
    exact finish ⟨operands,fun _ => mid.of_inputs,fun yes =>
      ⟨repeatPC yes,repeat_of_image layout after (repeatPC yes)⟩⟩ wipes dispatch

end ProvableZdr.Gate.Proof.QuietRest.Uncovered
