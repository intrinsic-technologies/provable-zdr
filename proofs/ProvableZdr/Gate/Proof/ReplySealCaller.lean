import ProvableZdr.Gate.Proof.SealTraceIncoming
import ProvableZdr.Gate.Proof.PhaseCallerFrames

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup

private def replySealPath : InstructionPath :=
  ⟨fun j => ([0x403af3,0x406580,0x406584,0x406587,0x40658c,0x406590,0x406593,
    0x406595,0x406599,0x40659c,0x40659f] : List (BitVec 64)).getD j 0,10⟩

private def replyAdjacent (j : Fin 10) : Nat :=
  if j.val = 0 then 0x406579 else (replySealPath.pc j.val).toNat

set_option maxRecDepth 8192 in
private theorem reply_seal_incoming (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv) :
    NoExceptionalIncoming replySealPath := by
  apply seal_trace_incoming coverage machine replySealPath replyAdjacent (by unfold SealTraceRows; decide +kernel)
  intro j h s w i u es inv sel prev step reached
  by_cases entry : j.val = 0
  · have wrong : s.RIP = 0x406579 := BitVec.toNat_inj.mp (by simpa [replyAdjacent,entry] using prev)
    obtain ⟨_,_,active,dest,_⟩ := Receive.direct_call_exec (dest := 0x405e1f) inv.endpoint.refined.machine sel
      (by rw [wrong]; decide +kernel) (by rw [wrong]; decide +kernel) step
    obtain ⟨ctx,view,ip⟩ := reached
    cases Option.some.inj ((Control.activeContext active.1 active.2).symm.trans view)
    have atTarget : u.RIP = 0x406580 := ip.trans (by rw [entry]; rfl)
    rw [dest] at atTarget
    contradiction
  · exact BitVec.toNat_inj.mp (by simpa [replyAdjacent,entry] using prev)

/-- At REP's AES call, the live top frame is the measured call from gate_phase.
Below it the dispatcher stack is exactly the one present at that call. -/
theorem reply_aes_dispatcher_frame (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40659f) :
    ∃ pre call rest v, h = pre ++ call :: rest ∧ Invariant installed pre call.before v ∧
      parentInstruction call = some 0x403af3 ∧
      (callStack h).map (fun f => f.continuation.toNat) =
        0x403af8 :: (callStack pre).map (fun f => f.continuation.toNat) := by
  have away : ∀ j : Fin 10, replySealPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  obtain ⟨past,body,split,trace,_⟩ := NoExceptionalIncoming.visible_history (p := replySealPath)
    (reply_seal_incoming coverage machine) inv (fun n lt => away ⟨n,lt⟩) (k := 10) (by decide)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  let later := ([0x406580,0x406584,0x406587,0x40658c,0x406590,0x406593,0x406595,0x406599,0x40659c] : List (BitVec 64))
  have measured : body.filterMap parentInstruction = 0x403af3 :: later := trace
  obtain ⟨idle,c,tail,seg,silent,first,after⟩ := List.filterMap_eq_cons_iff.mp measured
  have cut : h = (past ++ idle) ++ c :: tail := by rw [split,seg,List.append_assoc]
  have full := cut ▸ inv
  obtain ⟨v,archive⟩ := full.prefix (past ++ idle).length c (by simp)
  refine ⟨past ++ idle,c,tail,v,cut,?_,first,?_⟩
  · simpa only [List.take_append_of_le_length (Nat.le_refl _),List.take_length] using archive
  · rw [cut]
    apply direct_trace_caller_frames 0x403af3 later full
    · simp [first,after]
    · decide +kernel
    · decide +kernel
    · exact List.all_eq_true.mp (by decide +kernel)

end ProvableZdr.Gate.Proof
