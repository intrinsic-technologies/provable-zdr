import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.ForkEndSource.Close

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov Pid1Prov
open Sub.Kept Pid1FdSources Pid1OpenSites

private theorem closeChain {h s w f} (inv : Invariant installed h s w)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40340e) :
    [0x403409] <+: callSites h := by
  obtain ⟨tail, stack⟩ := List.head?_eq_some_iff.mp head
  have member : f ∈ callStack h := stack ▸ List.mem_cons_self
  obtain ⟨t, _, flow⟩ := frame_flow inv member
  obtain ⟨_, _, _, addr⟩ := frame_fn inv member
  rw [cont] at addr
  have returns : successors.all (fun row => match row.2 with
    | .call _ ret => ret != 0x40340e || row.1 == 0x403409
    | _ => true) = true := by decide +kernel
  have site := List.all_eq_true.mp returns _ flow
  simp only [← addr] at site
  have pc : f.edge.before.RIP.toNat = 0x403409 := beq_iff_eq.mp site
  rw [callSites, stack, List.map_cons, pc]
  exact List.prefix_append _ _


/-- The input writer's saved argument is the descriptor installed in BSS word 0x451084. -/
theorem inputClose_number {h s w f input fd} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40340e)
    (pending : Launch.PendingPipeClose input fd s) : fd = 3 := by
  have agree : SourceAgreement := fun before facts => Pid1Table.ledgerAgrees_of_history before facts.prefixMachine
  have bss : BssFdStepSrc := Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have load : InputCloseMaterial := fun before facts on pc =>
    (ends_at_input_close_load_of_agreement agree bss before facts on pc).1
  obtain ⟨call,_,_,arg,rip,_⟩ := pending.call
  have ip : (savedIssueContext call.entry).RIP.toNat = 0x400232 := by
    change (call.entry.returnPoint.rip - 2).toNat = _
    rw [rip]; rfl
  obtain ⟨_,reg⟩ := material_at_input_close_of_load bss load inv src (here_pending call)
    ip (closeChain inv head cont)
  change (Engine.syscallArguments call.entry.context).arg1 = 3 at reg
  rw [arg] at reg
  have bound := pending.fd0Lt
  have eq := congrArg BitVec.toNat reg
  change fd % 2^64 = 3 at eq
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show fd < 2^64 by omega)] using eq

end ProvableZdr.Gate.Proof.Sub.ChildSetup
