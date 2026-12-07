import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Machine.Extra.DupChannels
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkCopyAt

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack CallSetup Pid1FdSources Pid1OpenSites Kept

/-- At the pending fork the parent still holds the writer word installed by the third pipe2. -/
theorem statusWord_at_fork {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 57) :
    taskBytes s pid1 0x451094 (leBytes 4 7) := by
  have agree : SourceAgreement := fun before facts => Pid1Table.ledgerAgrees_of_history before facts.prefixMachine
  have bss : BssFdStepSrc := Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have load : AtInputLoad ParentEnds := by
    intro h s w inv src on pc
    obtain ⟨⟨_,fd⟩,«ends»⟩ := ends_at_input_close_load_of_agreement agree bss inv src on pc
    exact ⟨«ends»,fd⟩
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have ret := (src.extra.pendingFork _ _ found phase number).2.1
  have ip : (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x400214 := by
    change (call.entry.returnPoint.rip - 2).toNat = _
    have rip : call.entry.returnPoint.rip = 0x400216 := BitVec.eq_of_toNat_eq ret
    rw [rip]; rfl
  have keeps : SurvivesInputClose ParentEnds := by
    intro g h t s «ends» words table
    exact (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.parentEnds_survive) «ends» words table
  have «ends» := claim_in_fork_wrapper bss (claim := ParentEnds) (fun old => old.transport)
    (fun before facts => after_input_close_of_agreement agree bss keeps load before facts)
    inv src (here_pending call) (by omega) (by omega)
  exact ends.writer.word

/-- The single byte at the fork identifies the saved status fd of any recorded birth. -/
theorem statusFd_at_birth {pre f tid p w} (inv : Invariant installed pre f.before w)
    (src : SourceFacts pre f.before) (birth : Birth pre f tid p)
    (step : Engine.step P f.before f.decision = .next f.after f.events) : p.statusFd = 7 := by
  have small := (birth.statusFd_bounds inv src.machine step).2
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,_,number,_⟩ := birth.2.2.2.1
  have writer := statusWord_at_fork inv src call number
  have above := birth.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,word,_⟩ := birth
  rcases fork_observation_origin seen rfl rfl with ⟨ans,d,_⟩ | ⟨_,t,en,wait,_,found,blocked,_⟩
  · rcases f with ⟨s,d',u,es⟩
    change d' = .reply ans at d
    subst d'
    have copy := KernelFrame.fork_child_bss_byte_of_mapping inv src.machine src.extra.prefixRest.bssValid
      step seen above 0x451094 (by decide)
    have child := word 0 (by simp [leBytes])
    have parent := writer 0 (by decide)
    have eq : UInt8.ofNat p.statusFd = 7 := by
      simpa [leBytes] using Option.some.inj (child.symm.trans (copy.trans parent))
    have values := congrArg UInt8.toNat eq
    simpa [UInt8.toNat_ofNat,Nat.mod_eq_of_lt (show p.statusFd < 256 by omega)] using values
  · obtain ⟨_,atTask,phase⟩ := pendingSyscall_lookup call
    cases Option.some.inj (atTask.symm.trans found)
    rw [phase] at blocked
    contradiction

end ProvableZdr.Gate.Proof.Sub.ChildSetup
