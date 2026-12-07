import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepModel
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeTeardown
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow

/-! # The two occupied boot slots and all free higher slots at launch -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Sub.Kept Sub.Pid1OpenSites PipeSlots

theorem room_at_rep_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x400eb5) : Room 2 (pid1FdLedger h) := by
  have act := activated_on_arm inv src (here_capture on)
    ⟨⟨0x400e7a,0x401146,[]⟩,by decide,
      by change 0x400e7a ≤ s.RIP.toNat; omega,by change s.RIP.toNat ≤ 0x401146; omega,List.nil_prefix⟩
  obtain ⟨zero,one⟩ := activated_held_of_agreement agree bss inv src act
  have agrees := agree inv src
  have noPipe (n : Nat) := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.noPipe_state) agrees (PipeLifetime.noPipe_at_rep_of_agreement agree bss inv src on pc n)
  have empty {n} (slot : Pid1PipeSlot s n) : pid1FdLedger h n = none := by
    rcases slot with free | ⟨f,got,p,pipe⟩
    · exact ledgerNone_of_descriptor agrees (Option.isNone_iff_eq_none.mp free)
    · exact (noPipe n f p ((kernelDescriptorFile?_eq ..).trans got) pipe).elim
  obtain ⟨_,_,model,s3,s4,s5,s6,s7,high⟩ := src.machine.fds.1
  refine ⟨zero,one,fun n lo => ?_⟩
  by_cases upper : 8 ≤ n
  · exact ledgerNone_of_descriptor agrees (high n upper)
  by_cases two : n = 2
  · subst n
    cases slot : pid1FdLedger h 2 with
    | none => rfl
    | some f =>
      obtain ⟨g,found,_,kept⟩ := agrees.held 2 f slot
      rcases model with free | ⟨g',hit,target | ⟨p,pipe⟩⟩
      · simp [found] at free
      · cases Option.some.inj (hit.symm.trans found)
        have ledgerModel := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelSlotHistory
          ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.old_model) kept target
        exact (RepPhase.no_model_at_rep_of_agreement agree spill inv src on pc ⟨f,slot,ledgerModel⟩).elim
      · exact (noPipe 2 g' p ((kernelDescriptorFile?_eq ..).trans hit) pipe).elim
  · have remaining : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases remaining with rfl | rfl | rfl | rfl | rfl <;> apply empty <;> assumption

theorem launchEntryRoom_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) (spill : SlotCalls.OutputSpill) :
    LaunchEntryRoom := by
  intro h s w inv src on pc
  obtain ⟨_,_,_,prior,old,active,rip,ledger⟩ := launch_ledger_at_header inv src on pc
  exact ledger ▸ room_at_rep_of_agreement agree bss spill prior old active rip

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
