import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseLoads

/-! # The descriptor released by a measured session close -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Sub.Kept Sub.Pid1OpenSites
open X86 X86Proofs CallSetup Census

/-- The close operand is free after the reply, including the EBADF case. -/
theorem close_consumed_of_agreement (agree : SourceAgreement) {h s w answers u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 3) :
    pid1FdLedger (h ++ [⟨s,.reply answers,u,es⟩])
      ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = none := by
  obtain ⟨_,_,_,_,⟨_,free,keep⟩ | ⟨_,_,free,_⟩⟩ :=
    ledger_close inv src.machine step pending number (agree inv src)
  · have same := keep ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
    rw [free] at same
    cases after : pid1FdLedger (h ++ [⟨s,.reply answers,u,es⟩])
      ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat with
    | none => rfl
    | some f => rw [after] at same; contradiction
  · exact free

theorem close_consumed (frame : Pid1FdsFrame) {h s w answers u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 3) :
    pid1FdLedger (h ++ [⟨s,.reply answers,u,es⟩])
      ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = none :=
  close_consumed_of_agreement (agreesAt frame) inv src step pending number

/-- The ledger releases the number in the original dword, before the caller overwrote it. -/
theorem WordClose.consumed (c : WordClose) (frame : Pid1FdsFrame) {h s w answers u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (number : Engine.syscallNumber call.entry.context = 3) (chain : [c.caller] <+: callSites h) :
    ∃ pre e tail v a, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      SourceFacts pre e.before ∧ Control.selected e.before ∧ e.before.RIP.toNat = c.load ∧
      SlotAddress a ∧ pid1FdLedger h = pid1FdLedger pre ∧
      pid1FdLedger (h ++ [⟨s,.reply answers,u,es⟩]) (memLoad e.before.external a 32).toNat = none := by
  have covered := (complete_row src.machine (Option.get_mem call.present) (.inl (Cleanup.phase_of_pending call)) 0).1
  rw [number] at covered
  have unique : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232 := by decide +kernel
  obtain ⟨pre,e,tail,v,a,cut,prior,old,on,ip,addr,reg,same⟩ :=
    c.at_issue inv src (here_pending call) (unique _ covered rfl) chain
  refine ⟨pre,e,tail,v,a,cut,prior,old,on,ip,addr,same,?_⟩
  have free := close_consumed frame inv src step pending number
  change pid1FdLedger _ (((Pid1Prov.savedIssueContext call.entry).get .rdi).setWidth 32).toNat = none at free
  rw [reg] at free
  have narrow (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_signExtend, hi]
    omega
  rwa [narrow] at free

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
