import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots
import ProvableZdr.Gate.Census.Rows.F400980P2

/-! # The descriptor ledger at model creation, through arbitrarily many interrupted opens -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open Sub.Kept Sub.Pid1OpenSites Census CallSetup PipeSlots

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The three slots that determine where the model file opens. -/
def ModelSlots (L : Ledger) : Prop := (L 0).isSome = true ∧ (L 1).isSome = true ∧ L 2 = none

/-- The remaining cleanup obligation. Only the truncating wrapper needs this fact,
and only on histories where the model inode is present. -/
def TruncateWhenPresent : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
    ∀ (call : KernelData.PendingSyscall s.external pid1),
      (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x4003e6 →
      (s.external.fileSystem.metadata.get? 7).isSome = true →
      ((pid1FdLedger h) 0).isSome = true ∧ ((pid1FdLedger h) 1).isSome = true ∧
        pid1FdLedger h 2 = none

/-- Classify both open sites using the three ledger slots at the issuing instruction. -/
theorem pid1ModelOpenSite_of_issues_of_agreement (agree : SourceAgreement)
    (createAt : ∀ {h s w ctx}, Invariant installed h s w → SourceFacts h s → Here s ctx →
      ctx.RIP.toNat = 0x4003c6 → ModelSlots (pid1FdLedger h))
    (truncate : TruncateWhenPresent) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 2)
    (model : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1, 0x80201]) :
    ((Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧ Pid1SlotFree s 2) ∨
      ((Engine.syscallArguments call.entry.context).arg2.toNat = 0x80201 ∧ s.external.fileSystem.metadata.get? 7 = none)) ∧
      memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 3 =
        some ("/m".toUTF8.push 0) := by
  have found := Option.get_mem call.present
  have phase := Cleanup.phase_of_pending call
  have mem := (complete_row src.machine found (.inl phase) 0).1
  rw [nr] at mem
  have pcs := open_pcs mem
  have facts := Pid1Prov.savedTable_of_parent inv src.extra.transfers src.prefixMachine
    ⟨call.task, found, .inl phase⟩ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
      rcases pcs with ip | ip | ip | ip <;> rw [ip] <;> decide +kernel)
  apply pid1ModelOpenSite_of_ledger inv src.machine call nr model facts (agree inv src)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pcs
  rcases pcs with marker | nsm | create | cleanup
  · have flags := (openArgs_at (p := 0x4070f2) (f := 0x80000) facts marker (by decide +kernel)).2
    rw [flags] at model
    exact absurd model (by decide)
  · have flags := (openArgs_at (p := 0x4070fc) (f := 0x80002) facts nsm (by decide +kernel)).2
    rw [flags] at model
    exact absurd model (by decide)
  · exact .inl (createAt inv src (here_pending call) create)
  · cases state : s.external.fileSystem.metadata.get? 7 with
    | none =>
      exact .inr ⟨(openArgs_at (p := 0x4070ef) (f := 0x80201) facts cleanup (by decide +kernel)).2, rfl⟩
    | some _ =>
      exact .inl (truncate inv src call cleanup (Option.isSome_of_eq_some state))

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
