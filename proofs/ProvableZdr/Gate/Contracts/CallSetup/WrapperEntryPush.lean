import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssuePrefix
import ProvableZdr.Gate.Contracts.CallSetup.OrdinaryEffect

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- An accepted measured E8 instruction is a completed user attempt. Its
empty event list alone would also be compatible with issuing a syscall. -/
theorem ordinary_direct_call {h s i u es} (machine : Control.MachineControl h s) (active : Control.selected s)
    (length : gateCallLength s.RIP.toNat = some 5) (run : Engine.step P s (.run i) = .next u es) :
    Ordinary pid1 s i u := by
  obtain ⟨row,_,ip,size⟩ := gateCallSite_of_length length
  obtain ⟨d,form⟩ : ∃ d, row.form = .relative d := by
    cases hform : row.form with
    | relative d => exact ⟨d,rfl⟩
    | throughRip d => simp [hform,CallForm.length] at size
    | throughR12 => simp [hform,CallForm.length] at size
  have control := ip ▸ row.control
  have gate := machine.gateAt active control.1 control.2.1
  obtain ⟨task,live,_⟩ := machine.user active
  have valid : (branchTarget row.pc 5 (d.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit := by
    simpa only [form,CallForm.directTargetValid] using row.valid
  have guard : ForAllInputs (DataPushPre row.pc) (attemptState s i.bits) := by
    simpa only [form,CallForm.guard] using row.pre gate ip i
  have bytes : CodeIn (codeRange row.pc (encodeCallRel32 d)) s := by
    simpa only [form,CallForm.encoding] using machine.fetch active row.encoded
  have accepted : refusalFree (encodeCallRel32 d) = true := by
    simpa only [form,CallForm.encoding] using row.accepted
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn (ip ▸ bytes : CodeIn (codeRange s.RIP (encodeCallRel32 d)) s)
    (refusalFree_ne_nil accepted) (by simp [encodeCallRel32,immBytes])
  have good := refusal_of_codeAt s _ accepted encoded low
  exact ordinary_of_accepted_effect task live (gate.ready control.2.2 i)
    (StepEffectAt.of_models (fun bound => call_rel32_effect_step_data row.pc d (bound ▸ valid)) _ _)
    bytes guard good run

/-- For a wrapper boundary it suffices to identify the acting parent and a
measured direct CALL. The transition establishes its actual stack push. -/
theorem WrapperEntryPush.of_recorded {entry}
    (record : ∀ {h w} {e : Edge}, Invariant installed h e.before w →
      Engine.step P e.before e.decision = .next e.after e.events → parentAt e.after entry →
      ¬ (parentInstruction e = none ∧ parentAt e.before entry) →
      parentInstruction e = some e.before.RIP ∧ gateCallLength e.before.RIP.toNat = some 5) :
    WrapperEntryPush entry := by
  intro h w e inv step arrived changed
  obtain ⟨seen,length⟩ := record inv step arrived changed
  obtain ⟨i,run,sel,_⟩ := parentInstruction_source seen
  cases e with
  | mk s d u es =>
    change d = .run i at run
    subst d
    have ordinary := ordinary_direct_call inv.endpoint.refined.machine sel length step
    have empty : es = [] := (Step.Result.next.inj (step.symm.trans ordinary.step)).2
    subst es
    have distinct : s.RIP.toNat ≠ 0x400083 := by
      intro atPivot
      change gateCallLength s.RIP.toNat = some 5 at length
      rw [atPivot,show gateCallLength 0x400083 = none by decide +kernel] at length
      contradiction
    simp [stackChange,sel,ordinary,distinct,length]

end ProvableZdr.Gate.Proof.CallSetup
