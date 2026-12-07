import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ParentRunFrame
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive
import ProvableZdr.Gate.Contracts.Sink.BeforeWaitInstructions
import ProvableZdr.Gate.Contracts.Sink.BeforeSleepInstructions
import ProvableZdr.Gate.Contracts.Sink.WrapperInstructions

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.TwoProcessFrame
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM CallSetup Census Sub.ChildReadEnds

private def CertifiedAt (pc : BitVec 64) : Prop :=
  ∀ (h : List Edge) (s : KernelState), Control.MachineControl h s → Control.selected s → s.RIP = pc →
    ∀ i, ParentInstruction s i

private theorem fast (row : FastEffectSite) : CertifiedAt row.pc := by
  intro h s m active pc i
  obtain ⟨ref,found,_⟩ := m.user active
  have range := row.range
  rw [← pc] at range
  have ready := (m.gateAt active range.1 range.2.1).ready range.2.2 i
  have text := m.fetch active row.text
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.bytes) s from pc ▸ text)
    (refusalFree_ne_nil row.free) row.short
  exact .ordinary (.ofStepEffect found ready (row.model _ _) text (row.guard m active pc i)
    (refusal_of_codeAt s row.bytes row.free bytes low))

private theorem effect (row : GateEffectSite) : CertifiedAt row.pc := by
  refine fast ⟨row.pc,row.bytes,row.effect,row.pre,row.text,row.short,row.free,row.range,?_,row.model,row.exactModel⟩
  intro h s m active pc i
  have range := row.range
  rw [← pc] at range
  have guard := (m.gateAt active range.1 range.2.1).pre (pc.symm ▸ row.placed) i
  rw [pc] at guard
  exact row.guard _ guard

private theorem measuredCall {pc : BitVec 64} {len} (measured : gateCallLength pc.toNat = some len) :
    CertifiedAt pc := by
  obtain ⟨row,_,rfl,_⟩ := gateCallSite_of_length measured
  have models := (privconst% ProvableZdr.Gate.Contracts.CallSetup.CallForm ProvableZdr.Gate.Proof.CallSetup.models)
    row.form row.pc
  refine fast ⟨row.pc,row.form.encoding,_,_,row.encoded,?_,row.accepted,row.control,?_,
    (fun t pf => (models {tsc := t, pageFaultPresent := pf} row.valid).1),
    (fun t pf => (models {tsc := t, pageFaultPresent := pf} row.valid).2)⟩
  · cases row.form with
    | relative d => simp [CallForm.encoding,encodeCallRel32,immBytes]
    | throughRip d => change 6 < 2^32; decide
    | throughR12 => decide
  · intro h s m active pc i
    exact row.pre (m.gateAt active (pc ▸ row.control.1) (pc ▸ row.control.2.1)) pc i

/-- Ordinary non-branching rows of the cleanup routine up to its call to wait4. -/
private noncomputable def cleanupEffects : List GateEffectSite :=
  [F400400.row400400,F400400.row400401,F400400.row400403,F400400.row400405,
   F400400.row400407,F400400.row400409,F400400.row40040a,F400400.row40040b,
   F400400.row40040e,F400400.row400412,F400400.row400417,F400400.row40041f,
   F400400.row400422,F400400.row400425,F400400.row400429,F400400.row40042c,
   F400400.row40042e,F400400.row400436,F400400.row40043e,F400400.row400443]

private def cleanupPCs : List (BitVec 64) :=
  [0x400400,0x400401,0x400403,0x400405,0x400407,0x400409,0x40040a,0x40040b,0x40040e,0x400412,
   0x400417,0x40041f,0x400422,0x400425,0x400429,0x40042c,0x40042e,0x400436,0x40043e,0x400443]

private def calls : List (BitVec 64) := [0x4057d6,0x40041a,0x400446]

open ProvableZdr.Gate.Contracts in
private def regionPCs : List (BitVec 64) :=
  Sink.wrapperPCs ++ (Sink.beforeSleepPCs ++ (Sink.throughWaitPCs ++ (Sink.preWaitSyscalls ++
    (cleanupPCs ++ (calls ++ [0x4057d3,0x400415])))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem coverage : forkWaitSpans.all (fun p => (List.range (p.hi - p.lo + 1)).all
    (fun n => !ReleasePC.reached (p.lo+n) || regionPCs.contains (BitVec.ofNat 64 (p.lo+n)))) = true := by
  decide +kernel

private theorem singleStep : regionPCs.all (fun pc => decide (pc.toNat ∉ ReleasePC.repeatString)) = true := by
  decide +kernel

/-- Every reached instruction in the two fork-to-wait regions has a first-pass model,
including the cleanup branch, its stack pushes, and both calls into the wrappers. -/
theorem parentInstructionOfRegion {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (region : ForkWaitState h s) (i : StepInputs) : ParentInstruction s i := by
  obtain ⟨p,mem,lo,hi,_⟩ := region _ (Sub.Kept.here_capture active)
  change p.lo ≤ s.RIP.toNat at lo
  change s.RIP.toNat ≤ p.hi at hi
  have bounds : ∀ p ∈ forkWaitSpans, 0x400000 ≤ p.lo ∧ p.hi < 0x407000 := by decide
  have mc := inv.endpoint.refined.machine
  have gate := mc.gateAt active (Nat.le_trans (bounds _ mem).1 lo) (Nat.lt_of_le_of_lt hi (bounds _ mem).2)
  have reached := gate_reached_of_gateInstruction gate
  have off := List.all_eq_true.mp (List.all_eq_true.mp coverage _ mem) (s.RIP.toNat - p.lo)
    (List.mem_range.mpr (by omega))
  have add : p.lo + (s.RIP.toNat-p.lo) = s.RIP.toNat := by omega
  have listed : s.RIP ∈ regionPCs := by simpa [add,reached] using off
  have ready := gate.ready (of_decide_eq_true (List.all_eq_true.mp singleStep _ listed)) i
  obtain ⟨ref,found,_⟩ := mc.user active
  have ordinary (cert : ProvableZdr.Gate.Contracts.Sink.ParentCertificateAt s.RIP) : ParentInstruction s i := by
    obtain ⟨_,model,_⟩ := cert i found ready gate (mc.code active) rfl
    exact .ordinary model
  simp only [regionPCs,List.mem_append] at listed
  rcases listed with wrapper | sleep | wait | sys | rows | call | last
  · exact ordinary (ProvableZdr.Gate.Contracts.Sink.wrapperCertificate wrapper)
  · exact ordinary (ProvableZdr.Gate.Contracts.Sink.beforeSleepCertificate sleep)
  · exact ordinary (ProvableZdr.Gate.Contracts.Sink.throughWaitCertificate wait)
  · obtain ⟨code,bound⟩ := codeAt_of_codeIn
      ((mc.code active).mono (ProvableZdr.Gate.Contracts.Sink.pre_wait_syscall_code sys)) (by decide) (by decide)
    exact .syscall ⟨active.1,TaskAt.lookup ref.toTaskAt,Procs.user_of_isUser ref.user,ref.spacePresent,ready,
      (mc.syscall active).lstar,(mc.syscall active).sce⟩ code bound
  · have pcs : cleanupEffects.map GateEffectSite.pc = cleanupPCs := rfl
    obtain ⟨row,_,atPC⟩ := List.mem_map.mp (pcs ▸ rows : s.RIP ∈ cleanupEffects.map GateEffectSite.pc)
    exact effect row h s mc active atPC.symm i
  · have lengths : calls.all (fun pc => gateCallLength pc.toNat == some 5) = true := by decide +kernel
    exact measuredCall (pc := s.RIP) (len := 5) (beq_iff_eq.mp (List.all_eq_true.mp lengths _ call))
      h s mc active rfl i
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
    rcases last with pc | pc
    · exact fast F4011a0P18.row4057d3 h s mc active pc i
    · apply ParentInstruction.ordinary
      apply ProvableZdr.Gate.Contracts.Sink.measured_parent_step found ready (mc.code active) pc [0x74,0x46]
        (by decide +kernel) (StepEffectAt.of_models (fun _ => jcc_rel8_effect_step 0x400415 4 0x46) i.tsc i.pageFaultPresent)
      intro tsc pf
      exact ⟨pc,fun _ => by rw [memoryLimit_memoryModel]; decide⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
