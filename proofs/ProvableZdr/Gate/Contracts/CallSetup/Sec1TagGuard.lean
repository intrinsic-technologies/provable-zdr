import ProvableZdr.Gate.Contracts.CallSetup.ForwardField
import ProvableZdr.Gate.Contracts.CallSetup.EffectRows
import ProvableZdr.Gate.Contracts.Receive.LoadPeer
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Branch.Triple

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess X86.Helpers CryptoBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private noncomputable def compareTag : GateEffectSite :=
  phase_effect 0x401dc5, [0x80,0xbb,0x80,0x30,0,0,4], 7, 45, 464, Img.Fn.f_4011a0.b45, 1,
    (fun t p => StepEffectAt.of_models (fun _ => cmp_m8_imm8_effect_step_data _ (.base 3 (.d32 0x3080))
      (by decide) (by decide) (by decide) 4) t p),
    (fun t p => StepExactAt.of_models (fun _ => cmp_m8_imm8_effect_exact_data _ (.base 3 (.d32 0x3080))
      (by decide) (by decide) (by decide) 4) t p)

private def notTaken (s : KernelState) := condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false

private theorem tag_compare {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401dc5) (step : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ (u.regValue .rbx = 0x44e040 → notTaken u → Control.gateByte u 0x4510c0 = some 4) := by
  obtain ⟨hold,backing⟩ := compareTag.step m sel ip step
  have none : pid1Stores s i = [] := by
    unfold pid1Stores
    rw [show s.RIP = compareTag.pc from ip,compareTag.placed]
    simp only [compareTag.emits]
    rfl
  have ext : u.external = s.external := by rw [backing,none]; rfl
  refine ⟨by unfold KernelTables; rw [ext],?_⟩
  intro session fall
  have keep : u.regValue .rbx = s.regValue .rbx :=
    hold.agrees.agree (.reg 3) (by change ¬ Component.reg 3 ∈ [.flags,.rip]; decide) rfl
  have src := keep.symm.trans session
  have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (cmpSpec (memLoad s.external (s.regValue .rbx+0x3080) 8) 4).ZF := hold.flags.2.2.2.1
  unfold notTaken at fall
  rw [condHolds_5,flag,src] at fall
  let byte := memLoad s.external 0x4510c0 8
  change (!(byte-4 == 0)) = false at fall
  have zero : byte-4 = 0 := by simpa using fall
  have value : byte = 4 := by simpa [BitVec.sub_eq_iff_eq_add] using zero
  have seen := Receive.weights_bss_word_byte m sel 0x4510c0 (4 : BitVec 8) value 0 (by decide) (by decide) (by decide)
  change Control.gateByte s 0x4510c0 = some 4 at seen
  simpa only [Control.gateByte,ext] using seen

private theorem tag_jump {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401dcc) (step : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.regValue .rbx = s.regValue .rbx ∧ (u.RIP = 0x401dd2 → notTaken s) := by
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  let bytes : List UInt8 := [0x0f,0x85,0xa1,0x0b,0,0]
  have text : ∀ x ∈ codeRange 0x401dcc bytes, x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1dcc 6 <;> decide +kernel
  obtain ⟨ref,ur,_⟩ := m.user sel
  have ready := (m.gateAt sel (by rw [ip]; decide) (by rw [ip]; decide)).ready (by rw [ip]; decide +kernel) i
  have code := m.fetch sel text
  have fetch : CodeIn (codeRange s.RIP bytes) s := ip ▸ code
  have free : refusalFree bytes = true := by decide +kernel
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn fetch (refusalFree_ne_nil free) (by decide)
  obtain ⟨v,actual,_,hold,ext⟩ := engineStep_of_stepExact s pid1 ref i ur ready
    (jcc_rel32_effect_step (σ := KernelData) 0x401dcc 5 0xba1)
    (jcc_rel32_effect_exact (σ := KernelData) 0x401dcc 5 0xba1) code
    ⟨ip,fun _ => by change _ < 2^47; decide⟩ (refusal_of_codeAt s bytes free encoded low)
  cases (Step.Result.next.inj (actual.symm.trans step)).1
  refine ⟨ext, hold.agrees.agree (.reg 3) (by simp [jccEffect]) rfl,?_⟩
  intro target
  have dest := hold.rip
  change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 0x402973 else 0x401dd2) at dest
  unfold notTaken
  cases take : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS)
  · rfl
  · simp only [take,ite_true] at dest
    exact ((by decide : (0x402973 : BitVec 64) ≠ 0x401dd2) (dest.symm.trans target)).elim

private def guardPath : InstructionPath := ⟨fun j => ([0x401dc5,0x401dcc,0x401dd2] : List (BitVec 64)).getD j 0,2⟩

theorem sec1_tag_at_load_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401dd2)
    (base : s.regValue .rbx = 0x44e040) :
    Control.gateByte s 0x4510c0 = some 4 := by
  let F (j : Nat) (t : KernelState) := t.regValue .rbx = 0x44e040 →
    (if j = 1 then notTaken t else t.RIP = 0x401dd2) → Control.gateByte t 0x4510c0 = some 4
  have fact := field_of_path_steps_when PriorTransfers (fun q => PriorTransfers.prefix q)
    (fun q prior => q.noExceptional prior (p := guardPath) (by unfold ProtectedInterior; decide +kernel) (by decide +kernel))
    0 F (by decide +kernel)
    (fun {j t u} view prior base c => by
      have ip : u.RIP = t.RIP := by rw [view.cpu]
      have flags : u.RFLAGS = t.RFLAGS := by rw [view.cpu]
      have rb := (Receive.register_view view .rbx).symm.trans base
      have cond : (if j = 1 then notTaken t else t.RIP = 0x401dd2) := by
        simpa only [notTaken,ip,flags] using c
      exact (Receive.byte_view view _).trans (prior rb cond))
    (fun j _ {h t w i u es} _ prior active ip prev step => by
      have two : j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ := by
        have upper : j.val < 2 := j.isLt
        simp only [Fin.ext_iff]; omega
      rcases two with rfl | rfl
      · exact tag_compare prior.endpoint.refined.machine active ip step
      · obtain ⟨ext,reg,fall⟩ := tag_jump prior.endpoint.refined.machine active ip step
        refine ⟨by unfold KernelTables; rw [ext],?_⟩
        intro base target
        have known := prev (by decide) (reg.symm.trans base) (fall target)
        simpa only [Control.gateByte,ext] using known)
    transfers inv (k := 2) (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  exact fact.2 base pc

end ProvableZdr.Gate.Proof.CallSetup
