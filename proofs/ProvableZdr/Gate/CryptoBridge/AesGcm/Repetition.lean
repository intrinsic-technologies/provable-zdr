import ProvableZdr.Gate.CryptoBridge.Rep
import ProvableZdr.Gate.CryptoBridge.AesGcmSites
import X86Proofs.Instructions.Movs.Generated.Rep.Step
import X86Proofs.Instructions.Movs.RepIter
import X86Proofs.Instructions.Stos.Generated.Rep.Step

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Bridge

inductive RepeatOp | stosb | stosq | movsb | movsq

def RepeatOp.bytes : RepeatOp → List UInt8
  | .stosb => [0xf3,0xaa]
  | .stosq => [0xf3,0x48,0xab]
  | .movsb => [0xf3,0xa4]
  | .movsq => [0xf3,0x48,0xa5]

def repeatSites : List (Nat × RepeatOp) :=
  [(0x30003ee4,.stosb), (0x30003ee9,.stosq), (0x30003eef,.stosb),
   (0x30003f17,.movsb), (0x30003f23,.movsq), (0x30003f2c,.movsb)]

theorem repeat_sites {p op} (h : (p,op) ∈ repeatSites) : aesText.Site p op.bytes := by
  simp only [repeatSites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    first | refine ⟨0x3ee4, ?_, rfl, ?_, ?_⟩ | refine ⟨0x3ee9, ?_, rfl, ?_, ?_⟩
          | refine ⟨0x3eef, ?_, rfl, ?_, ?_⟩ | refine ⟨0x3f17, ?_, rfl, ?_, ?_⟩
          | refine ⟨0x3f23, ?_, rfl, ?_, ?_⟩ | refine ⟨0x3f2c, ?_, rfl, ?_, ?_⟩
  all_goals decide +kernel

section Rules
variable {σ : Type} [PhysicalMemory σ] [inst : Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [StringModel σ] [DataModel σ]

def RepeatOp.pre (op : RepeatOp) (p : BitVec 64) : X86.State σ → Prop :=
  match op with
  | .movsb => DataRepMovsPre p 1
  | .movsq => DataRepMovsPre p 8
  | .stosb => DataRepStosPre p 1
  | .stosq => DataRepStosPre p 8

def RepeatOp.effect (op : RepeatOp) (p : BitVec 64) : X86.State σ → Effect :=
  match op with
  | .movsb => repMovsIterEffect 8 p 2
  | .movsq => repMovsIterEffect 64 p 3
  | .stosb => repStosIterEffect 8 p 2
  | .stosq => repStosIterEffect 64 p 3

/-- The effect of each nonempty iteration uses the evaluated destination, even
when the stored value already occurs there. These rules apply from mid-REP. -/
theorem RepeatOp.iter_rules (op : RepeatOp) (p : BitVec 64) (stride : Prelude.UnitStringStride inst) :
    StepEffectRep (σ := σ) (op.pre p) (codeRange p op.bytes) (op.effect p) repIterFlag ∧
    StepExactRep (σ := σ) (op.pre p) (codeRange p op.bytes) (op.effect p) := by
  cases op with
  | movsb => exact ⟨rep_movsb_iter_effect_step_data stride p, rep_movsb_iter_effect_exact_data stride p⟩
  | stosb => exact ⟨rep_stosb_iter_effect_step_data stride p, rep_stosb_iter_effect_exact_data stride p⟩
  | movsq => exact ⟨rep_movsq_iter_effect_step_data stride p 0x48 (by unfold RexWPrefix; decide),
                     rep_movsq_iter_effect_exact_data stride p 0x48 (by unfold RexWPrefix; decide)⟩
  | stosq => exact ⟨rep_stosq_iter_effect_step_data stride p 0x48 (by unfold RexWPrefix; decide),
                     rep_stosq_iter_effect_exact_data stride p 0x48 (by unfold RexWPrefix; decide)⟩

omit [DataModel σ] in
theorem RepeatOp.zero_rules (op : RepeatOp) (p : BitVec 64) :
    StepEffectRep (σ := σ) (RepZeroPre p) (codeRange p op.bytes) (repZeroEffect p op.bytes.length)
      (fun _ => false) ∧
    StepExactRep (σ := σ) (RepZeroPre p) (codeRange p op.bytes) (repZeroEffect p op.bytes.length) := by
  cases op with
  | movsb => exact ⟨rep_movsb_zero_effect_step_data p, rep_movsb_zero_effect_exact_data p⟩
  | stosb => exact ⟨rep_stosb_zero_effect_step_data p, rep_stosb_zero_effect_exact_data p⟩
  | movsq => exact ⟨rep_movsq_zero_effect_step_data p 0x48 (by unfold RexWPrefix; decide),
                     rep_movsq_zero_effect_exact_data p 0x48 (by unfold RexWPrefix; decide)⟩
  | stosq => exact ⟨rep_stosq_zero_effect_step_data p 0x48 (by unfold RexWPrefix; decide),
                     rep_stosq_zero_effect_exact_data p 0x48 (by unfold RexWPrefix; decide)⟩
end Rules

end ProvableZdr.Gate.CryptoBridge.AesGcm
