import ProvableZdr.Gate.Proof.Sub.GenModel.FrameStep
import ProvableZdr.Gate.Proof.Sub.GenModel.HeFrame

/-!
# The frame of exception handling

The parts of `Handle_Exception` (`he_eq3`) under the profile's controls `P1`: the walker proves
`hePre`, `heBody` and `heEnd`; the `try` keeps the controls because `heBody` never fails with an
exception record from a quiet processor, so its handler only passes errors on.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

set_option Elab.async false

#gmpair_features lazy reader
#gmpair_frame LinuxUserProofs.Generated.Frame.P1 LinuxUserProofs.Generated.FP1
#gmpair LinuxUserProofs.Generated.HeSplit.hePre
#gmpair LinuxUserProofs.Generated.HeSplit.heBody
#gmpair LinuxUserProofs.Generated.HeSplit.heEnd
#gmpair_frame_off


namespace LinuxUserProofs.Generated.Frame
open X86 X86.Runtime X86.Helpers LinuxUserProofs.Generated LinuxUserProofs.Generated.HeSplit

theorem p1_ce_valid : P1.c.Concurrent_Exception.valid = false := by decide

section
variable {σ : Type}
variable
  [X86.Get_CPUID_Value.Binding σ]
  [X86.Helpers.Handle_Vectored_Event.Semantics σ]
  [X86.Accelerate (X86.Helpers.Is_64Bit_Code_Segment.source (σ := σ))]

/-- The handler of `Handle_Exception`'s `try`, at an error that is not an exception record: it
ends quietly or passes the error on. -/
theorem heHandler_rel (vector : Int) (e : Error X86.Exception) (he : NotInfo e) :
    PRel P1 Flags.none Flags.none (heHandler (σ := σ) vector e) := by
  unfold heHandler
  split
  · exact absurd rfl (he _)
  · exact pconst_rel3 (some (.ok ())) (fun _ => rfl)
  · exact pconst_rel3 (some (.error _)) (fun _ => rfl)

/-- **Exception handling keeps the profile's controls**, given the processor's `CPUID` and event
delivery keep them and delivery never fails with an exception record. -/
theorem handleException_rel (vector : Int) (linear_address : Bits 64) (error_code : Bits 32)
    (hcpuid : ∀ eax ecx : Bits 32,
      SRel P1 Flags.none Flags.none (X86.Get_CPUID_Value.Binding.call (σ := σ) eax ecx))
    (hdel : ∀ (ev : Vectored_Event_Type) (v : Int) (err : Bits 32) (ip : Bits 64),
      SRel P1 (deliverReq ev v) Flags.none (Handle_Vectored_Event.Semantics.call (σ := σ) ev v err ip))
    (hinfo : ∀ (ev : Vectored_Event_Type) (v : Int) (err : Bits 32) (ip : Bits 64),
      ErrOK NotInfo (Handle_Vectored_Event.interpreted (σ := σ) ev v err ip)) :
    PRel P1 ⟨false, true, false⟩ (Flags.seq Flags.none (Flags.seq (Flags.tryJoin Flags.none Flags.none) Flags.none))
      (Handle_Exception (σ := σ) vector linear_address error_code) := by
  rw [he_eq3]
  refine pbind_rel (r2 := ⟨false, true, false⟩)
    (FP1.LinuxUserProofs.Generated.HeSplit.hePre vector linear_address hcpuid) (fun _ => ?_) rfl rfl
  refine pbind_rel (ptryCatch_rel_restrict NotInfo
    (FP1.LinuxUserProofs.Generated.HeSplit.heBody vector error_code hdel) ?_
    (fun e he => heHandler_rel vector e he) rfl)
    (fun _ => FP1.LinuxUserProofs.Generated.HeSplit.heEnd) rfl rfl
  intro a e a' hctl h
  exact heBody_notInfo vector error_code hinfo a
    (by rw [ce_valid_of_ctl rfl hctl, p1_ce_valid]) e a' h

end
end LinuxUserProofs.Generated.Frame

