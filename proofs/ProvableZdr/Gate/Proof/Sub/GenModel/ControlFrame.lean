import ProvableZdr.Gate.Proof.Sub.GenModel.FrameStepRun
import LinuxUserProofs.Generated.Delivery
import ProvableZdr.Gate.Proof.Sub.GenModel.Apply
import LinuxUserProofs.Step.Engine
import ProvableZdr.Gate.Proof.Sub.GenModel.FrameHe
import ProvableZdr.Gate.Proof.Sub.GenModel.ControlBridge
import LinuxUserProofs.Process.ProfileControls

/-!
# The generated step keeps the profile's controls (`GeneratedControlFrame`)

Under the profile's bindings, the frame theorems of the step's parts (`Fetch_And_Execute`,
`stepAfter`, the handler with `Handle_Exception`, the trace) hold with every hook discharged:
physical byte accesses and event delivery keep the controls (`readPhysicalByte_frame`,
`writePhysicalByte_frame`, `deliver_frame`), and delivery never fails with an exception record
(`deliver_notInfo`). From a processor ready to step whose controls are the loader's, the step
keeps them (`step_frame_of`), for every template (`hostControls_of_ctl`).
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace LinuxUserProofs.Generated.Frame
open X86 X86.Runtime X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType
open LinuxUserProofs.Generated

section Physical
variable {σ ε : Type} [MemoryType.Config] [PhysicalMemory σ]

omit [MemoryType.Config] [PhysicalMemory σ] in
/-- The controls do not include the external state. -/
theorem ctl_external (E : Param) (a : X86.State σ) (e : σ) :
    ctl E { a with external := e } = ctl E a := rfl

theorem readPhysicalByte_frame (E : Param) (addr : BitVec 64) :
    SRel E Flags.none Flags.none (readPhysicalByte (exception := ε) addr : M ε σ UInt8) := by
  intro F a _ inv
  unfold readPhysicalByte
  simp only [run_bind]
  rw [show (get : M ε σ (X86.State σ)) a = (.ok a, a) from rfl]
  simp only
  rcases h1 : smrrBlocked a addr with e | blk
  · exact inv.mono (Flags.err_le _)
  · cases blk
    · rcases h2 : PhysicalMemory.read a.external addr with _ | v
      · exact inv.mono (Flags.err_le _)
      · exact inv.mono (by rw [Flags.union_none]; exact Flags.le_refl _)
    · exact inv.mono (by rw [Flags.union_none]; exact Flags.le_refl _)

theorem writePhysicalByte_frame (E : Param) (addr : BitVec 64) (byte : UInt8) :
    SRel E Flags.none Flags.none (writePhysicalByte (exception := ε) addr byte : M ε σ Unit) := by
  intro F a _ inv
  unfold writePhysicalByte
  simp only [run_bind]
  rw [show (get : M ε σ (X86.State σ)) a = (.ok a, a) from rfl]
  simp only
  rcases h1 : smrrBlocked a addr with e | blk
  · exact inv.mono (Flags.err_le _)
  · cases blk
    · rcases h2 : PhysicalMemory.read a.external addr with _ | v
      · exact inv.mono (Flags.err_le _)
      · have i' : Inv E F { a with external := PhysicalMemory.write a.external addr byte } :=
          ⟨(ctl_external E a _).trans inv.1, inv.2⟩
        exact i'.mono (by rw [Flags.union_none]; exact Flags.le_refl _)
    · exact inv.mono (by rw [Flags.union_none]; exact Flags.le_refl _)

end Physical

open X86.Helpers X86Proofs LinuxUser LinuxUser.Machine LinuxUserProofs

set_option Elab.async false
#gmpair_features lazy reader
#gmpair_frame LinuxUserProofs.Generated.Frame.P1 LinuxUserProofs.Generated.FP1

theorem unimplemented_frame (name : String) (c fuzz : Bool) :
    Frame.SRel P1 Flags.none (unimplSet c)
      (Unimplemented_Feature.Binding.call (σ := KernelData) name c fuzz) := by
  cases c
  · exact Frame.err_rel _ _ (fun _ => rfl)
  · refine Frame.const_rel2 (fun a b => ?_)
    dsimp only [Unimplemented_Feature.Binding.call]
    split <;> rfl

theorem deliver_frame0 (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32) (ip : BitVec 64) :
    Frame.SRel P1 Flags.none Flags.none (Machine.Platform.deliver ev v err ip) := by
  gmpair_hook

theorem deliver_frame (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32) (ip : BitVec 64) :
    Frame.SRel P1 (deliverReq ev v) Flags.none (Machine.Platform.deliver ev v err ip) :=
  (deliver_frame0 ev v err ip).weaken (by cases deliverReq ev v; rfl) rfl


#gmpair LinuxUserProofs.Generated.StepSplit.stepAfter
#gmpair LinuxUserProofs.Generated.StepSplit.stepEnd

theorem profile_fe (tsc : BitVec 64) (present : Bool) :
    letI : Bindings := attemptBindings Machine.Profile.platform tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation present
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    Frame.PRel P1 ⟨false, false, true⟩ ⟨true, false, true⟩
      (Fetch_And_Execute : PartialSpecM X86.Exception (X86.State KernelData) Unit) := by
  have hrd : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64),
      Frame.SRel P1 Flags.none Flags.none
        (readPhysicalByte (exception := ε) addr : SpecM ε (X86.State KernelData) UInt8) :=
    fun addr => readPhysicalByte_frame P1 addr
  have hwr : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64) (byte : UInt8),
      Frame.SRel P1 Flags.none Flags.none
        (writePhysicalByte (exception := ε) addr byte : SpecM ε (X86.State KernelData) Unit) :=
    fun addr byte => writePhysicalByte_frame P1 addr byte
  gmpair_apply FP1.X86.Helpers.Fetch_And_Execute
  case h_X86_Helpers_Handle_Vectored_Event_Semantics_call => exact deliver_frame
  case h_X86_Helpers_Unimplemented_Feature_Binding_call => exact unimplemented_frame
  all_goals gmpair_hook

theorem profile_after (tsc : BitVec 64) (present : Bool) :
    letI : Bindings := attemptBindings Machine.Profile.platform tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation present
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    ∀ m, Frame.PRel P1 Flags.none Flags.none
      (StepSplit.stepAfter m : PartialSpecM X86.Exception (X86.State KernelData) Unit) := by
  intro m
  gmpair_apply FP1.LinuxUserProofs.Generated.StepSplit.stepAfter
  all_goals gmpair_hook

theorem profile_end (tsc : BitVec 64) (present : Bool) :
    letI : Bindings := attemptBindings Machine.Profile.platform tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation present
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    Frame.PRel P1 Flags.none Flags.none
      (StepSplit.stepEnd : PartialSpecM X86.Exception (X86.State KernelData) Unit) := by
  gmpair_apply FP1.LinuxUserProofs.Generated.StepSplit.stepEnd
  all_goals gmpair_hook

/-- The profile's event delivery, behind its vector check, never fails with an exception record. -/
theorem interpreted_notInfo (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32) (ip : BitVec 64) :
    ErrOK NotInfo (@Handle_Vectored_Event.interpreted KernelData Attempt.delivery ev v err ip) := by
  unfold Handle_Vectored_Event.interpreted
  simp only [X86Proofs.assert_eq_ite]
  exact ErrOK.bind (ErrOK.ite' (ErrOK.pure' _) (ErrOK.throw' (fun _ h => nomatch h)))
    (fun _ => deliver_notInfo ev v err ip)

section Handler
open X86.UserProcess StepSplit
variable {σ : Type} [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ]

omit [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ] in
/-- The step's exception handler keeps the controls, given `CPUID` and delivery keep them and
delivery never fails with an exception record. -/
theorem stepHandler_frame
    (hcpuid : ∀ eax ecx : X86.Runtime.Bits 32, Frame.SRel P1 Flags.none Flags.none
      (X86.Get_CPUID_Value.Binding.call (σ := σ) eax ecx))
    (hdel : ∀ (ev : Vectored_Event_Type) (v : Int) (err : X86.Runtime.Bits 32) (ip : X86.Runtime.Bits 64),
      Frame.SRel P1 (deliverReq ev v) Flags.none (Handle_Vectored_Event.Semantics.call (σ := σ) ev v err ip))
    (hinfo : ∀ (ev : Vectored_Event_Type) (v : Int) (err : X86.Runtime.Bits 32) (ip : X86.Runtime.Bits 64),
      ErrOK NotInfo (Handle_Vectored_Event.interpreted (σ := σ) ev v err ip)) :
    ∀ m e, Frame.PRel P1 ⟨false, true, false⟩ ⟨false, false, true⟩
      (stepHandler m e : PartialSpecM X86.Exception (X86.State σ) Unit) := by
  have hHE := fun (v : Int) (la : X86.Runtime.Bits 64) (ec : X86.Runtime.Bits 32) =>
    handleException_rel (σ := σ) v la ec hcpuid hdel hinfo
  intro m e
  gmpair_hook

end Handler

/-- **The generated step keeps the controls of `P1`** from a processor ready to step under an
attempt's bindings, whose controls are `P1`'s. -/
theorem attempt_step_controls (tsc : BitVec 64) (present : Bool) (s t : KernelState)
    (hr : ReadyToStepCore s) (hctl : ctl P1 s = P1.c) (hcpl : s.CPL = 3)
    (h : (letI : Bindings := attemptBindings Machine.Profile.platform tsc
      X86.Machine.step s (Attempt.translation present) Attempt.delivery) = some (.next t)) :
    ctl P1 t = P1.c := by
  letI : Bindings := attemptBindings Machine.Profile.platform tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation present
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  have hrun : (Step : PartialSpecM X86.Exception (X86.State KernelData) Unit) s =
      some (.ok (), t) := by
    unfold X86.Machine.step at h
    change Option.map _ ((Step : PartialSpecM X86.Exception (X86.State KernelData) Unit) s) = _ at h
    rcases hs : (Step : PartialSpecM X86.Exception (X86.State KernelData) Unit) s with _ | ⟨r, u⟩
    · rw [hs] at h; cases h
    · rw [hs] at h
      rcases r with e | ⟨⟩
      · cases e <;> cases h
      · cases h; rfl
  have hcpuid : ∀ eax ecx : X86.Runtime.Bits 32, Frame.SRel P1 Flags.none Flags.none
      (X86.Get_CPUID_Value.Binding.call (σ := KernelData) eax ecx) := by
    gmpair_hook
  have hHandler := stepHandler_frame (σ := KernelData) hcpuid
    (fun ev v err ip => deliver_frame ev v err ip) (fun ev v err ip => interpreted_notInfo ev v err ip)
  exact StepSplit.Ready.step_frame_of (r := ⟨false, true, true⟩)
    (profile_fe tsc present) (profile_after tsc present) hHandler
    (profile_end tsc present) rfl rfl rfl rfl s t hr ⟨false, true, true⟩ (Flags.le_refl _)
    (inv_beforeFetch _ s hctl hcpl hr.event) hrun

#gmpair_frame_off

/-- **`GeneratedControlFrame`**: under the LinuxUser hooks, a step from a processor ready to step
with the loader's controls keeps them, read under any template. -/
theorem generatedControlFrame (template : ThreadContext) :
    LinuxUserProofs.EngineProjection.GeneratedControlFrame template := by
  intro tsc present before after bits ready hc hstep
  have hb : ctl P1 before = P1.c := ctl_of_hostControls (T := tmpl0) (c := P1.c) template hc
  have hs : ctl P1 (attemptState before bits) = P1.c := hb
  obtain ⟨hcpl, hcore⟩ : before.CPL = 3 ∧ ReadyToStepCore before :=
    letI : Bindings := LinuxUserProofs.Platform.Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent := present)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := LinuxUserProofs.memoryModel tsc present
    ⟨(ReadyToStep.model (s := before) ready).cpl, ReadyToStep.readyToStepCore ready⟩
  have hr : ReadyToStepCore (attemptState before bits) := readyToStepCore_attemptState hcore bits
  have ht := attempt_step_controls tsc present (attemptState before bits) after hr hs hcpl hstep
  exact hostControls_of_ctl (T := tmpl0) (c := P1.c) template (ht.trans hb.symm)

end LinuxUserProofs.Generated.Frame
