import ProvableZdr.Gate.Proof.Sub.GenModel.FrameStep
import ProvableZdr.Gate.Proof.Sub.GenModel.StepSplit

/-!
# The step keeps the controls, from a processor ready to step

Under `ReadyToStepCore`, the generated step from `s` runs the `try` of
`Fetch_And_Execute >>= stepAfter` with `stepHandler`, then the trace, from `beforeFetch s`
(`step_run`, `stepTry_run`). Frames of these parts give the controls after the step.
-/

namespace LinuxUserProofs.Generated.StepSplit.Ready

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86.Runtime
open LinuxUserProofs.Generated LinuxUserProofs.Generated.StepSplit LinuxUserProofs.Generated.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ]

/-- Under `ReadyToStepCore`, the step from `s` is the `try` of `Fetch_And_Execute` and the rest,
then the trace, from `beforeFetch s`. -/
theorem step_run_ready (s : X86.State σ) (h : ReadyToStepCore s) :
    (Step : PartialSpecM Exception (State σ) Unit) s =
      ((tryCatch (Fetch_And_Execute >>= fun _ => stepAfter s.Event_Blocked.MOVSS_BLOCKING)
          (stepHandler s.Event_Blocked.MOVSS_BLOCKING) >>= fun _ => stepEnd) :
        PartialSpecM Exception (State σ) Unit) (beforeFetch s) := by
  have e := step_run s
  have t := stepTry_run s h s.Event_Blocked.MOVSS_BLOCKING
  simp only [ExceptT.run] at e t
  rw [e, prun_bind, prun_bind, prun_try, prun_try, t]
  rfl

/-- **The generated step keeps the controls of `P1`**, given frames of its parts. -/
theorem step_frame_of {r1 t1 r2 t2 r3 t3 r4 t4 r : Flags}
    (hFE : Frame.PRel P1 r1 t1 (Fetch_And_Execute : PartialSpecM Exception (State σ) Unit))
    (hAfter : ∀ m, Frame.PRel P1 r2 t2 (stepAfter m : PartialSpecM Exception (State σ) Unit))
    (hHandler : ∀ m e, Frame.PRel P1 r3 t3 (stepHandler m e : PartialSpecM Exception (State σ) Unit))
    (hEnd : Frame.PRel P1 r4 t4 (stepEnd : PartialSpecM Exception (State σ) Unit))
    (c1 : Flags.leb r1 r = true) (c2 : Flags.needb r r2 t1 = true)
    (c3 : Flags.leb r3 r.err = true) (c4 : Flags.needb r r4 ((t1.seq t2).tryJoin t3) = true)
    (s t : X86.State σ) (hr : ReadyToStepCore s) (F : Flags) (hF : Flags.le r F)
    (hinv : Frame.Inv P1 F (beforeFetch s))
    (h : (Step : PartialSpecM Exception (State σ) Unit) s = some (.ok (), t)) :
    ctl P1 t = P1.c := by
  have hW := Frame.pbind_rel (Frame.ptryCatch_rel (Frame.pbind_rel hFE (fun _ => hAfter s.Event_Blocked.MOVSS_BLOCKING) c1 c2)
    (hHandler s.Event_Blocked.MOVSS_BLOCKING) c3) (fun _ => hEnd) (Flags.leb_refl r) c4
  have out := hW F (beforeFetch s) hF hinv
  rw [← step_run_ready s hr, h] at out
  exact out.1

end LinuxUserProofs.Generated.StepSplit.Ready

namespace LinuxUserProofs.Generated.Frame
open X86Proofs

/-- The step's resets write the controls' values of `P1`. -/
theorem ctl_beforeFetch {σ : Type} (s : X86.State σ) (h : ctl P1 s = P1.c) :
    ctl P1 (beforeFetch s) = P1.c := by
  rw [← fix_eq P1 s h]
  rfl

theorem inv_beforeFetch {σ : Type} (F : Flags) (s : X86.State σ) (h : ctl P1 s = P1.c)
    (hcpl : s.CPL = 3) (hev : s.Current_Event = .No_Event) : Inv P1 F (beforeFetch s) :=
  ⟨ctl_beforeFetch s h, fun _ => ⟨hcpl, hev⟩⟩

end LinuxUserProofs.Generated.Frame
