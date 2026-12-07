import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlStep

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs
open scoped X86.Runtime.Syntax

private theorem debug_views (tsc : BitVec 64) (branch : Bool) (s t : KernelState)
    (gd : s.DR7.GD = 0) (r : Except (Error X86.Exception) Unit) (ne : NotEnded r) :
    letI : X86.Machine.Bindings := profBindings tsc
    (Check_Debug_Traps branch).run s = (r, t) →
    ctlView t = ctlView s ∧ t.CPL = s.CPL := by
  letI : X86.Machine.Bindings := profBindings tsc
  intro run
  unfold Check_Debug_Traps at run
  rw [accelerated_eq_self] at run
  have a := KeepsReady.Thm.X86.Helpers.Check_Debug_Traps.source branch
    ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_cpuid) tsc)
    (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.hook_unimpl) s gd
  have b := KeepsLstar.Thm.X86.Helpers.Check_Debug_Traps.source branch
    ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsLstarStep ProvableZdr.Gate.Proof.Census.KeepsLstar.Step.hook_cpuid) tsc)
    (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsLstarStep ProvableZdr.Gate.Proof.Census.KeepsLstar.Step.hook_unimpl) s
  rw [run] at a b
  exact ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.ctl_of_views) (a ne) b, congrArg KeepsReady.ReadyView.cpl (a ne)⟩

/-- Only the processor component of the gate invariant is needed before the step preamble.
The generated debug check may raise a fault. On success its CPL agrees with the source. -/
theorem step_processor_ctl_of_fetch (tsc : BitVec 64) (pf : Bool) (s u : KernelState)
    (ready : VM.ProcessorReady s) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    (∀ q : KernelState, ctlView q = ctlView s → q.CPL = s.CPL →
      ∀ r t, Fetch_And_Execute.run q = some (r, t) → NotEnded r → ctlView t = ctlView q) →
    X86.Machine.step s (Attempt.translation pf) Attempt.delivery = some (.next u) →
    ctlView u = ctlView s := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro fetch step
  unfold X86.Machine.step at step
  cases ran : X86.Helpers.Step.run s with
  | none => rw [ran] at step; cases step
  | some result =>
    obtain ⟨r, t⟩ := result
    rw [ran] at step
    cases r with
    | error e => cases e <;> cases step
    | ok _ =>
      cases step
      have gd : s.DR7.GD = 0 := by rw [ready.debug.value]; decide
      let s0 := resetStepFields s
      have gd0 : s0.DR7.GD = 0 := gd
      have msr0 : s0.«MSRLIST::In_Process» = false := ready.msr
      unfold X86.Helpers.Step at ran
      simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
        partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
        X86.Default_Error_Code.assign, x86_runtime, pure_bind] at ran
      apply Eq.trans (b := ctlView s0) _ rfl
      refine (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.pkeeps_bind_at) (fun r1 t1 h ne =>
        (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.pkeeps_tryCatch_at) ?_ ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.pkeeps_step_handler) tsc pf s.Event_Blocked.MOVSS_BLOCKING)
          (fun _ _ => rfl) gd0 msr0 h ne)
        (fun _ => pkeeps_liftTotal _ (fun _ _ _ => rfl)) gd0 ran (notEnded_ok _)
      intro r2 t2 inside ne2
      let s1 : KernelState := { s0 with
        Current_Event := .No_Event
        Event_Blocked := { s0.Event_Blocked with STI_BLOCKING := false } }
      have v1 : ctlView s1 = ctlView s := by
        simp only [s1, s0, resetStepFields, ctlView, ready.event]
      have async : (Handle_Asynchronous_Event (σ := KernelData)).run s0 = (.ok false, s1) :=
        (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.handleAsync_noEvent) tsc pf (s := s0) ready.event
      rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ async)] at inside
      have active : s1.Thread_Status = .THREAD_ACTIVE := ready.active
      simp only [Bool.not_false, ↓reduceIte, partialSpecM_get_bind_run, active] at inside
      rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (inPVIMode_run s1 ready.cr4)),
        partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (inVMEMode_run s1 ready.cr4))] at inside
      have vif : X86.RFLAGS.VIF.run s1 = (.ok (BitVec.extractLsb' 19 1 s.RFLAGS), s1) := rfl
      have vip : X86.RFLAGS.VIP.run s1 = (.ok (BitVec.extractLsb' 20 1 s.RFLAGS), s1) := rfl
      rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ vif),
        partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ vip)] at inside
      simp only [HOr.hOr, OrOp.or, strictOr, HAnd.hAnd, AndOp.and, strictAnd,
        Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at inside
      cases hit : (Check_Debug_Traps s.Branch_Taken).run s1 with
      | mk res s2 =>
        cases res with
        | error err =>
          have lifted : (liftTotal (Check_Debug_Traps s.Branch_Taken)).run s1 = some (.error err, s2) := congrArg some hit
          rw [partialSpecM_bind_run_error _ _ lifted] at inside
          obtain ⟨hr, ht⟩ := Prod.mk.inj (Option.some.inj inside)
          subst r2
          subst t2
          exact (debug_views tsc _ s1 s2 gd _ ne2 hit).1.trans v1
        | ok val =>
          rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hit)] at inside
          obtain ⟨v2, cpl⟩ := debug_views tsc _ s1 s2 gd _ (notEnded_ok val) hit
          have rf : (X86.RFLAGS.setRF 0b0).run s2 =
              (.ok (), {s2 with RFLAGS := X86.Runtime.setSlice s2.RFLAGS 16 1 0b0}) := rfl
          rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ rf)] at inside
          simp only [partialSpecM_modify_bind_run] at inside
          let q := {s2 with RFLAGS := X86.Runtime.setSlice s2.RFLAGS 16 1 0b0, Repeat_String_RF_Pending := false}
          have vq : ctlView q = ctlView s := v2.trans v1
          have hgd := dr7_gd_of_ctlView vq gd
          have fr := fetch q vq cpl
          have tailStep := (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.pkeeps_step_postFetch) tsc s.Event_Blocked.MOVSS_BLOCKING
          cases mov : s.Event_Blocked.MOVSS_BLOCKING <;>
            simp only [mov, Bool.false_eq_true, ite_false, ite_true] at tailStep inside <;>
            exact ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.pkeeps_bind_at) (s := q) fr (fun _ => tailStep) hgd inside ne2).trans vq

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
