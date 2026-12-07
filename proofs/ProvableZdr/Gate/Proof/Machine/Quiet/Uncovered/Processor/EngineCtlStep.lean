import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsLstarStep
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Helpers X86.Machine X86.Runtime X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs
open scoped X86.Runtime.Syntax

private def withLstar (v : KeepsReady.ReadyView) (lstar : Bits 64) : CtlView :=
  ⟨v.efer, v.cr0, v.cr4, v.dr7, v.vmx, v.smm, v.currentEvent, v.aet, v.thread, v.msr,
   v.xcr0, v.pat, v.mtrrDefType, v.mtrrFixed, v.mtrrBase, v.mtrrMask, v.smrrBase, v.smrrMask, lstar⟩

private theorem ctl_of_views {s t : KernelState} (ready : KeepsReady.readyView t = KeepsReady.readyView s)
    (lstar : t.IA32_LSTAR = s.IA32_LSTAR) : ctlView t = ctlView s :=
  by
    change withLstar (KeepsReady.readyView t) t.IA32_LSTAR = withLstar (KeepsReady.readyView s) s.IA32_LSTAR
    rw [ready, lstar]

private def PKeepsM {α : Type} (m : PartialSpecM X86.Exception KernelState α) : Prop :=
  ∀ s r t, s.DR7.GD = 0 → s.«MSRLIST::In_Process» = false → m.run s = some (r, t) → NotEnded r →
    ctlView t = ctlView s

private theorem msr_of_ctlView {s t : KernelState} (h : ctlView t = ctlView s) :
    t.«MSRLIST::In_Process» = s.«MSRLIST::In_Process» := congrArg CtlView.msr h

private theorem pkeeps_tryCatch_at {α : Type} {m : PartialSpecM X86.Exception KernelState α}
    {h : Error X86.Exception → PartialSpecM X86.Exception KernelState α} {s t : KernelState}
    {r : Except (Error X86.Exception) α}
    (hm : ∀ r1 t1, m.run s = some (r1, t1) → NotEnded r1 → ctlView t1 = ctlView s)
    (hh : ∀ e, PKeepsM (h e)) (hend : PPassesEnd h) (hgd : s.DR7.GD = 0)
    (hmsr : s.«MSRLIST::In_Process» = false)
    (hrun : (tryCatch m h).run s = some (r, t)) (hne : NotEnded r) : ctlView t = ctlView s := by
  cases hmr : m.run s with
  | none =>
    simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
      ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at hrun
    change Option.bind (m.run s) _ = _ at hrun
    rw [hmr] at hrun; cases hrun
  | some p =>
    rcases p with ⟨r1, t1⟩
    cases r1 with
    | ok a =>
      have hc1 := hm _ t1 hmr (notEnded_ok a)
      have h1 := partialSpecM_tryCatch_run m h hmr
      rw [h1] at hrun
      have ht : t = t1 := (congrArg Prod.snd (Option.some.inj hrun)).symm
      rw [ht]; exact hc1
    | error e =>
      have h1 := partialSpecM_tryCatch_run_error m h hmr
      rw [h1] at hrun
      have notEnd : NotEnded (.error e : Except (Error X86.Exception) α) := by
        intro b eq
        cases eq
        have e2 : some (r, t) = some (.error (.executionEnded b), t1) := hrun.symm.trans (hend b t1)
        simp only [Option.some.injEq, Prod.mk.injEq] at e2
        exact hne b e2.1
      have hc1 := hm _ t1 hmr notEnd
      exact (hh e t1 r t (dr7_gd_of_ctlView hc1 hgd) ((msr_of_ctlView hc1).trans hmsr) hrun
        hne).trans hc1

private theorem pkeeps_bind_at {ε α β : Type} {m : PartialSpecM ε KernelState α}
    {f : α → PartialSpecM ε KernelState β} {s t : KernelState} {r : Except (Error ε) β}
    (hm : ∀ r1 t1, m.run s = some (r1, t1) → NotEnded r1 → ctlView t1 = ctlView s)
    (hf : ∀ a, PKeeps (f a)) (hgd : s.DR7.GD = 0)
    (hrun : (m >>= f).run s = some (r, t)) (hne : NotEnded r) : ctlView t = ctlView s := by
  cases hmr : m.run s with
  | none =>
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind] at hrun
    change Option.bind (m.run s) _ = _ at hrun
    rw [hmr] at hrun; cases hrun
  | some p =>
    rcases p with ⟨r1, t1⟩
    cases r1 with
    | error e =>
      rw [partialSpecM_bind_run_error _ _ hmr] at hrun
      have hr : r = .error e := (congrArg Prod.fst (Option.some.inj hrun)).symm
      have hc1 := hm _ t1 hmr (fun b eq => hne b (by rw [hr]; cases eq; rfl))
      have ht : t = t1 := (congrArg Prod.snd (Option.some.inj hrun)).symm
      rw [ht]; exact hc1
    | ok a =>
      have hc1 := hm _ t1 hmr (notEnded_ok a)
      rw [partialSpecM_bind_run _ _ hmr] at hrun
      exact (hf a t1 r t (dr7_gd_of_ctlView hc1 hgd) hrun hne).trans hc1

private theorem pkeeps_step_handler (tsc : BitVec 64) (pf : Bool) (movss : Bool) (exc : Error X86.Exception) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    PKeepsM (match exc with
      | .raised (.Exception_Taken _) => do
        X86.Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
        modify ({ · with Repeat_String_Operation := false })
        modify ({ · with Repeat_String_RF_Pending := false })
        modify ({ · with «MSRLIST::In_Process» := false })
      | .raised (.Exception_Info e) => do
        Handle_Exception e.vector e.linear_address e.error_code
        X86.Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
        modify ({ · with Repeat_String_Operation := false })
        modify ({ · with Repeat_String_RF_Pending := false })
        modify ({ · with «MSRLIST::In_Process» := false })
        if movss then
          X86.Runtime.liftTotal (Clear_Debug_Traps)
      | .raised (.Instruction_Ended _) => pure ()
      | _ => throw exc : PartialSpecM X86.Exception KernelState Unit) := by

  intro s r t gd msr run ne
  exact ctl_of_views
    ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.pkeeps_step_handler)
      tsc pf movss exc s r t gd msr run ne)
    ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsLstarStep ProvableZdr.Gate.Proof.Census.KeepsLstar.Step.pkeeps_step_handler)
      tsc pf movss exc s r t run)

private theorem pkeeps_step_postFetch (tsc : BitVec 64) (movss : Bool) :
    letI : X86.Machine.Bindings := profBindings tsc
    PKeeps (do
      if movss then
        X86.Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
      if (not (← get).Branch_Taken and not (← get).Repeat_String_Operation and not (← get).«MSRLIST::In_Process») then
        X86.Runtime.liftTotal (RIP.assign (← get).Next_IP)
        if (not (← X86.Runtime.liftTotal (In_64Bit_Mode))) then
          let original := (← get).RIP
          let updated := assignSlice original 32 32 (← Std.Bits.Zero 32)
          modify ({ · with RIP := updated }) : PartialSpecM X86.Exception KernelState Unit) := by

  intro s r t gd run ne
  exact ctl_of_views
    ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsReadyStep ProvableZdr.Gate.Proof.Census.KeepsReady.Step.pkeeps_step_postFetch)
      tsc movss s r t gd run ne)
    ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsLstarStep ProvableZdr.Gate.Proof.Census.KeepsLstar.Step.pkeeps_step_postFetch)
      tsc movss s r t run)

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
