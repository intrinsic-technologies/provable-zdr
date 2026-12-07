import ProvableZdr.Gate.Proof.Sub.GenModel.ControlFrame
import ProvableZdr.Gate.Proof.Invariant

/-! # Readiness facts for the host-controls induction

* `userStepControls`: a user-mode generated step from a processor ready to step keeps the
  loader's controls (`UserStepControls`). It is `generatedControlFrame` with the
  readiness it actually uses: `CPL = 3` and `ReadyToStepCore`.
* `runCorePid1`: PID 1 is ready to step at each of its run edges (
  `RunCorePid1`), given readiness inside a certified crypto call (`RunCorePid1Crypto`). A run edge
  selects PID 1 in user execution, so the machine control gives a gate instruction, whose
  mid-REP readiness is the core, or a live crypto call.
* `runCorePid1Crypto`: the crypto premise, from the certificate's `ready` field
  (`CertifiedInvocation.ready`); with it, `runCorePid1 runCorePid1Crypto` has no premise. -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUserProofs.Generated.Frame

/-- **`UserStepControls`**: a user-mode generated step from a processor ready to step keeps the
loader's controls, read under any template. -/
theorem userStepControls (template : Machine.ThreadContext) (tsc : BitVec 64) (present : Bool)
    (before after : KernelState) (bits : List Bool) (hcpl : before.CPL = 3)
    (hcore : X86Proofs.ReadyToStepCore before)
    (hc : HostControls template before (Machine.initialState P {}))
    (hstep : letI : X86.Machine.Bindings := attemptBindings P tsc
      X86.Machine.step (attemptState before bits) (Attempt.translation present) Attempt.delivery =
        some (.next after)) :
    HostControls template after before := by
  have hb : ctl P1 before = P1.c := ctl_of_hostControls (T := tmpl0) (c := P1.c) template hc
  have hs : ctl P1 (attemptState before bits) = P1.c := hb
  have hr : X86Proofs.ReadyToStepCore (attemptState before bits) :=
    readyToStepCore_attemptState hcore bits
  have ht := attempt_step_controls tsc present (attemptState before bits) after hr hs hcpl hstep
  exact hostControls_of_ctl (T := tmpl0) (c := P1.c) template (ht.trans hb.symm)

/-- A task in user execution that is PID 1 is the machine control's selected task. -/
theorem selected_of_userExecution {s : KernelState} (ex : KernelData.UserExecution s.external pid1) :
    Control.selected s := by
  refine ⟨ex.selected, ?_⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ex.present
  have task : ex.toTaskAt.task = t := Option.some.inj ((Option.some_get ex.present).trans ht)
  have user : ex.toTaskAt.task.phase.isUser = true := ex.user
  rw [ht, Option.any_some, ← task]
  exact user

/-- A run edge of the current task runs a task in user execution. -/
theorem run_userExecution {s u : KernelState} {i es} {tid : Tid}
    (current : s.external.current = some tid) (ran : Engine.step P s (.run i) = .next u es) :
    ∃ ex, s.external.userExecution? tid = some ex := by
  simp only [Engine.step] at ran
  split at ran
  · cases ran
  rw [current] at ran
  dsimp only at ran
  split at ran
  · cases ran
  · rename_i ex found
    exact ⟨ex, found⟩

/-- **`RunCorePid1Crypto`**: PID 1 selected inside a live certified crypto call is ready to step
(`runCorePid1Crypto`). -/
def RunCorePid1Crypto : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
    Control.LiveCrypto h s → Control.selected s → X86Proofs.ReadyToStepCore s

/-- **`RunCorePid1`**, from `RunCorePid1Crypto`: PID 1 is ready to step at each of its run edges.
Outside crypto code this is the gate instruction's mid-REP readiness. -/
theorem runCorePid1 (crypto : RunCorePid1Crypto) {h s w i u es}
    (inv : Invariant installed h s w) (current : s.external.current = some pid1)
    (ran : Engine.step P s (.run i) = .next u es) : X86Proofs.ReadyToStepCore s := by
  obtain ⟨ex, found⟩ := run_userExecution current ran
  have ex' : KernelData.UserExecution s.external pid1 := ex
  have active := selected_of_userExecution ex'
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have mid := gate.mid i
    letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
    letI := Attempt.translation i.pageFaultPresent
    letI := Attempt.delivery
    letI := LinuxUserProofs.memoryModel i.tsc i.pageFaultPresent
    exact X86Proofs.ReadyMidRep.readyToStepCore mid
  · exact crypto inv live active

/-- **`RunCorePid1Crypto`**: the live call's certificate makes PID 1, selected in user execution,
ready to step (`CertifiedInvocation.ready`). -/
theorem runCorePid1Crypto : RunCorePid1Crypto := by
  intro h s w _inv live active
  obtain ⟨_, _, _, _, _, _, _, c, _, _, r, _, _, liveAt⟩ := live
  have phase : (s.external.task? pid1).map Task.phase = some .user := by
    have u := active.2
    cases ht : s.external.task? pid1 with
    | none => simp [ht] at u
    | some t =>
      rw [ht] at u
      have isUser : t.phase.isUser = true := by simpa using u
      have user : t.phase = .user := by
        cases tag : t.phase <;>
          first | rfl | (rw [tag] at isUser; simp [Task.Phase.isUser] at isUser)
      simp [user]
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  exact c.ready liveAt active.1 phase

/-- **`RunCorePid1`** with no premise: PID 1 is ready to step at each of its run edges. -/
theorem runCorePid1_proved {h s w i u es} (inv : Invariant installed h s w)
    (current : s.external.current = some pid1) (ran : Engine.step P s (.run i) = .next u es) :
    X86Proofs.ReadyToStepCore s :=
  runCorePid1 runCorePid1Crypto inv current ran

end ProvableZdr.Gate.Proof.Sub.GenModel
