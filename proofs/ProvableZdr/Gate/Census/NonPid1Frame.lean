import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Full-context non-PID-1 step frame for forward stack-alignment induction

Proves `NonPid1Frame s u` for every accepted engine step that is NOT a selected PID-1 instruction
(`run_other`, `schedule`, `reply`, `resume`, `reapExternal`, `trigger`, `network`):
* `callStack` is unchanged (`stackChange = .keep`);
* every carried PID-1 syscall entry at `u` was already carried at `s`;
* every visible PID-1 context (`Control.scrubContext u = some ctx`) was either already visible
  at `s`, or equals `entry.complete v` (full `ThreadContext`, including `%rsp` and `%r12`) for an
  entry carried at `s`. -/

namespace ProvableZdr.Gate.Proof.Census
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess CallSetup

/-- Exact bundle of the 5 handler-walk leaves in `Proof/Machine/Pid1Phase.lean`
(`handler_kept`, `exit_kept`, `exec_kept`, `start_kept`, `resume_kept`).
Taking them as an explicit structure keeps this file independent of
their proofs in `Pid1Phase.lean`. -/
structure Pid1HandlerPremises : Prop where
  handler_kept : ∀ {h s w answers t r}, Invariant installed h s w → MachineInv s →
    ∀ {call : KernelData.PendingSyscall s.external t},
      s.external.pendingSyscall? t = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      Coverage.Handled s r ∧ (t = pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack)
  exit_kept : ∀ {h s w answers t task work r}, Invariant installed h s w → MachineInv s →
    s.external.current = some t → s.external.task? t = some task → task.phase = .exiting work →
    Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r →
    Coverage.Handled s r ∧ (t = pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack)
  exec_kept : ∀ {h s w answers t task r}, Invariant installed h s w → MachineInv s →
    s.external.current = some t → s.external.task? t = some task → task.phase = .exec →
    Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) = .ok r →
    Coverage.Handled s r
  start_kept : ∀ {h s w answers t task context address result},
    Invariant installed h s w → MachineInv s →
    s.external.current = some t → s.external.task? t = some task →
    task.phase = .starting context address →
    Syscalls.run s.external answers (Syscalls.Clone.start address) (Engine.cpuInfo P) = .ok result →
    Coverage.Kept s.external result.kernel ∧ Files.DeliveryReady result.kernel
  resume_kept : ∀ {h s w tid answers r}, Invariant installed h s w → MachineInv s →
    Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r →
    Coverage.Kept s.external r.kernel ∧
      ∀ new, r.kernel.task? pid1 = some new → new.phase = .user →
        ∃ old, s.external.task? pid1 = some old ∧ old.phase = .user

/-! ### Full-register preservation across `SyscallEntry.complete` and `Engine.deliverSignals` -/

theorem syscallComplete_rip (entry : SyscallEntry) (v : BitVec 64) :
    (entry.complete v).RIP = entry.returnPoint.rip := rfl

theorem syscallComplete_rsp (entry : SyscallEntry) (v : BitVec 64) :
    (entry.complete v).get .rsp = entry.context.get .rsp := by
  simp only [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]
  exact Vector.getElem_set_ne _ _ (by decide)

private theorem fatal_capture {s u : KernelState} {pid status es emitted forced}
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  rw [Files.fatal_delivery_eq] at step
  change (match Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    rw [result] at step
    cases step
    rfl

private theorem finish_capture {s u : KernelState} {es out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es none =
      .next u out) : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
  rw [Files.finish_signal_eq] at ran
  cases ran
  rfl

private theorem finish_wake_capture {s u : KernelState} {t es out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es none = .next u out) :
    Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
  have same := finish_capture ran
  exact same

private theorem delivery_up_to_capture {p : Machine.Platform} (fuel : Nat) {s u : KernelState}
    {t es out growth} (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es none growth = .next u out) :
    Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake_capture ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake_capture ran
    rename_i task isTask
    split at ran <;> try exact finish_wake_capture ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    obtain ⟨_, next⟩ := Files.dequeue_signal_frame (info := info) ready isTask
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es none growth =
        .next u out) : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s :=
      ih (s := {s with external := k}) next later
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores, ignored] at notIgnored
      simp only [isDefault, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
        Step.Result.next u out at ran
      by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left protected_] at ran
        exact retry ran
      · rw [ite_eq_right protected_] at ran
        cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact fatal_capture (s := {s with external := k}) ran

private theorem default_delivery_capture {p : Machine.Platform} {s u : KernelState} {t es out growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es none growth = .next u out) :
    Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
  unfold Engine.deliverSignals at ran
  have inner : ∀ {result : Step.Result}, Rseq.onUserReturn t result = .next u out →
      (∀ {v emitted}, result = .next v emitted →
        Machine.ThreadContext.capture v = Machine.ThreadContext.capture s) →
      Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
    intro result run preserve
    cases result with
    | next v emitted =>
      have base := preserve rfl
      simp only [Rseq.onUserReturn] at run
      split at run
      · rename_i why _
        cases why <;> contradiction
      · cases run
        exact base
    | _ => cases run
  apply inner ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;>
      first | exact delivery_up_to_capture _ ready dispatch | exact finish_capture dispatch
  · exact finish_capture dispatch

private theorem resumed_ready_local (s : KernelState) {k : KernelData} (ready : Files.DeliveryReady k)
    (c : KernelData.PendingSyscall k pid1) (v : BitVec 64) :
    Files.DeliveryReady (Engine.resumeSyscall { s with external := k } c
      (Engine.returnFromSyscall c.entry v)).external := by
  refine ⟨ready.root, ?_, ready.actions⟩
  change ((k.setTask pid1 { c.task with phase := .user }).task? pid1).map Task.process = some ⟨1⟩
  rw [task?_setTask]
  simp only [beq_self_eq_true, ↓reduceIte, Option.map_some]
  have h1 := ready.init
  rw [TaskAt.lookup c.toTaskAt, Option.map_some] at h1
  exact h1

private theorem capture_install_eq (ctx : Machine.ThreadContext) (s : KernelState) :
    Machine.ThreadContext.capture (ctx.install s) = ctx := by
  cases ctx; rfl

private theorem complete_live_capture {s u : KernelState} {r : Syscalls.Result} {es}
    (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ context fp, r.outcome ≠ .restores context fp)
    (noExec : ∀ entry stack, r.outcome ≠ .executes entry stack)
    (ran : Engine.completeSyscall P s pid1 r = .next u es) (selected : Control.selected u) :
    ∃ task entry v, r.kernel.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Machine.ThreadContext.capture u = entry.complete v := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    -- A restart code stops at a gap (the environment's for a clone restart, otherwise a feature gap).
    all_goals try (exfalso; revert ran; (repeat' split) <;> simp; done)
    cases caller : r.kernel.pendingSyscall? pid1 with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      have hcap := default_delivery_capture (resumed_ready_local s ready c value) ran
      have hinst : Machine.ThreadContext.capture
          (Engine.resumeSyscall {s with external := r.kernel} c
            (Engine.returnFromSyscall c.entry value)) = c.entry.complete value := by
        unfold Engine.resumeSyscall Engine.returnFromSyscall
        exact capture_install_eq (c.entry.complete value) {s with external := r.kernel}
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup c
      exact ⟨c.task, c.entry, value, found, phase, hcap.trans hinst⟩
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran; exact (Option.some_ne_none pid1 selected.1.symm).elim
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran; exact (Option.some_ne_none pid1 selected.1.symm).elim
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i guard
    cases ran
    have current : r.kernel.current = some pid1 := selected.1
    simp [current] at guard
  | executes entry stack => exact (noExec entry stack out).elim
  | restores context fp => exact (noRestore context fp out).elim

/-! ### Unified non-PID-1-instruction frame (full `ThreadContext`) -/

/-- For every accepted step that is NOT a selected PID-1 instruction, `callStack` is unchanged,
every carried syscall entry at `u` was already carried at `s`, and every visible context of `u`
was either already visible at `s` or is `entry.complete v` for an entry carried at `s`. -/
structure NonPid1Frame (s u : KernelState) : Prop where
  carries : ∀ task entry, u.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    ∃ old, s.external.task? pid1 = some old ∧ Coverage.Carries old.phase entry
  visible : ∀ ctx, Control.scrubContext u = some ctx →
    Control.scrubContext s = some ctx ∨
      ∃ old entry v, s.external.task? pid1 = some old ∧ Coverage.Carries old.phase entry ∧
        ctx = entry.complete v

private theorem nonPid1Frame_of_kept_other {s u : KernelState}
    (kept : Coverage.Kept s.external u.external) (other : s.external.current ≠ some pid1) :
    NonPid1Frame s u := by
  refine ⟨?_, ?_⟩
  · intro task entry found hc
    obtain ⟨old, was, hp⟩ := kept.saved task found
    exact ⟨old, was, hc.of_kept hp⟩
  · intro ctx hsc
    cases hlu : u.external.task? pid1 with
    | none => simp [Control.scrubContext, hlu] at hsc
    | some task =>
      cases hph : task.phase with
      | user =>
        by_cases hcur : u.external.current = some pid1
        · exact (other (kept.selected hcur)).elim
        · simp [Control.scrubContext, hlu, hph, hcur, guard, bind, Option.bind] at hsc
      | parked saved =>
        have heq : saved = ctx := by
          simpa [Control.scrubContext, hlu, hph, bind, Option.bind, pure] using hsc
        subst heq
        obtain ⟨old, was, hp⟩ := kept.saved task hlu
        rw [hph] at hp
        rcases hp with same | ⟨entry, v, hc, rfl⟩
        · left; simp [Control.scrubContext, was, same, bind, Option.bind, pure]
        · right; exact ⟨old, entry, v, was, hc, rfl⟩
      | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
        simp [Control.scrubContext, hlu, hph, bind, Option.bind] at hsc

private theorem nonPid1Frame_run_other {h s w u es inputs} (_inv : Invariant installed h s w)
    (mi : MachineInv s) (idle : ¬ Control.selected s)
    (step : Engine.step P s (.run inputs) = .next u es) : NonPid1Frame s u := by
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  have process := mi.pid1.pid1Process
  have actions := mi.defaultActions
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      have other : tid ≠ pid1 := by
        rintro rfl
        refine idle ⟨curr, ?_⟩
        rw [TaskAt.lookup task.toTaskAt]
        simpa using task.user
      have notCurrent : s.external.current ≠ some pid1 := by
        rw [curr]; exact fun eq => other (Option.some.inj eq)
      refine nonPid1Frame_of_kept_other ?_ notCurrent
      cases ran : Attempt.run P s task inputs with
      | completed next =>
        rw [ran] at step; cases step
        exact Coverage.Kept.attempt platform inputs task (.inl ran)
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          exact (Coverage.Kept.attempt platform inputs task (.inr (.inl ran))).trans
            ⟨Coverage.Pid1Kept.setTask _ tid _ (fun eq => (other eq).elim), id⟩
      | trap fault next =>
        simp only [ran] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          have prior := Coverage.Kept.attempt platform inputs task (.inr (.inr ⟨_, ran⟩))
          obtain ⟨root, groups, threads⟩ :=
            Files.attempt_processes platform inputs task (.inr (.inr ⟨fault, ran⟩))
          apply prior.trans
          apply Coverage.Kept.trapped_default ref (root.trans process.rootNamespace) _ _ step
          · obtain ⟨t, found, group, _, _⟩ := process.task
            apply Option.map_eq_some_iff.mp
            rw [threads, found, Option.map_some, group]
          · intro p present sig
            have before : s.external.process? ref.task.process = some p := by
              simpa only [KernelData.process?, groups] using present
            rcases actions _ _ before sig with default | ignored
            · simp [Engine.forcedHandler, default]
            · simp [Engine.forcedHandler, ignored]
      | reject | gap => rw [ran] at step; contradiction

/-- When PID 1 has `scrubContext s = none`, a `.schedule` decision cannot make PID 1 selected
in user mode: switching to PID 1 only enters `.user` from `.parked` (or `.interrupted`, ruled out
by `mi.pid1Ctx.not_interrupted`), and switching to another task leaves `current ≠ some pid1`. -/
private theorem schedule_not_selected_of_scrub_none {h s w u es tid}
    (_inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es)
    (hnone : Control.scrubContext s = none) :
    ¬ Control.selected u := by
  intro selU
  obtain ⟨_, procs⟩ := mi.procs
  obtain ⟨t1, found1, t1Group, _, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨p1, p1Found, p1Live, _, _⟩ := mi.pid1.pid1Process.group
  have groupLives1 : (s.external.process? t1.process).bind (·.groupExit) = none := by
    rw [t1Group, p1Found]; exact p1Live
  have step' := step
  simp only [Engine.step, procs.noNotification, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ite_false] at step'
  unfold Engine.schedule at step'
  simp only [Id.run] at step'
  cases ref : s.external.taskAt? tid with
  | none => simp [ref] at step'
  | some refTask =>
    simp only [ref] at step'
    have lookup : s.external.task? tid = some refTask.task := TaskAt.lookup refTask
    by_cases curTid : (s.external.current == some tid) = true
    · rw [ite_eq_left curTid] at step'
      have same : u = s := by
        cases ph : refTask.task.phase <;> simp only [ph] at step' <;> try contradiction
        all_goals exact (Step.Result.next.inj step').1.symm
      rw [same] at selU
      have hlive := Control.activeContext selU.1 selU.2
      rw [hnone] at hlive; cases hlive
    · rw [ite_eq_right curTid] at step'
      by_cases busy : (refTask.task.phase == .exec &&
          ((s.external.process? refTask.task.process).bind (·.groupExit)).isNone &&
          !s.external.onlyThread tid refTask.task.process) = true
      · rw [ite_eq_left busy] at step'; contradiction
      · rw [ite_eq_right busy] at step'
        have readyS : Files.DeliveryReady s.external :=
          Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
        have finishCase (k : KernelData) (incoming : Option Machine.ThreadContext)
            (intr : Option (BitVec 64 × Syscalls.Errno))
            (hNoUser : tid = pid1 → incoming = none ∧ refTask.task.phase.isUser = false)
            (hkTid : k.task? tid = some refTask.task)
            (hRdy : Files.DeliveryReady k)
            (hf : (Id.run do
              let k := {k with current := some tid}
              if refTask.task.exitWork.isSome then return Step.Result.next {s with external := k} []
              if let some status := (s.external.process? refTask.task.process).bind (·.groupExit) then
                match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                    {s with external := k} refTask.task.process status [] false with
                | .next next events =>
                  if (next.external.task? tid).any (·.exitWork.isSome) then
                    return Step.Result.next {next with external.current := some tid} events
                  return Step.Result.next next events
                | result => return result
              match incoming with
              | none => return Step.Result.next {s with external := k} []
              | some context =>
                let k := k.setTask tid {refTask.task with phase := .user}
                return Engine.deliverSignals P {context.installUser s with external := k} tid [] intr) =
              .next u es) : False := by
          simp only [Id.run] at hf
          by_cases hex : refTask.task.exitWork.isSome = true
          · rw [ite_eq_left hex] at hf
            cases hf
            have htid : tid = pid1 := Option.some.inj selU.1
            subst htid
            have husr := selU.2
            change (k.task? pid1).any (fun t => t.phase.isUser) = true at husr
            rw [hkTid] at husr
            simp [(hNoUser rfl).2] at husr
          · rw [ite_eq_right hex] at hf
            cases hge : (s.external.process? refTask.task.process).bind (·.groupExit) with
            | some status =>
              simp only [hge] at hf
              by_cases htid : tid = pid1
              · subst htid
                cases Option.some.inj (lookup.symm.trans found1)
                rw [groupLives1] at hge; cases hge
              · cases hkp : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                    {s with external := {k with current := some tid}} refTask.task.process status [] false with
                | next next events =>
                  simp only [hkp] at hf
                  have tidProcNe : refTask.task.process ≠ .namespaceInit := by
                    rw [procs.leaders tid refTask.task lookup]
                    intro eqInit; apply htid; cases tid; exact congrArg Tid.mk (congrArg ProcessId.val eqInit)
                  have hInit : ∃ t, ({k with current := some tid} : KernelData).task? pid1 = some t ∧
                      t.process = .namespaceInit :=
                    Option.map_eq_some_iff.mp hRdy.init
                  have hkpEx := phaseExact_fatal_delivery hRdy.root hInit tidProcNe hkp
                  split at hf
                  · cases hf
                    exact htid (Option.some.inj selU.1)
                  · cases hf
                    exact hkpEx.2.2 (by simp [htid]) selU.1
                | _ => simp [hkp] at hf
            | none =>
              simp only [hge] at hf
              cases incoming with
              | none =>
                cases hf
                have htid : tid = pid1 := Option.some.inj selU.1
                subst htid
                have husr := selU.2
                change (k.task? pid1).any (fun t => t.phase.isUser) = true at husr
                rw [hkTid] at husr
                simp [(hNoUser rfl).2] at husr
              | some context =>
                by_cases htid : tid = pid1
                · cases (hNoUser htid).1
                · have hRdySet : Files.DeliveryReady
                      (({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}) := by
                    refine ⟨hRdy.root, ?_, hRdy.actions⟩
                    change Option.map Task.process
                      ((({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}).task? pid1) =
                      some .namespaceInit
                    rw [task?_setTask]; simp only [htid, Ne.symm htid, ↓reduceIte]; exact hRdy.init
                  have hdeliv := Coverage.Kept.default_delivery
                    (s := {context.installUser s with
                      external := ({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}})
                    hRdySet hf
                  exact htid (Option.some.inj (hdeliv.selected selU.1))
        have outgoingCase (incoming : Option Machine.ThreadContext)
            (intr : Option (BitVec 64 × Syscalls.Errno))
            (hNoUser : tid = pid1 → incoming = none ∧ refTask.task.phase.isUser = false)
            (hout : (Id.run do
              let mut kernel := s.external
              if let some current := kernel.current then
                let some task := kernel.task? current | return Step.Result.reject
                match task.phase with
                | .user =>
                  let out := Machine.ThreadContext.capture s
                  if out.inShadow then return Step.Result.reject
                  if Machine.debugPending s then return Step.Result.gap (.feature "a pending debug trap")
                  if s.CPL != 3 then return Step.Result.reject
                  kernel := kernel.setTask current {Rseq.scheduleRefresh task with phase := .parked out}
                | .starting _ _ | .exiting _ | .exec => pure ()
                | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ =>
                  return Step.Result.reject
              let k := {kernel with current := some tid}
              if refTask.task.exitWork.isSome then return Step.Result.next {s with external := k} []
              if let some status := (s.external.process? refTask.task.process).bind (·.groupExit) then
                match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                    {s with external := k} refTask.task.process status [] false with
                | .next next events =>
                  if (next.external.task? tid).any (·.exitWork.isSome) then
                    return Step.Result.next {next with external.current := some tid} events
                  return Step.Result.next next events
                | result => return result
              match incoming with
              | none => return Step.Result.next {s with external := k} []
              | some context =>
                let k := k.setTask tid {refTask.task with phase := .user}
                return Engine.deliverSignals P {context.installUser s with external := k} tid [] intr) =
              .next u es) : False := by
          simp only [Id.run] at hout
          cases hcur : s.external.current with
          | none =>
            simp only [hcur] at hout
            exact finishCase s.external incoming intr hNoUser lookup readyS hout
          | some cid =>
            simp only [hcur] at hout
            cases hct : s.external.task? cid with
            | none => simp only [hct] at hout; contradiction
            | some ctask =>
              simp only [hct] at hout
              have cidNeTid : cid ≠ tid := fun eq => by simp [hcur, eq] at curTid
              cases cph : ctask.phase with
              | user =>
                simp only [cph] at hout
                split at hout <;> try contradiction
                split at hout <;> try contradiction
                split at hout <;> try contradiction
                have hcidNe1 : cid ≠ pid1 := by
                  rintro rfl
                  have hact : Control.selected s := ⟨hcur, by simp [hct, cph, Task.Phase.isUser]⟩
                  have hlive := Control.activeContext hact.1 hact.2
                  rw [hnone] at hlive; cases hlive
                let k' := s.external.setTask cid {Rseq.scheduleRefresh ctask with phase := .parked (Machine.ThreadContext.capture s)}
                exact finishCase k' incoming intr hNoUser
                  (by simp [k', task?_setTask, cidNeTid, Ne.symm cidNeTid, lookup])
                  ⟨readyS.root, by simp [k', task?_setTask, hcidNe1, Ne.symm hcidNe1, readyS.init], readyS.actions⟩
                  hout
              | starting _ _ | exiting _ | exec =>
                simp only [cph] at hout
                exact finishCase s.external incoming intr hNoUser lookup readyS hout
              | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
                simp only [cph] at hout; contradiction
        cases rph : refTask.task.phase with
        | parked pctx =>
          simp only [rph, pure_bind] at step'
          exact outgoingCase (some pctx) none (fun htid => by
            subst htid
            simp [Control.scrubContext, lookup, rph, bind, Option.bind, pure] at hnone) step'
        | starting _ _ | exiting _ | exec =>
          simp only [rph, pure_bind] at step'
          exact outgoingCase none none (fun _ => ⟨rfl, by simp [rph, Task.Phase.isUser]⟩) step'
        | blocked _ _ =>
          simp only [rph] at step'
          by_cases ext : ((s.external.process? refTask.task.process).bind (·.groupExit)).isSome = true
          · simp only [ext, ite_true, pure_bind] at step'
            exact outgoingCase none none (fun _ => ⟨rfl, by simp [rph, Task.Phase.isUser]⟩) step'
          · simp only [ext, ite_false] at step'; contradiction
        | interrupted entry code =>
          simp only [rph, pure_bind] at step'
          exact outgoingCase (some (entry.complete code.result)) (some (entry.context.get .rax, code))
            (fun htid => by
              subst htid
              exact (mi.pid1Ctx.not_interrupted lookup rph).elim) step'
        | user | syscall _ | trapped _ => simp only [rph] at step'; contradiction

private theorem nonPid1Frame_schedule {h s w u es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.schedule tid) = .next u es) :
    NonPid1Frame s u := by
  have hframe := Pid1Phase.schedule inv mi step
  refine ⟨?_, ?_⟩
  · intro task entry found hc
    obtain ⟨old, was, hp | ⟨_, hpark⟩⟩ := hframe.task task found
    · exact ⟨old, was, hc.of_kept hp⟩
    · rcases hc with h | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hpark] at h <;> cases h
  · intro ctx hsc
    cases hscS : Control.scrubContext s with
    | some ctxS =>
      have hsame := schedule_keeps_scrub inv mi step hscS
      rw [hsame] at hsc
      cases Option.some.inj hsc
      exact .inl rfl
    | none =>
      cases hlu : u.external.task? pid1 with
      | none => simp [Control.scrubContext, hlu] at hsc
      | some task =>
        cases hph : task.phase with
        | user =>
          by_cases hcur : u.external.current = some pid1
          · exact (schedule_not_selected_of_scrub_none inv mi step hscS
              ⟨hcur, by simp [hlu, hph, Task.Phase.isUser]⟩).elim
          · simp [Control.scrubContext, hlu, hph, hcur, guard, bind, Option.bind] at hsc
        | parked saved =>
          have heq : saved = ctx := by
            simpa [Control.scrubContext, hlu, hph, bind, Option.bind, pure] using hsc
          subst heq
          obtain ⟨old, was, hp | ⟨selS, _⟩⟩ := hframe.task task hlu
          · rw [hph] at hp
            rcases hp with same | ⟨entry, v, hc, rfl⟩
            · exfalso
              simp [Control.scrubContext, was, same, bind, Option.bind, pure] at hscS
            · right; exact ⟨old, entry, v, was, hc, rfl⟩
          · have hlive := Control.activeContext selS.1 selS.2
            rw [hscS] at hlive; cases hlive
        | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
          simp [Control.scrubContext, hlu, hph, bind, Option.bind] at hsc

private theorem nonPid1Frame_reply (handlers : Pid1HandlerPremises)
    {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    NonPid1Frame s u := by
  have completed {t : Tid} {r : Syscalls.Result} (curr : s.external.current = some t)
      (handled : Coverage.Handled s r)
      (noExec : t = pid1 → ∀ entry stack, r.outcome ≠ .executes entry stack)
      (done : Engine.completeSyscall P s t r = .next u es) : NonPid1Frame s u := by
    obtain ⟨kept, ready, noRestore⟩ := handled
    have after := Coverage.Kept.complete ready noRestore done
    by_cases self : t = pid1
    · subst self
      have htot := kept.trans after
      refine ⟨?_, ?_⟩
      · intro task entry found hc
        obtain ⟨old, was, hp⟩ := htot.saved task found
        exact ⟨old, was, hc.of_kept hp⟩
      · intro ctx hsc
        cases hlu : u.external.task? pid1 with
        | none => simp [Control.scrubContext, hlu] at hsc
        | some task =>
          cases hph : task.phase with
          | user =>
            by_cases hcur : u.external.current = some pid1
            · have husr : (u.external.task? pid1).any (fun t => t.phase.isUser) = true := by
                simp [hlu, hph, Task.Phase.isUser]
              have hact : Control.selected u := ⟨hcur, husr⟩
              have hcapEq : Machine.ThreadContext.capture u = ctx :=
                Option.some.inj ((Control.activeContext hact.1 hact.2).symm.trans hsc)
              obtain ⟨tMid, entry, v, fMid, phMid, hcap⟩ :=
                complete_live_capture ready noRestore (noExec rfl) done hact
              obtain ⟨old, was, hp⟩ := kept.saved tMid fMid
              rw [phMid] at hp
              have hc : Coverage.Carries old.phase entry :=
                Coverage.Carries.of_kept (new := .syscall entry) hp (.inl rfl)
              exact .inr ⟨old, entry, v, was, hc, hcapEq.symm.trans hcap⟩
            · simp [Control.scrubContext, hlu, hph, hcur, guard, bind, Option.bind] at hsc
          | parked saved =>
            have heq : saved = ctx := by
              simpa [Control.scrubContext, hlu, hph, bind, Option.bind, pure] using hsc
            subst heq
            obtain ⟨old, was, hp⟩ := htot.saved task hlu
            rw [hph] at hp
            rcases hp with same | ⟨entry, v, hc, rfl⟩
            · left; simp [Control.scrubContext, was, same, bind, Option.bind, pure]
            · right; exact ⟨old, entry, v, was, hc, rfl⟩
          | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
            simp [Control.scrubContext, hlu, hph, bind, Option.bind] at hsc
    · exact nonPid1Frame_of_kept_other (kept.trans after) (by rw [curr]; exact fun eq => self (Option.some.inj eq))
  rcases Coverage.reply_cases mi.seccomp step with ⟨idle, next, got, rfl⟩ | ⟨t, curr, branch⟩
  · exact nonPid1Frame_of_kept_other (Coverage.Kept.notify got) (by rw [idle]; exact fun eq => nomatch eq)
  · rcases branch with ⟨call, r, pending, ran, done⟩ | ⟨task, work, r, found, phase, ran, done⟩ |
        ⟨task, r, found, phase, ran, done⟩ | ⟨task, context, address, result, found, phase, ran, done⟩
    · obtain ⟨handled, noExec⟩ := handlers.handler_kept inv mi pending ran
      exact completed curr handled noExec done
    · obtain ⟨handled, noExec⟩ := handlers.exit_kept inv mi curr found phase ran
      exact completed curr handled noExec done
    · have other : t ≠ pid1 := by
        rintro rfl
        have saved := mi.pid1Ctx.2 task found
        rw [phase] at saved
        exact saved
      obtain ⟨kept, ready, noRestore⟩ := handlers.exec_kept inv mi curr found phase ran
      exact nonPid1Frame_of_kept_other (kept.trans (Coverage.Kept.complete ready noRestore done))
        (by rw [curr]; exact fun eq => other (Option.some.inj eq))
    · have other : t ≠ pid1 := by
        rintro rfl
        have saved := mi.pid1Ctx.2 task found
        rw [phase] at saved
        exact saved
      obtain ⟨kept, ready⟩ := handlers.start_kept inv mi curr found phase ran
      have started : Files.DeliveryReady
          (result.kernel.modifyTask t fun task => {task with phase := .user}) := by
        refine ⟨ready.root, ?_, ready.actions⟩
        rw [task?_modifyTask]
        split
        · rename_i eq; exact (other eq).elim
        · exact ready.init
      exact nonPid1Frame_of_kept_other
        ((kept.trans (Coverage.Kept.modifyTask _ _ _ (fun _ => Coverage.PhaseKept.user _))).trans
          (Coverage.Kept.default_delivery started done))
        (by rw [curr]; exact fun eq => other (Option.some.inj eq))

private theorem next_of_guard_local {guard : Bool} {result : Step.Result} {u events}
    (step : (if guard then .reject else result) = Step.Result.next u events) :
    result = .next u events := by
  cases guard <;> simp_all

private theorem nonPid1Frame_resume (handlers : Pid1HandlerPremises)
    {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    NonPid1Frame s u := by
  cases ran : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
  | error stop =>
    have result := step
    simp only [Engine.step] at result
    have body := next_of_guard_local (next_of_guard_local (next_of_guard_local result))
    rw [ran] at body
    cases stop <;> contradiction
  | ok r =>
    obtain ⟨rfl, _⟩ := accepted_resume_state ran step
    obtain ⟨kept, users⟩ := handlers.resume_kept inv mi ran
    refine ⟨?_, ?_⟩
    · intro task entry found hc
      obtain ⟨old, was, hp⟩ := kept.saved task found
      exact ⟨old, was, hc.of_kept hp⟩
    · intro ctx hsc
      cases hlu : r.kernel.task? pid1 with
      | none => simp [Control.scrubContext, hlu] at hsc
      | some task =>
        cases hph : task.phase with
        | user =>
          by_cases hcur : r.kernel.current = some pid1
          · have hcurS : s.external.current = some pid1 := kept.selected hcur
            obtain ⟨old, was, oldUsr⟩ := users task hlu hph
            have hactU : Control.selected {s with external := r.kernel} :=
              ⟨hcur, by simp [hlu, hph, Task.Phase.isUser]⟩
            have hactS : Control.selected s :=
              ⟨hcurS, by simp [was, oldUsr, Task.Phase.isUser]⟩
            have hcap : Machine.ThreadContext.capture {s with external := r.kernel} = ctx :=
              Option.some.inj ((Control.activeContext hactU.1 hactU.2).symm.trans hsc)
            left
            rw [← hcap]
            exact Control.activeContext hactS.1 hactS.2
          · simp [Control.scrubContext, hlu, hph, hcur, guard, bind, Option.bind] at hsc
        | parked saved =>
          have heq : saved = ctx := by
            simpa [Control.scrubContext, hlu, hph, bind, Option.bind, pure] using hsc
          subst heq
          obtain ⟨old, was, hp⟩ := kept.saved task hlu
          rw [hph] at hp
          rcases hp with same | ⟨entry, v, hc, rfl⟩
          · left; simp [Control.scrubContext, was, same, bind, Option.bind, pure]
          · right; exact ⟨old, entry, v, was, hc, rfl⟩
        | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
          simp [Control.scrubContext, hlu, hph, bind, Option.bind] at hsc

theorem nonPid1Frame_step (handlers : Pid1HandlerPremises)
    {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s) :
    NonPid1Frame s u ∧ stackChange ⟨s, d, u, es⟩ = .keep := by
  have hkeep : stackChange ⟨s, d, u, es⟩ = .keep := by
    cases hd : d with
    | run i =>
      unfold stackChange
      dsimp only
      rw [ite_eq_right]
      intro ⟨sel, _⟩
      exact notOwn i hd sel
    | _ => rfl
  refine ⟨?_, hkeep⟩
  cases hd : d with
  | run i => rw [hd] at step; exact nonPid1Frame_run_other inv mi (notOwn i hd) step
  | schedule tid => rw [hd] at step; exact nonPid1Frame_schedule inv mi step
  | reply answers => rw [hd] at step; exact nonPid1Frame_reply handlers inv mi step
  | resume tid answers => rw [hd] at step; exact nonPid1Frame_resume handlers inv mi step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => rw [hd] at step; exact (Pid1Phase.reapExternal inv mi step).elim
  | trigger file answers => rw [hd] at step; exact (Pid1Phase.trigger inv mi step).elim
  | network id event =>
    rw [hd] at step
    have view := congrArg EngineProjection.EngineSocketView.machine
      (EngineProjection.network_view step)
    change EngineProjection.withoutNetworkObjects u =
      EngineProjection.withoutNetworkObjects s at view
    have htask : u.external.task? pid1 = s.external.task? pid1 := by
      have h := congrArg (fun z : KernelState => z.external.tasks.get? pid1) view
      simpa [EngineProjection.withoutNetworkObjects, KernelData.task?] using h
    have hscEq : Control.scrubContext u = Control.scrubContext s :=
      scrubContext_network step
    refine ⟨?_, fun ctx hsc => .inl (hscEq ▸ hsc)⟩
    intro task entry found hc
    exact ⟨task, htask ▸ found, hc⟩

end ProvableZdr.Gate.Proof.Census
