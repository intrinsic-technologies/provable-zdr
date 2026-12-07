import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.MachineProcsSteps
import ProvableZdr.Gate.Proof.AttestSiteEmission
import ProvableZdr.Gate.Proof.Files.AttemptProcesses
import ProvableZdr.Gate.Proof.Files.FatalStep
import ProvableZdr.Gate.Proof.Files.ResumeSource
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Non-emitting parent turns at non-launch sites

At any site other than `.launch`, `MachineInv` eliminates network, timer trigger, external reap,
PID-1 instruction runs (`Attempt.run`), and PID-1 schedules from `Emitting`:

* `trigger` and `reapExternal` reject from `mi.timers` and `mi.procs`.
* PID 1's `.run` cannot trap to `.next` because default/ignored dispositions (`mi.defaultActions`)
  force `Exit.fatal .namespaceInit`, which stops at `checkInitExit` in the root namespace; a
  completed or `SYSCALL` run emits no events, makes no call and keeps `nsmRequests`.
* PID 1's `.schedule` emits no events (PID 1 is live with no pending signals or exit work and no
  interrupted call), makes no call and keeps `nsmRequests`.

Every emitting step at a non-launch site is therefore a PID-1 `.reply` or `.resume`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The accepted non-network decisions at any site other than `.launch` belong to PID 1. -/
inductive ParentTurn (s : KernelState) : Decision → Prop where
  | run (inputs) (current : s.external.current = some pid1) : ParentTurn s (.run inputs)
  | reply (answers) (current : s.external.current = some pid1) : ParentTurn s (.reply answers)
  | schedule : ParentTurn s (.schedule pid1)
  | resume (answers) : ParentTurn s (.resume pid1 answers)

theorem parent_turn {h s d u es} {targetSite : Site} (other : targetSite ≠ .launch)
    (mi : MachineInv s) (net : NetworkDecision d = false)
    (site : gateSite h s d = targetSite) (step : Engine.step P s d = .next u es) :
    ParentTurn s d := by
  have parent {tid} (active : actor s d = some tid) : tid = pid1 := by
    apply Classical.byContradiction
    intro neq
    have hneq : (tid != pid1) = true := bne_iff_ne.mpr neq
    have : gateSite h s d = .launch := by simp [gateSite, active, hneq]
    exact other (site.symm.trans this)
  obtain ⟨_, procs⟩ := mi.procs
  cases d with
  | network => contradiction
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    rw [VM.engine_reap_noExternalZombie pid (Procs.no_external_zombie procs.parents mi.pid1.pid1Process)] at step
    contradiction
  | schedule tid =>
    obtain rfl := parent (tid := tid) rfl
    exact .schedule
  | resume tid answers =>
    obtain rfl := parent (tid := tid) rfl
    exact .resume answers
  | reply answers =>
    cases current : s.external.current with
    | none => simp [Engine.step, current, procs.noNotification] at step
    | some tid => exact .reply answers (current.trans (congrArg some (parent current)))
  | run inputs =>
    cases current : s.external.current with
    | none => simp [Engine.step, current, procs.noNotification] at step
    | some tid => exact .run inputs (current.trans (congrArg some (parent current)))

private theorem generated_nsmRequests {k u : KernelData} (frame : Files.GeneratedExternal k u) :
    u.drivers.nsmRequests = k.drivers.nsmRequests := by
  obtain ⟨b, change⟩ := frame.changes
  rcases change with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl

private theorem cow_nsmRequests {k u : KernelData} {tid trap}
    (ran : Attempt.repairWrite? k tid trap = some u) : u.drivers.nsmRequests = k.drivers.nsmRequests := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := ran
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copy
  rfl

private theorem stack_nsmRequests {k u : KernelData} {tid trap fails}
    (ran : Attempt.growStack? k tid trap fails = some u) : u.drivers.nsmRequests = k.drivers.nsmRequests := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some ran
  change (StackGrowth.grow k _ _ _ _ _).drivers.nsmRequests = k.drivers.nsmRequests
  unfold StackGrowth.grow
  split <;> rfl

theorem attempt_nsmRequests {s u : KernelState} {tid} (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
  Files.attempt_relation (fun k v => v.drivers.nsmRequests = k.drivers.nsmRequests) (fun h h' => h'.trans h)
    (fun s u tsc fault step =>
      generated_nsmRequests (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s u tsc fault step))
    cow_nsmRequests stack_nsmRequests i task ran

private theorem killProcessStep_init_impossible {s u : KernelState} {status es emitted forced}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s .namespaceInit status es forced = .next u emitted) :
    False := by
  let k := if forced then s.external.clearUnkillable .namespaceInit else s.external
  have root' : k.hostFacts.nestedPidNamespace = .known false := by
    unfold k KernelData.clearUnkillable
    repeat' first | exact root | split
  rw [Files.fatal_delivery_eq] at step
  change (match Syscalls.runOutcome k [] (Syscalls.Exit.fatal .namespaceInit status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : Syscalls.runOutcome k [] (Syscalls.Exit.fatal .namespaceInit status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    unfold Syscalls.runOutcome at result
    dsimp only [bind, Except.bind] at result
    split at result <;> try contradiction
    rename_i pair executed
    obtain ⟨value, last⟩ := pair
    unfold Syscalls.Exit.fatal at executed
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at executed
    rw [Files.check_init_exit_eq] at executed
    simp only [root'] at executed
    contradiction

/-- A trapped instruction of PID 1 under default/ignored signal dispositions cannot produce `.next`:
forcing the signal reaches `Exit.fatal .namespaceInit`, which stops in the root PID namespace. -/
theorem pid1_trapped_impossible {s u : KernelState} {trap failing es}
    (ref : KernelData.TaskAt s.external pid1)
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (group : ref.task.process = .namespaceInit)
    (actions : Files.defaultActions s.external)
    (step : Engine.trapped P s ref trap failing = .next u es) : False := by
  unfold Engine.trapped at step
  dsimp only [Id.run, bind, pure] at step
  split at step <;> try contradiction
  rename_i proc present
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i signal _
  have noHandler : Engine.forcedHandler proc ref.task signal = none := by
    rcases actions ref.task.process proc present signal with dfl | ign
    · simp [Engine.forcedHandler, dfl]
    · simp [Engine.forcedHandler, ign]
  rw [noHandler] at step
  dsimp only at step
  rw [group] at step
  exact killProcessStep_init_impossible root step

/-- Every accepted PID-1 `.run` step produces no events and leaves `nsmRequests` unchanged, hence
satisfies `NoEmission`. -/
theorem pid1_run_noEmission {h : List Edge} {s u : KernelState} {i es} (mi : MachineInv s)
    (current : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) : NoEmission h s (.run i) u es := by
  obtain ⟨_, procs⟩ := mi.procs
  have step' := step
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false] at step'
  cases user : s.external.userExecution? pid1 with
  | none => rw [user] at step'; contradiction
  | some task =>
    simp only [user] at step'
    cases ran : Attempt.run P s task i with
    | reject | gap _ => rw [ran] at step'; contradiction
    | completed after =>
      rw [ran] at step'
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step'
      have log := attempt_nsmRequests i task (.inl ran)
      exact noEmission_of_silent rfl (fun t act => by simp [actor, current] at act; exact act.symm) log
    | syscall after =>
      simp only [ran] at step'
      cases caller : after.external.userExecution? pid1 with
      | none => rw [caller] at step'; contradiction
      | some ref =>
        rw [caller] at step'
        unfold Engine.enterSyscall at step'
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step'
        have log := attempt_nsmRequests i task (.inr (.inl ran))
        exact noEmission_of_silent rfl (fun t act => by simp [actor, current] at act; exact act.symm) log
    | trap fault after =>
      simp only [ran] at step'
      cases reached : after.external.taskAt? pid1 with
      | none => rw [reached] at step'; contradiction
      | some ref =>
        rw [reached] at step'
        obtain ⟨root, groups, threads⟩ :=
          Files.attempt_processes ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i task (.inr (.inr ⟨fault, ran⟩))
        obtain ⟨t, found, group, _, _⟩ := mi.pid1.pid1Process.task
        have refGroup : ref.task.process = .namespaceInit := by
          have h1 := threads pid1
          rw [TaskAt.lookup ref, found] at h1
          exact (Option.some.inj h1).trans group
        have acts : Files.defaultActions after.external := fun pid p got sig =>
          mi.defaultActions pid p (by simpa only [KernelData.process?, groups] using got) sig
        exact (pid1_trapped_impossible ref (root.trans mi.pid1.pid1Process.rootNamespace)
          refGroup acts step').elim

private theorem rseq_refresh_nsmRequests {k u : KernelData} {tid}
    (ok : Rseq.refreshIfNotified k tid = .ok u) : u.drivers.nsmRequests = k.drivers.nsmRequests := by
  have cow (a : KernelData) (sid addr count) : (a.copyFilePages sid addr count).drivers.nsmRequests = a.drivers.nsmRequests := by
    have page (b : KernelData) (p : Nat) : ((b.copyFilePage sid p).getD b).drivers.nsmRequests = b.drivers.nsmRequests := by
      cases h : b.copyFilePage sid p with
      | none => rfl
      | some next =>
        unfold KernelData.copyFilePage at h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := h
        rfl
    have go (p n : Nat) (b : KernelData) :
        (KernelData.copyFilePages.go sid b p n).drivers.nsmRequests = b.drivers.nsmRequests := by
      induction n generalizing p b with
      | zero => rfl
      | succ _ ih =>
        rw [KernelData.copyFilePages.go]
        repeat' first | rfl | exact (ih _ _).trans (page _ _) | apply ih | split
    unfold KernelData.copyFilePages
    split <;> first | rfl | apply go
  have copy {a b : KernelData} {addr bytes} (h : a.copyToUser addr bytes = some b) :
      b.drivers.nsmRequests = a.drivers.nsmRequests := by
    unfold KernelData.copyToUser at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, _, _, _, _, _, rfl⟩ := h
    exact cow a t.space addr bytes.length
  have fields {base : BitVec 64} {failure : Syscalls.Stop} (fs : List (BitVec 64 × BitVec 32))
      {a b : KernelData}
      (ran : fs.foldlM (fun current (offset, value) => do
        let some next := current.copyToUser (base + offset).toNat (littleEndianBytes value.toNat 4) | throw failure
        return next) a = (.ok b : Except Syscalls.Stop KernelData)) :
      b.drivers.nsmRequests = a.drivers.nsmRequests := by
    induction fs generalizing a with
    | nil => cases ran; rfl
    | cons field rest ih =>
      obtain ⟨offset, value⟩ := field
      rw [List.foldlM_cons] at ran
      cases copied : a.copyToUser (base + offset).toNat (littleEndianBytes value.toNat 4) with
      | none => simp only [copied] at ran; cases ran
      | some next =>
        simp only [copied, pure_bind] at ran
        exact (ih ran).trans (copy copied)
  unfold Rseq.refreshIfNotified at ok
  split at ok <;> try (cases ok; rfl)
  unfold Rseq.refresh at ok
  split at ok <;> try (cases ok; rfl)
  split at ok
  · rename_i registration _
    try dsimp only at ok
    split at ok <;> try contradiction
    try dsimp only at ok
    split at ok <;> try contradiction
    try dsimp only at ok
    split at ok <;> try contradiction
    try dsimp only at ok
    split at ok <;> try contradiction
    try dsimp only at ok
    split at ok <;> try contradiction
    try dsimp only at ok
    change (do
      let next ← (Rseq.idFields k.processor.id k.processor.id k.processor.node Rseq.singleCpuMmCid).foldlM
        (fun current (off, v) => do
          let some out := current.copyToUser (registration.address + off).toNat (littleEndianBytes v.toNat 4)
            | throw (.gap "rseq return-to-user access would force SIGSEGV or require a kernel page fault")
          return out) k
      return next.modifyTask tid fun t => {t with rseqNotify := false}) = (.ok u : Except Syscalls.Stop KernelData) at ok
    generalize hw : (List.foldlM (m := Except Syscalls.Stop) _ k
      (Rseq.idFields k.processor.id k.processor.id k.processor.node Rseq.singleCpuMmCid) :
      Except Syscalls.Stop KernelData) = writes at ok
    cases writes with
    | error _ => contradiction
    | ok next =>
      cases ok
      exact fields (b := next) _ hw
  · split at ok <;> cases ok <;> rfl

private theorem deliverSignals_quiet_nsmRequests {s u : KernelState} {tid es}
    (quiet : ∀ t, s.external.task? tid = some t → t.signalPending = false)
    (step : Engine.deliverSignals P s tid [] none = .next u es) :
    es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  have reduced : Rseq.onUserReturn tid (.next s []) = .next u es := by
    unfold Engine.deliverSignals at step
    cases h : s.external.task? tid with
    | none => simp only [h] at step; exact step
    | some t => simp only [h, quiet t h, Bool.false_eq_true, ite_false] at step; exact step
  simp only [Rseq.onUserReturn] at reduced
  cases refreshed : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [refreshed] at reduced; cases stop <;> contradiction
  | ok kernel =>
    rw [refreshed] at reduced
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj reduced
    exact ⟨rfl, rseq_refresh_nsmRequests refreshed⟩

/-- Every accepted `.schedule pid1` produces no events and leaves `nsmRequests` unchanged, hence
satisfies `NoEmission`. -/
theorem pid1_schedule_noEmission {h : List Edge} {s u : KernelState} {es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule pid1) = .next u es) : NoEmission h s (.schedule pid1) u es := by
  obtain ⟨_, procs⟩ := mi.procs
  have step' := step
  simp only [Engine.step, procs.noNotification, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ite_false] at step'
  unfold Engine.schedule at step'
  simp only [Id.run] at step'
  cases ref : s.external.taskAt? pid1 with
  | none => simp [ref] at step'
  | some refTask =>
    simp only [ref] at step'
    by_cases cur : (s.external.current == some pid1) = true
    · rw [ite_eq_left cur] at step'
      cases ph : refTask.task.phase <;> simp [ph] at step'
      all_goals
        obtain ⟨rfl, rfl⟩ := step'
        exact noEmission_of_silent rfl (fun t act => by cases Option.some.inj act; rfl) rfl
    · rw [ite_eq_right cur] at step'
      have found : s.external.task? pid1 = some refTask.task := TaskAt.lookup refTask
      obtain ⟨t, tFound, tGroup, tLive, _⟩ := mi.pid1.pid1Process.task
      have eqTask : refTask.task = t := Option.some.inj (found.symm.trans tFound)
      have rGroup : refTask.task.process = .namespaceInit := eqTask.symm ▸ tGroup
      have rLive : refTask.task.exitWork = none := eqTask.symm ▸ tLive
      obtain ⟨p, pFound, pLive, _, _⟩ := mi.pid1.pid1Process.group
      have noGroupExit : (s.external.process? refTask.task.process).bind (·.groupExit) = none := by
        rw [rGroup, pFound]; exact pLive
      have quiet : refTask.task.signalPending = false := mi.pid1.pid1Quiet.not_pending found
      have noIntr : ∀ entry code, refTask.task.phase ≠ .interrupted entry code :=
        fun entry code ph => mi.pid1Ctx.not_interrupted found ph
      by_cases busy : (refTask.task.phase == .exec &&
          ((s.external.process? refTask.task.process).bind (·.groupExit)).isNone &&
          !s.external.onlyThread pid1 refTask.task.process) = true
      · rw [ite_eq_left busy] at step'; contradiction
      · rw [ite_eq_right busy] at step'
        let finish (k : KernelData) (incoming : Option Machine.ThreadContext) : Step.Result := Id.run do
          let k := {k with current := some pid1}
          if refTask.task.exitWork.isSome then return Step.Result.next {s with external := k} []
          if let some status := (s.external.process? refTask.task.process).bind (·.groupExit) then
            match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} refTask.task.process status [] false with
            | .next next events =>
              if (next.external.task? pid1).any (·.exitWork.isSome) then
                return Step.Result.next {next with external.current := some pid1} events
              return Step.Result.next next events
            | result => return result
          match incoming with
          | none => return Step.Result.next {s with external := k} []
          | some context =>
            return Engine.deliverSignals P {context.installUser s with
              external := k.setTask pid1 {refTask.task with phase := .user}} pid1 [] none
        have finishCase (k : KernelData) (kNsm : k.drivers.nsmRequests = s.external.drivers.nsmRequests)
            (incoming : Option Machine.ThreadContext)
            (hfin : finish k incoming = .next u es) :
            NoEmission h s (.schedule pid1) u es := by
          unfold finish at hfin
          simp only [Id.run, rLive, Option.isSome_none, Bool.false_eq_true, ite_false,
            noGroupExit] at hfin
          cases incoming with
          | none =>
            obtain ⟨rfl, rfl⟩ := Step.Result.next.inj hfin
            exact noEmission_of_silent rfl (fun t act => by cases Option.some.inj act; rfl) kNsm
          | some ctx =>
            have q' : ∀ task, (({k with current := some pid1} : KernelData).setTask pid1
                {refTask.task with phase := .user}).task? pid1 = some task → task.signalPending = false := by
              intro task htask
              rw [task?_setTask] at htask
              simp only [ite_true, Option.some.injEq] at htask
              subst htask
              exact quiet
            obtain ⟨rfl, hnsm⟩ := deliverSignals_quiet_nsmRequests q' hfin
            exact noEmission_of_silent rfl (fun t act => by cases Option.some.inj act; rfl) (hnsm.trans kNsm)
        let outgoing (incoming : Option Machine.ThreadContext) : Step.Result := Id.run do
          let mut kernel := s.external
          if let some current := kernel.current then
            let some task := kernel.task? current | return Step.Result.reject
            match task.phase with
            | .user =>
              let outgoing := Machine.ThreadContext.capture s
              if outgoing.inShadow then return Step.Result.reject
              if Machine.debugPending s then return Step.Result.gap (.feature "a pending debug trap")
              if s.CPL != 3 then return Step.Result.reject
              kernel := kernel.setTask current {Rseq.scheduleRefresh task with phase := .parked outgoing}
            | .starting _ _ | .exiting _ | .exec => pure ()
            | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return Step.Result.reject
          return finish kernel incoming
        have outgoingCase (incoming : Option Machine.ThreadContext)
            (hout : outgoing incoming = .next u es) :
            NoEmission h s (.schedule pid1) u es := by
          unfold outgoing at hout
          simp only [Id.run] at hout
          cases hcur : s.external.current with
          | none =>
            simp only [hcur] at hout
            exact finishCase s.external rfl incoming hout
          | some cid =>
            simp only [hcur] at hout
            cases hct : s.external.task? cid with
            | none => simp only [hct] at hout; contradiction
            | some ctask =>
              simp only [hct] at hout
              cases cph : ctask.phase with
              | user =>
                simp only [cph] at hout
                split at hout <;> try contradiction
                split at hout <;> try contradiction
                split at hout <;> try contradiction
                exact finishCase (s.external.setTask cid {Rseq.scheduleRefresh ctask with phase := .parked (Machine.ThreadContext.capture s)}) rfl incoming hout
              | starting _ _ | exiting _ | exec =>
                simp only [cph] at hout
                exact finishCase s.external rfl incoming hout
              | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
                simp only [cph] at hout; contradiction
        cases ph : refTask.task.phase with
        | parked ctx =>
          simp only [ph, pure_bind] at step'
          exact outgoingCase (some ctx) step'
        | starting _ _ | exiting _ | exec =>
          simp only [ph, pure_bind] at step'
          exact outgoingCase none step'
        | interrupted entry code => exact (noIntr entry code ph).elim
        | blocked _ _ =>
          simp only [ph, noGroupExit, Option.isSome_none, Bool.false_eq_true, ite_false] at step'
          contradiction
        | user | syscall _ | trapped _ =>
          simp only [ph] at step'; contradiction

/-- Every emitting step at a non-launch site is either a PID-1 `.reply` (with an observed call, or
a non-call `.exec` / `.starting` continuation) or a PID-1 `.resume` (with an observed call). -/
theorem parent_emitting_reply_or_resume {h s w d u es} {targetSite : Site}
    (other : targetSite ≠ .launch) (_inv : Invariant installed h s w) (mi : MachineInv s)
    (net : NetworkDecision d = false) (site : gateSite h s d = targetSite)
    (step : Engine.step P s d = .next u es) (emitting : Emitting h s d) :
    (∃ answers, d = .reply answers ∧ s.external.current = some pid1 ∧
      ((∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1) ∨
        (s.external.pendingSyscall? pid1 = none ∧ ∃ t, s.external.task? pid1 = some t ∧
          (t.phase = .exec ∨ ∃ ctx addr, t.phase = .starting ctx addr)))) ∨
    (∃ answers c, d = .resume pid1 answers ∧ (Edge.mk s (.resume pid1 answers) u es).call = some c ∧
      c.tid = pid1) := by
  have loud : ¬ NoEmission h s d u es := by simpa [Emitting, step] using emitting
  cases parent_turn other mi net site step with
  | run inputs current =>
    exact (loud (pid1_run_noEmission mi current step)).elim
  | schedule =>
    exact (loud (pid1_schedule_noEmission mi step)).elim
  | resume answers =>
    obtain ⟨c, seen, owner⟩ := Files.resumed_call step
    exact .inr ⟨answers, c, rfl, seen, owner⟩
  | reply answers current =>
    left
    refine ⟨answers, rfl, current, ?_⟩
    cases pending : s.external.pendingSyscall? pid1 with
    | some caller =>
      left
      simp [Edge.call, current, pending]
    | none =>
      right
      refine ⟨rfl, ?_⟩
      obtain ⟨t, found, _, live, _⟩ := mi.pid1.pid1Process.task
      refine ⟨t, found, ?_⟩
      obtain ⟨_, procs⟩ := mi.procs
      have step' := step
      simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ite_false, pending, found, Option.map_some] at step'
      cases ph : t.phase with
      | exec => exact .inl rfl
      | starting ctx addr => exact .inr ⟨ctx, addr, rfl⟩
      | exiting work => simp [Task.exitWork, ph] at live
      | user | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
        simp [ph] at step'

end ProvableZdr.Gate.Proof.Launch
