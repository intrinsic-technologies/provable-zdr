import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidBase
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Start
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7

theorem valid_modify {k : KernelData} (owned : SpacesValid k) (id : Tid) (f : Task → Task)
    (_same : ∀ t, (f t).space = t.space)
    (_active : ∀ t, t.holdsResources = true → (f t).holdsResources = true) :
    SpacesValid (k.modifyTask id f) :=
  owned.of_spaces rfl

theorem valid_set {k : KernelData} (owned : SpacesValid k) {id : Tid} {t a : Task}
    (_found : k.task? id = some t) (_same : a.space = t.space)
    (_active : t.holdsResources = true → a.holdsResources = true) :
    SpacesValid (k.setTask id a) :=
  owned.of_spaces rfl

theorem valid_groupExit {k : KernelData} (old : SpacesValid k) (pid proc status members) :
    SpacesValid (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  change SpacesValid (List.foldl _ _ members)
  apply List.foldlRecOn (motive := SpacesValid)
  · exact old
  · rintro v prior ⟨id, task⟩ _
    have next := Procs.retarget_invariant SpacesValid
      (fun _ i h => valid_modify h i _ (fun _ => rfl) (fun _ held => held))
      v id task (~~~task.blockedSignals) prior
    unfold Syscalls.Exit.beginThread
    simp only [Id.run]
    split
    · exact prior
    · repeat' split
      all_goals dsimp only [pure]
      all_goals exact next.of_spaces rfl

theorem valid_runEdits {k u} (edits : KernelFrame.RunEdits k u)
    (old : SpacesValid k) : SpacesValid u := by
  induction edits with
  | @generated k u frame =>
    obtain ⟨back, same | ⟨tid, t, trap, _, hit, _, same⟩⟩ := frame.changes
    · subst u; exact old
    · subst u
      exact valid_set (k := {k with backing := back}) old hit rfl (fun _ => rfl)
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := repaired
    have kept := start_valid ⟨_, .refl, .page copy⟩ old
    exact valid_modify kept _ _ (fun _ => rfl) (fun _ _ => rfl)
  | growth grow =>
    obtain ⟨_, _, t, start, count, perm, kind, _, outcome, rfl⟩ := growStack?_eq_some grow
    obtain ⟨m, above, rfl, rfl⟩ := KernelFrame.growth_source outcome
    have kept := grows_valid (.grow .refl t.space start count m above) old
    exact valid_modify kept _ _ (fun _ => rfl) (fun _ _ => rfl)
  | syscall caller entry => exact valid_set old (Option.get_mem caller.present) rfl (fun _ => rfl)
  | groupExit sig found child => exact valid_groupExit old _ _ _ _
  | trans _ _ ih next => exact next (ih old)

theorem spacesValid_run {s u es i} (mi : MachineInv s) (old : SpacesValid s.external)
    (step : Engine.step P s (.run i) = .next u es) : SpacesValid u.external :=
  valid_runEdits (KernelFrame.run_edits mi step) old

theorem valid_scan {k u : KernelData} (walk : KernelFrame.Scan k u) (old : SpacesValid k) :
    SpacesValid u := by
  induction walk with
  | refl => exact old
  | clearWake => exact valid_modify old _ _ (fun _ => rfl) (fun _ h => h)
  | @dequeue k i t ready row info =>
    unfold Files.dequeueSignal
    split
    · have first := valid_set (a := {t with pendingSignals := t.pendingSignals.erase info}) old row rfl
        (fun h => h)
      exact valid_modify first _ _ (fun _ => rfl) (fun _ h => h)
    · exact valid_modify (k := k.modifyProcess t.process (fun p => {p with sharedPending := p.sharedPending.erase info}))
        old _ _ (fun _ => rfl) (fun _ h => h)
  | fatal safe edge =>
    obtain ⟨_, _, _, eq⟩ := KernelFrame.fatal_group safe edge
    rw [eq]; exact valid_groupExit old _ _ _ _
  | trans _ _ ih next => exact next (ih old)

theorem valid_delivery {s u : KernelState} {p tid es out intr growth}
    (old : SpacesValid s.external) (ready : Files.DeliveryReady s.external)
    (inactive : ∀ t, s.external.task? tid = some t → t.rseq = none)
    (ran : Engine.deliverSignals p s tid es intr growth = .next u out) : SpacesValid u.external := by
  obtain ⟨v, events, scan, refresh⟩ := KernelFrame.delivery_end ready ran
  have kept := valid_scan scan old
  cases row : v.external.task? tid with
  | some t =>
    rcases Files.unregistered_user_return row (scan.unregistered tid inactive t row) refresh with eq | eq
    · rw [eq]; exact kept
    · rw [eq]; exact valid_modify kept _ _ (fun _ => rfl) (fun _ h => h)
  | none =>
    simp [Rseq.onUserReturn, Rseq.refreshIfNotified, row] at refresh
    obtain ⟨rfl, _⟩ := refresh
    exact kept

private theorem ready_set {k : KernelData} (old : Files.DeliveryReady k) {id : Tid} {t a : Task}
    (hit : k.task? id = some t) (identity : a.process = t.process) : Files.DeliveryReady (k.setTask id a) := by
  refine ⟨old.root, ?_, old.actions⟩
  rw [task?_setTask]
  split
  · subst id
    have src := old.init
    rw [hit] at src
    exact (congrArg some identity).trans src
  · exact old.init

theorem valid_completion {s u : KernelState} {p tid es} {r : Syscalls.Result} (old : SpacesValid r.kernel)
    (ready : Files.DeliveryReady r.kernel) (inactive : ∀ id t, r.kernel.task? id = some t → t.rseq = none)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (ran : Engine.completeSyscall p s tid r = .next u es) : SpacesValid u.external := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    -- A returned restart code is one of two gaps (lean-x86 clone-restart split).
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      have row : r.kernel.task? tid = some c.task := Option.get_mem c.present
      let a := {c.task with phase := Task.Phase.user}
      apply valid_delivery (s := Engine.resumeSyscall {s with external := r.kernel} c
        (Engine.returnFromSyscall c.entry value)) (valid_set (a := a) old row rfl (fun _ => rfl))
        (ready_set (a := a) ready row rfl) _ ran
      intro t found
      change (r.kernel.setTask tid a).task? tid = some t at found
      simp only [task?_setTask, ite_true, Option.some.injEq] at found
      subst t; exact inactive tid c.task row
  | executes ip sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first | contradiction | exact valid_delivery old ready (inactive _) ran | split at ran
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first
      | contradiction
      | (cases ran; exact old)
      | (cases ran; exact valid_modify old tid Rseq.scheduleRefresh (fun _ => rfl) (fun _ h => h))
      | split at ran

private def validPost : Step.Result → Prop
  | .next u _ => SpacesValid u.external
  | _ => True

set_option maxHeartbeats 1200000 in
theorem spacesValid_schedule {s u : KernelState} {t es} (mi : MachineInv s)
    (old : SpacesValid s.external) (step : Engine.step P s (.schedule t) = .next u es) :
    SpacesValid u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have inactive := mi.childCalls.rseq
  simp only [Engine.step] at step
  split at step <;> try contradiction
  suffices body : validPost (Engine.schedule P s t) by rwa [step] at body
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have row : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact old | trivial
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread t ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    · rw [ite_eq_right busy]
      let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
          (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
        let k := {k with current := some t}
        if ref.task.exitWork.isSome then return .next {s with external := k} []
        if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
          match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status [] false with
          | .next next events =>
            if (next.external.task? t).any (·.exitWork.isSome) then
              return .next {next with external.current := some t} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals P {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (owned : SpacesValid k) (safe : Files.DeliveryReady k)
          (found : k.task? t = some ref.task) (i j) : validPost (finish k i j) := by
        let v := {k with current := some t}
        have sel : Files.DeliveryReady v := ⟨safe.root, safe.init, safe.actions⟩
        unfold finish
        simp only [Id.run]
        split
        · exact owned
        · split
          · rename_i status _
            cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                {s with external := v} ref.task.process status [] false with
            | next next events =>
              obtain ⟨_, _, _, eq⟩ := KernelFrame.fatal_group sel ran
              have kept : SpacesValid next.external := eq ▸ valid_groupExit (k := v) owned _ _ _ _
              dsimp only
              split <;> exact kept
            | _ => trivial
          · cases i with
            | none => exact owned
            | some c =>
              let a := {ref.task with phase := Task.Phase.user}
              let after := {c.installUser s with external := v.setTask t a}
              change validPost (Engine.deliverSignals P after t [] j)
              cases ran : Engine.deliverSignals P after t [] j with
              | next next events =>
                apply valid_delivery (s := after) (valid_set (k := v) (a := a) owned found rfl (fun _ => rfl))
                  (ready_set (k := v) (a := a) sel found rfl) _ ran
                intro task seen
                change (v.setTask t a).task? t = some task at seen
                simp only [task?_setTask, ite_true, Option.some.injEq] at seen
                subst task
                exact inactive t ref.task row
              | _ => trivial
      let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
          Step.Result := Id.run do
        let mut kernel := s.external
        if let some current := kernel.current then
          let some task := kernel.task? current | return .reject
          match task.phase with
          | .user =>
            let outgoing := Machine.ThreadContext.capture s
            if outgoing.inShadow then return .reject
            if Machine.debugPending s then return .gap (.feature "a pending debug trap")
            if s.CPL != 3 then return .reject
            kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (i j) : validPost (outgoing i j) := by
        let park (v : Task) := {Rseq.scheduleRefresh v with phase := .parked (Machine.ThreadContext.capture s)}
        have parked {id task} (cur : s.external.current = some id) (hit : s.external.task? id = some task) :
            validPost (finish (s.external.setTask id (park task)) i j) := by
          apply tail _ (valid_set (a := park task) old hit rfl (fun _ => rfl))
            (ready_set (a := park task) ready hit rfl) _ i j
          rw [task?_setTask, ite_eq_right, row]
          rintro rfl
          exact current (by simp [cur])
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail _ old ready row i j | exact parked (by assumption) (by assumption) | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

theorem valid_notify {k u tid task} (notify : KernelFrame.ExitNotify k u tid task)
    (old : SpacesValid k) (off : tid ≠ pid1) : SpacesValid u := by
  obtain ⟨v, growth, spaces, _, _⟩ := notify.storage off
  exact (grows_valid growth old).of_spaces spaces

theorem valid_start {s u : KernelState} {tid addr answers es r} {ctx : Machine.ThreadContext}
    (mi : MachineInv s) (old : SpacesValid s.external)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es) :
    SpacesValid u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have first := start_valid (KernelFrame.start ran) old
  have handled := Walk.run_action (Walk.cloneStart addr) ran
  have tables := (StartFields.tables ran).1
  apply valid_delivery (valid_modify first tid (fun t => {t with phase := .user}) (fun _ => rfl) (fun _ _ => rfl))
    ((handled.started tid).2 ready) _ done_
  intro t row
  change (r.kernel.modifyTask tid _).task? tid = some t at row
  rw [task?_modifyTask, ite_eq_left rfl] at row
  obtain ⟨b, hit, rfl⟩ := Option.map_eq_some_iff.mp row
  exact mi.childCalls.rseq tid b (by simpa only [KernelData.task?, tables] using hit)

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
