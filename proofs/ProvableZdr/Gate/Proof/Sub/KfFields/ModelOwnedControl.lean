import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Start
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7

theorem owned_modify {k : KernelData} (owned : ModelMappingOwned k) (id : Tid) (f : Task → Task)
    (same : ∀ t, (f t).space = t.space)
    (active : ∀ t, t.holdsResources = true → (f t).holdsResources = true) :
    ModelMappingOwned (k.modifyTask id f) := by
  intro sid sp row pair mem pg tag file
  rcases owned sid sp row pair mem pg tag file with zero | ⟨tid, t, child, hit, space, held⟩
  · exact .inl zero
  right
  by_cases eq : id = tid
  · subst tid
    exact ⟨id, f t, child, by rw [task?_modifyTask, ite_eq_left rfl, hit]; rfl,
      (same t).trans space, active t held⟩
  · exact ⟨tid, t, child, by rwa [task?_modifyTask, ite_eq_right eq], space, held⟩

theorem owned_set {k : KernelData} (owned : ModelMappingOwned k) {id : Tid} {t a : Task}
    (found : k.task? id = some t) (same : a.space = t.space)
    (active : t.holdsResources = true → a.holdsResources = true) :
    ModelMappingOwned (k.setTask id a) := by
  intro sid sp row pair mem pg tag file
  rcases owned sid sp row pair mem pg tag file with zero | ⟨tid, before, child, hit, space, held⟩
  · exact .inl zero
  right
  by_cases eq : id = tid
  · subst tid
    cases Option.some.inj (found.symm.trans hit)
    exact ⟨id, a, child, by rw [task?_setTask, ite_eq_left rfl], same.trans space, active held⟩
  · exact ⟨tid, before, child, by rwa [task?_setTask, ite_eq_right eq], space, held⟩

theorem owned_groupExit {k : KernelData} (old : ModelMappingOwned k) (pid proc status members) :
    ModelMappingOwned (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  change ModelMappingOwned (List.foldl _ _ members)
  apply List.foldlRecOn (motive := ModelMappingOwned)
  · exact old
  · rintro v prior ⟨id, task⟩ _
    have next := Procs.retarget_invariant ModelMappingOwned
      (fun _ i h => owned_modify h i _ (fun _ => rfl) (fun _ held => held))
      v id task (~~~task.blockedSignals) prior
    unfold Syscalls.Exit.beginThread
    simp only [Id.run]
    split
    · exact prior
    · repeat' split
      all_goals dsimp only [pure]
      all_goals exact owned_modify next id _ (fun _ => rfl) (fun _ _ => rfl)

theorem owned_runEdits {k u} (edits : KernelFrame.RunEdits k u)
    (old : ModelMappingOwned k) : ModelMappingOwned u := by
  induction edits with
  | @generated k u frame =>
    obtain ⟨back, same | ⟨tid, t, trap, _, hit, _, same⟩⟩ := frame.changes
    · subst u; exact old
    · subst u
      exact owned_set (k := {k with backing := back}) old hit rfl (fun _ => rfl)
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := repaired
    have kept := KernelFrame.Start.owned ⟨_, .refl, .page copy⟩ old
    exact owned_modify kept _ _ (fun _ => rfl) (fun _ _ => rfl)
  | growth grow =>
    obtain ⟨_, _, t, start, count, perm, kind, _, outcome, rfl⟩ := growStack?_eq_some grow
    obtain ⟨m, above, rfl, rfl⟩ := KernelFrame.growth_source outcome
    have kept := grows_owned (.grow .refl t.space start count m above) old
    exact owned_modify kept _ _ (fun _ => rfl) (fun _ _ => rfl)
  | syscall caller entry => exact owned_set old (Option.get_mem caller.present) rfl (fun _ => rfl)
  | groupExit sig found child => exact owned_groupExit old _ _ _ _
  | trans _ _ ih next => exact next (ih old)

theorem modelOwned_run {s u es i} (mi : MachineInv s) (old : ModelMappingOwned s.external)
    (step : Engine.step P s (.run i) = .next u es) : ModelMappingOwned u.external :=
  owned_runEdits (KernelFrame.run_edits mi step) old

theorem owned_scan {k u : KernelData} (walk : KernelFrame.Scan k u) (old : ModelMappingOwned k) :
    ModelMappingOwned u := by
  induction walk with
  | refl => exact old
  | clearWake => exact owned_modify old _ _ (fun _ => rfl) (fun _ h => h)
  | @dequeue k i t ready row info =>
    unfold Files.dequeueSignal
    split
    · have first := owned_set (a := {t with pendingSignals := t.pendingSignals.erase info}) old row rfl
        (fun h => h)
      exact owned_modify first _ _ (fun _ => rfl) (fun _ h => h)
    · exact owned_modify (k := k.modifyProcess t.process (fun p => {p with sharedPending := p.sharedPending.erase info}))
        old _ _ (fun _ => rfl) (fun _ h => h)
  | fatal safe edge =>
    obtain ⟨_, _, _, eq⟩ := KernelFrame.fatal_group safe edge
    rw [eq]; exact owned_groupExit old _ _ _ _
  | trans _ _ ih next => exact next (ih old)

theorem owned_delivery {s u : KernelState} {p tid es out intr growth}
    (old : ModelMappingOwned s.external) (ready : Files.DeliveryReady s.external)
    (inactive : ∀ t, s.external.task? tid = some t → t.rseq = none)
    (ran : Engine.deliverSignals p s tid es intr growth = .next u out) : ModelMappingOwned u.external := by
  obtain ⟨v, events, scan, refresh⟩ := KernelFrame.delivery_end ready ran
  have kept := owned_scan scan old
  cases row : v.external.task? tid with
  | some t =>
    rcases Files.unregistered_user_return row (scan.unregistered tid inactive t row) refresh with eq | eq
    · rw [eq]; exact kept
    · rw [eq]; exact owned_modify kept _ _ (fun _ => rfl) (fun _ h => h)
  | none =>
    simp [Rseq.onUserReturn, Rseq.refreshIfNotified, row] at refresh
    obtain ⟨rfl, _⟩ := refresh
    exact kept

/-- A result that is a gap on both arms of a condition is no next state (the restart-code arm
of `Engine.completeSyscall` on lean-x86). -/
private theorem gap_ite_next {c : Prop} [Decidable c] {a b u es}
    (step : (if c then Step.Result.gap a else Step.Result.gap b) = .next u es) : False := by
  split at step <;> cases step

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

theorem owned_completion {s u : KernelState} {p tid es} {r : Syscalls.Result} (old : ModelMappingOwned r.kernel)
    (ready : Files.DeliveryReady r.kernel) (inactive : ∀ id t, r.kernel.task? id = some t → t.rseq = none)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (ran : Engine.completeSyscall p s tid r = .next u es) : ModelMappingOwned u.external := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · exact (gap_ite_next ran).elim
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      have row : r.kernel.task? tid = some c.task := Option.get_mem c.present
      let a := {c.task with phase := Task.Phase.user}
      apply owned_delivery (s := Engine.resumeSyscall {s with external := r.kernel} c
        (Engine.returnFromSyscall c.entry value)) (owned_set (a := a) old row rfl (fun _ => rfl))
        (ready_set (a := a) ready row rfl) _ ran
      intro t found
      change (r.kernel.setTask tid a).task? tid = some t at found
      simp only [task?_setTask, ite_true, Option.some.injEq] at found
      subst t; exact inactive tid c.task row
  | executes ip sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first | contradiction | exact owned_delivery old ready (inactive _) ran | split at ran
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    repeat' first
      | contradiction
      | (cases ran; exact old)
      | (cases ran; exact owned_modify old tid Rseq.scheduleRefresh (fun _ => rfl) (fun _ h => h))
      | split at ran

private def ownedPost : Step.Result → Prop
  | .next u _ => ModelMappingOwned u.external
  | _ => True

set_option maxHeartbeats 1200000 in
theorem modelOwned_schedule {s u : KernelState} {t es} (mi : MachineInv s)
    (old : ModelMappingOwned s.external) (step : Engine.step P s (.schedule t) = .next u es) :
    ModelMappingOwned u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have inactive := mi.childCalls.rseq
  simp only [Engine.step] at step
  split at step <;> try contradiction
  suffices body : ownedPost (Engine.schedule P s t) by rwa [step] at body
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
      have tail (k : KernelData) (owned : ModelMappingOwned k) (safe : Files.DeliveryReady k)
          (found : k.task? t = some ref.task) (i j) : ownedPost (finish k i j) := by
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
              have kept : ModelMappingOwned next.external := eq ▸ owned_groupExit (k := v) owned _ _ _ _
              dsimp only
              split <;> exact kept
            | _ => trivial
          · cases i with
            | none => exact owned
            | some c =>
              let a := {ref.task with phase := Task.Phase.user}
              let after := {c.installUser s with external := v.setTask t a}
              change ownedPost (Engine.deliverSignals P after t [] j)
              cases ran : Engine.deliverSignals P after t [] j with
              | next next events =>
                apply owned_delivery (s := after) (owned_set (k := v) (a := a) owned found rfl (fun _ => rfl))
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
      have out (i j) : ownedPost (outgoing i j) := by
        let park (v : Task) := {Rseq.scheduleRefresh v with phase := .parked (Machine.ThreadContext.capture s)}
        have parked {id task} (cur : s.external.current = some id) (hit : s.external.task? id = some task) :
            ownedPost (finish (s.external.setTask id (park task)) i j) := by
          apply tail _ (owned_set (a := park task) old hit rfl (fun _ => rfl))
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

theorem owned_fork {k u : KernelData} (fork : ForkRows.Frame k u) (domain : ProcessDomain k none)
    (old : ModelMappingOwned k) : ModelMappingOwned u := by
  cases fork with
  | unchanged => exact old
  | @allocated u id parent child _ _ off _ _ _ rows =>
    obtain ⟨memSpace, _, _, spaces, _, _⟩ := rows.resources
    obtain ⟨ctx, parked⟩ := rows.parked
    intro sid sp hit pair mem pg tag model
    by_cases same : child.space = sid
    · right
      refine ⟨id, child, off, ?_, same, ?_⟩
      · simp only [KernelData.task?, rows.tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
      · simp [Task.holdsResources, Task.exitWork, parked]
    · have prior : k.space? sid = some sp := by
        simp only [KernelData.space?, spaces, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hit
        split at hit
        · exact (same (Std.LawfulEqCmp.eq_of_compare (by assumption))).elim
        · exact hit
      rcases old sid sp prior pair mem pg tag model with zero | ⟨tid, t, other, was, _, _⟩
      · exact .inl zero
      · rcases domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was)) with init | bad
        · exact (other init).elim
        · contradiction

theorem owned_notify {k u tid task work child} (notify : KernelFrame.ExitNotify k u tid task)
    (old : ModelMappingOwned k) (domain : ProcessDomain k child) (off : tid ≠ pid1)
    (found : k.task? tid = some task) (phase : task.phase = .exiting work) (stage : work.stage = .notify) :
    ModelMappingOwned u := by
  obtain ⟨v, growth, spaces, _, _⟩ := notify.storage off
  have selected := (domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left off
  intro sid sp hit pair mem pg tag file
  by_cases zero : sid = ⟨0⟩
  · exact .inl zero
  have absent : OmitsModel k sid := by
    intro before source mapping inside page kind eq
    rcases old sid before source mapping inside page kind eq with first | ⟨id, t, other, was, _, held⟩
    · exact zero first
    · have owner := (domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was))).resolve_left other
      cases Option.some.inj (owner.trans selected.symm)
      cases Option.some.inj (was.symm.trans found)
      simp [Task.holdsResources, Task.exitWork, phase, stage] at held
  exact (grows_omits growth absent sp (by simpa only [KernelData.space?, spaces] using hit) pair mem pg tag file).elim

theorem owned_start {s u : KernelState} {tid addr answers es r} {ctx : Machine.ThreadContext}
    (mi : MachineInv s) (old : ModelMappingOwned s.external)
    (ran : Syscalls.run s.external answers (Syscalls.Clone.start addr) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.deliverSignals P {ctx.installUser s with
      external := r.kernel.modifyTask tid fun t => {t with phase := .user}} tid r.events = .next u es) :
    ModelMappingOwned u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have first := (KernelFrame.start ran).owned old
  have handled := Walk.run_action (Walk.cloneStart addr) ran
  have tables := (StartFields.tables ran).1
  apply owned_delivery (owned_modify first tid (fun t => {t with phase := .user}) (fun _ => rfl) (fun _ _ => rfl))
    ((handled.started tid).2 ready) _ done_
  intro t row
  change (r.kernel.modifyTask tid _).task? tid = some t at row
  rw [task?_modifyTask, ite_eq_left rfl] at row
  obtain ⟨b, hit, rfl⟩ := Option.map_eq_some_iff.mp row
  exact mi.childCalls.rseq tid b (by simpa only [KernelData.task?, tables] using hit)

end ProvableZdr.Gate.Proof.Sub.KfFields
