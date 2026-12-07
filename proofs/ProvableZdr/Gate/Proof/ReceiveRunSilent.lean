import ProvableZdr.Gate.Proof.ReceiveSiteCensus
import ProvableZdr.Gate.Proof.Files.AttemptProcesses
import ProvableZdr.Gate.Proof.Files.FatalStep
import ProvableZdr.Gate.Proof.Files.RandomTables
import LinuxUserProofs.VM.ExitGroup
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.LinuxLemmas.UserMemory

/-! # Generic silence and child-exit-notification facts for the receive sites

Consequences of `MachineInv` that apply to every non-launch site:

* `notifyPost_machineInv`: `MachineInv.procs` gives `s.external.notifyingChild = none`, so no
  `NotifyEdge` ever occurs; `NotifyPost MachineInv` holds vacuously.
* `pid1_run_silent`: any accepted `.run` step with PID 1 current leaves `nsmRequests` unchanged
  and emits no events (`CensusSilent`). Normal completions and `SYSCALL` entries only modify
  backing memory and task phases (`GeneratedPlatformFrame`, CoW, stack growth, `setTask`), and a
  synchronous trap on global init with default/ignored signal dispositions is rejected by
  `VM.fatal_global_init`.
* `pid1_schedule_silent`: any accepted `.schedule pid1` leaves `nsmRequests` unchanged and emits
  no events (`CensusSilent`), without requiring `Pid1SwitchIn` or `rseqNotify = false`
  (`Rseq.refreshIfNotified` only copies ID fields into user memory and clears `rseqNotify`).
* `noCallSilent_of_not_exec`: a `.reply` with `pendingSyscall? pid1 = none` cannot be `.exiting`
  (`mi.pid1.pid1Process`), is `CensusSilent` in `.starting` (`Clone.start` + signal-quiet
  `deliverSignals`), and hence reduces `NoCallSilent` to `Pid1NotExec` (`Pid1Phase`). -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- No child-exit notification is pending under `MachineInv.procs`. -/
theorem notifyPost_machineInv : NotifyPost MachineInv := by
  intro _ _ _ _ _ _ _ _ mi _ _ edge _
  obtain ⟨_, facts⟩ := mi.procs
  have none := facts.noNotification
  have some := edge.2.1
  rw [none] at some
  cases some

private theorem generated_nsmRequests {k u : KernelData} (frame : Files.GeneratedExternal k u) :
    u.drivers.nsmRequests = k.drivers.nsmRequests := by
  obtain ⟨_, change⟩ := frame.changes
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
  change (StackGrowth.grow _ _ _ _ _ _).drivers.nsmRequests = k.drivers.nsmRequests
  unfold StackGrowth.grow
  split <;> rfl

private theorem attempt_nsmRequests (platform : Files.GeneratedPlatformFrame)
    {s u : KernelState} {tid} (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests :=
  Files.attempt_relation (fun k v => v.drivers.nsmRequests = k.drivers.nsmRequests) (fun h h' => h'.trans h)
    (fun s u tsc fault step => generated_nsmRequests (platform s u tsc fault step))
    cow_nsmRequests stack_nsmRequests i task ran

private theorem fatal_init_rejected {s u : KernelState} {status es forced out}
    (root : s.external.hostFacts.nestedPidNamespace = .known false) :
    (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s .namespaceInit status es forced ≠
      .next u out := by
  intro ran
  let k := if forced then s.external.clearUnkillable .namespaceInit else s.external
  have same : k.hostFacts = s.external.hostFacts := by
    unfold k KernelData.clearUnkillable
    repeat' first | rfl | split
  have gap := VM.fatal_global_init k .namespaceInit status (by rw [same, root]; rfl)
  rw [Files.fatal_delivery_eq] at ran
  change (match runOutcome k [] (Exit.fatal .namespaceInit status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  rw [gap] at ran
  contradiction

private theorem trapped_init_rejected {s u : KernelState} {p t trap growth es}
    (ref : KernelData.TaskAt s.external t) (group : ref.task.process = .namespaceInit)
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (actions : ∀ p, s.external.process? .namespaceInit = some p → ∀ sig,
      (p.action sig).handler = Signal.SIG_DFL ∨ (p.action sig).handler = Signal.SIG_IGN) :
    Engine.trapped p s ref trap growth ≠ .next u es := by
  intro ran
  unfold Engine.trapped at ran
  dsimp only [Id.run, bind, pure] at ran
  split at ran <;> try contradiction
  rename_i proc present
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  rename_i sig chosen
  have forced : Engine.forcedHandler proc ref.task sig = none := by
    rcases actions _ (group ▸ present) sig with default | ignored
    · simp [Engine.forcedHandler, default]
    · simp [Engine.forcedHandler, ignored]
  rw [forced] at ran
  change (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s ref.task.process _ _ true =
    .next u es at ran
  rw [group] at ran
  exact fatal_init_rejected root ran

/-- Every accepted `.run` step with PID 1 current is silent (no events, NSM log kept). -/
theorem pid1_run_silent {s u : KernelState} {i : StepInputs} {es : List Event}
    (mi : MachineInv s) (cur : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) : CensusSilent s u es := by
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false] at step
  cases user : s.external.userExecution? pid1 with
  | none => rw [user] at step; contradiction
  | some task =>
    simp only [user] at step
    cases ran : Attempt.run P s task i with
    | completed next =>
      rw [ran] at step
      cases step
      exact ⟨rfl, attempt_nsmRequests platform i task (.inl ran)⟩
    | syscall next =>
      simp only [ran] at step
      cases callerFound : next.external.userExecution? pid1 with
      | none => rw [callerFound] at step; contradiction
      | some caller =>
        rw [callerFound] at step
        cases step
        exact ⟨rfl, attempt_nsmRequests (u := next) platform i task (.inr (.inl ran))⟩
    | trap fault next =>
      simp only [ran] at step
      cases reached : next.external.taskAt? pid1 with
      | none => rw [reached] at step; contradiction
      | some ref =>
        rw [reached] at step
        obtain ⟨root, groups, threads⟩ :=
          Files.attempt_processes platform i task (.inr (.inr ⟨fault, ran⟩))
        obtain ⟨init, found, group, _, _⟩ := mi.pid1.pid1Process.task
        have g := threads pid1
        rw [show next.external.task? pid1 = some ref.task from Option.get_mem ref.present, found] at g
        exact (trapped_init_rejected ref ((Option.some.inj g).trans group)
          (root.trans mi.pid1.pid1Process.rootNamespace)
          (fun p lookup => mi.defaultActions .namespaceInit p
            (by simpa only [KernelData.process?, groups] using lookup)) step).elim
    | reject | gap => rw [ran] at step; contradiction

/-- Every non-launch site satisfies `SiteRunCovered site []` under `MachineInv`. -/
theorem siteRunCovered_of_machineInv {site : Site} (parent : site ≠ .launch) :
    SiteRunCovered site [] := by
  intro h s u w i es _inv mi atSite step
  have cur : s.external.current = some pid1 := by
    cases c : s.external.current with
    | none => simp [Engine.step, c] at step
    | some t => rw [site_actor atSite parent t (by simp [actor, c])]
  exact .inr (.inr (pid1_run_silent mi cur step))

private theorem copyFilePage_nsm_tasks (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    ((k.copyFilePage sid page).getD k).drivers.nsmRequests = k.drivers.nsmRequests ∧
      ((k.copyFilePage sid page).getD k).tasks = k.tasks := by
  cases hc : k.copyFilePage sid page with
  | none => exact ⟨rfl, rfl⟩
  | some next =>
    unfold KernelData.copyFilePage at hc
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := hc
    exact ⟨rfl, rfl⟩

private theorem copyToUser_nsm_tasks {a b : KernelData} {addr bytes}
    (h : a.copyToUser addr bytes = some b) : b.drivers.nsmRequests = a.drivers.nsmRequests ∧ b.tasks = a.tasks := by
  have cow_proj {α} (f : KernelData → α)
      (step : ∀ (m : KernelData) (sid : AddressSpaceId) (p : Nat), f ((m.copyFilePage sid p).getD m) = f m)
      (k : KernelData) (sid addr count) : f (k.copyFilePages sid addr count) = f k := by
    have go (p n : Nat) (m : KernelData) : f (KernelData.copyFilePages.go sid m p n) = f m := by
      induction n generalizing p m with
      | zero => rfl
      | succ _ ih =>
        rw [KernelData.copyFilePages.go]
        repeat' first | rfl | exact (ih _ _).trans (step _ _ _) | apply ih | split
    unfold KernelData.copyFilePages
    split <;> first | rfl | apply go
  unfold KernelData.copyToUser at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨t, _, _, _, _, _, rfl⟩ := h
  exact ⟨cow_proj (fun k : KernelData => k.drivers.nsmRequests) (fun m sid p => (copyFilePage_nsm_tasks m sid p).1) a t.space addr bytes.length,
    cow_proj KernelData.tasks (fun m sid p => (copyFilePage_nsm_tasks m sid p).2) a t.space addr bytes.length⟩

private theorem copyToUser_nsmRequests {a b : KernelData} {addr bytes}
    (h : a.copyToUser addr bytes = some b) : b.drivers.nsmRequests = a.drivers.nsmRequests :=
  (copyToUser_nsm_tasks h).1

private theorem rseq_refresh_nsmRequests {k u : KernelData} {tid}
    (ok : Rseq.refreshIfNotified k tid = .ok u) : u.drivers.nsmRequests = k.drivers.nsmRequests := by
  have fields {base : BitVec 64} {failure : Syscalls.Stop} (fs : List (BitVec 64 × BitVec 32))
      {a b : KernelData}
      (ran : fs.foldlM (fun current (offset, value) => do
        let some next := current.copyToUser (base + offset).toNat (littleEndianBytes value.toNat 4)
          | throw failure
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
        exact (ih ran).trans (copyToUser_nsmRequests copied)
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

private theorem deliverSignals_quiet_silent {s u : KernelState} {tid es}
    (quiet : ∀ t, s.external.task? tid = some t → t.signalPending = false)
    (step : Engine.deliverSignals P s tid [] none = .next u es) :
    CensusSilent s u es := by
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

/-- Every accepted `.schedule pid1` is silent under `MachineInv` (no `Pid1SwitchIn` needed). -/
theorem pid1_schedule_silent {s u : KernelState} {es : List Event} (mi : MachineInv s)
    (step : Engine.step P s (.schedule pid1) = .next u es) : CensusSilent s u es := by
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
      all_goals obtain ⟨rfl, rfl⟩ := step'; exact ⟨rfl, rfl⟩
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
            match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                {s with external := k} refTask.task.process status [] false with
            | .next next events =>
              if (next.external.task? pid1).any (·.exitWork.isSome) then
                return Step.Result.next {next with external.current := some pid1} events
              return Step.Result.next next events
            | result => return result
          match incoming with
          | none => return Step.Result.next {s with external := k} []
          | some context =>
            let k := k.setTask pid1 {refTask.task with phase := .user}
            return Engine.deliverSignals P {context.installUser s with external := k} pid1 [] none
        have finishCase (k : KernelData) (log : k.drivers.nsmRequests = s.external.drivers.nsmRequests)
            (incoming : Option Machine.ThreadContext) (hf : finish k incoming = .next u es) :
            CensusSilent s u es := by
          unfold finish at hf
          simp only [Id.run, rLive, Option.isSome_none, Bool.false_eq_true, ite_false,
            noGroupExit] at hf
          cases incoming with
          | none =>
            simp only [pure] at hf
            obtain ⟨rfl, rfl⟩ := Step.Result.next.inj hf
            exact ⟨rfl, log⟩
          | some ctx =>
            simp only [pure] at hf
            have deliver := deliverSignals_quiet_silent (tid := pid1) (by
              intro x hx
              have look : (({k with current := some pid1} : KernelData).setTask pid1
                  {refTask.task with phase := .user}).task? pid1 = some x := hx
              rw [task?_setTask] at look
              simp only [↓reduceIte, Option.some.injEq] at look
              rw [← look]
              exact quiet) hf
            exact ⟨deliver.1, deliver.2.trans log⟩
        let outgoing (incoming : Option Machine.ThreadContext) : Step.Result := Id.run do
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
          return finish kernel incoming
        have outgoingCase (incoming : Option Machine.ThreadContext)
            (hout : outgoing incoming = .next u es) : CensusSilent s u es := by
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
                exact finishCase (s.external.setTask cid
                  {Rseq.scheduleRefresh ctask with phase := .parked (Machine.ThreadContext.capture s)})
                  rfl incoming hout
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

private def ContextKeeps (P : Context → Prop) {α : Type} (m : SysM α) : Prop :=
  ∀ {ctx last : Context} {v : α}, P ctx → m.run ctx = .ok (v, last) → P last

private theorem ck_ret {P : Context → Prop} {α : Type} (v : α) : ContextKeeps P (pure v) := by
  rintro _ _ _ h ⟨⟩; exact h

private theorem ck_stop {P : Context → Prop} {α : Type} (e : Stop) : ContextKeeps P (throw e : SysM α) := by
  rintro _ _ _ _ ⟨⟩

private theorem ck_seq {P : Context → Prop} {α β : Type} {m : SysM α} {f : α → SysM β}
    (hm : ContextKeeps P m) (hf : ∀ a, ContextKeeps P (f a)) : ContextKeeps P (m >>= f) := by
  intro ctx last v h ran
  rw [StateT.run_bind] at ran
  cases h1 : m.run ctx with
  | error e => rw [h1] at ran; cases ran
  | ok p => rw [h1] at ran; exact hf p.1 (hm h h1) ran

private theorem ck_inspect {P : Context → Prop} {α : Type} (f : Context → SysM α)
    (hf : ∀ c, P c → ContextKeeps P (f c)) : ContextKeeps P (get >>= f) := by
  intro ctx last v h ran
  exact hf ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

private theorem ck_branch {P : Context → Prop} (c : Prop) [Decidable c] {α : Type} (a b : SysM α)
    (ha : ContextKeeps P a) (hb : ContextKeeps P b) :
    ContextKeeps P (if c then a else b) := by
  split <;> assumption

private theorem ck_get {P : Context → Prop} : ContextKeeps P (get : SysM Context) := by
  rintro _ _ _ h ⟨⟩; exact h

private theorem ck_readAnswer {P : Context → Prop}
    (inv : ∀ c a, P c → P {c with answers := a}) : ContextKeeps P readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ h ran
  cases answers <;> cases ran
  exact inv ⟨k, _, events, failed, cpu⟩ _ h

local macro "ck_step " inv:term : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ck_get
  | with_reducible exact ck_readAnswer $inv
  | with_reducible apply ck_ret
  | with_reducible apply ck_stop
  | with_reducible apply ck_branch
  | with_reducible refine ck_seq ?_ (fun _ => ?_)
  | split)

private theorem ck_succeeds {P : Context → Prop}
    (inv : ∀ c a, P c → P {c with answers := a}) (err : Errno) :
    ContextKeeps P (readSucceedsOr err) := by
  unfold readSucceedsOr
  repeat' ck_step inv

private theorem failedStore_nsm_tasks (k : KernelData) (addr len : Nat) :
    (k.failedStore addr len).drivers.nsmRequests = k.drivers.nsmRequests ∧
      (k.failedStore addr len).tasks = k.tasks := by
  have fold (sid : AddressSpaceId) (ps : List Nat) (b : KernelData) :
      (ps.foldl (fun cur p => (cur.copyFilePage sid p).getD cur) b).drivers.nsmRequests = b.drivers.nsmRequests ∧
        (ps.foldl (fun cur p => (cur.copyFilePage sid p).getD cur) b).tasks = b.tasks := by
    induction ps generalizing b with
    | nil => exact ⟨rfl, rfl⟩
    | cons p rest ih =>
      simp only [List.foldl_cons]
      have h1 := copyFilePage_nsm_tasks b sid p
      have h2 := ih ((b.copyFilePage sid p).getD b)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  unfold KernelData.failedStore
  cases k.currentTask? with
  | none => exact ⟨rfl, rfl⟩
  | some task =>
    by_cases hlen : len = 0
    · simp [hlen]
    · simp only [hlen, ↓reduceIte]
      by_cases hall : (List.takeWhile (fun page =>
          AddressSpace.isUserAddress (page * KernelData.pageSize) &&
            Option.any (fun mapping => mapping.showsFile && mapping.permissions.write)
              ((k.space? task.space).bind fun x => x.mapping? page))
          (List.map (fun x => addr / KernelData.pageSize + x) (List.range (BackingStore.pagesSpanned addr len)))).length =
          BackingStore.pagesSpanned addr len
      · simp [hall]
      · simp only [hall, ↓reduceIte]
        exact fold task.space _ k

private theorem ck_getCurrent {P : Context → Prop} : ContextKeeps P getCurrent := by
  unfold getCurrent; repeat' first
    | with_reducible exact ck_get
    | with_reducible apply ck_ret
    | with_reducible apply ck_stop
    | with_reducible refine ck_seq ?_ (fun _ => ?_)
    | split

private theorem ck_getCurrentTask {P : Context → Prop} : ContextKeeps P getCurrentTask := by
  unfold getCurrentTask; repeat' first
    | with_reducible exact ck_get
    | with_reducible apply ck_ret
    | with_reducible apply ck_stop
    | with_reducible refine ck_seq ?_ (fun _ => ?_)
    | split

private theorem ck_checkUserAccess {P : Context → Prop}
    (inv : ∀ c a, P c → P {c with answers := a})
    (invFail : ∀ c f, P c → P {c with failedGrowths := f}) (acc a len) :
    ContextKeeps P (checkUserAccess acc a len) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible exact ck_getCurrentTask
    | with_reducible apply ck_succeeds inv
    | (intro ctx last v h ran
       simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run] at ran
       cases ran
       exact invFail ctx _ h)
    | ck_step inv

private theorem ck_setKernel {P : Context → Prop} {k : KernelData}
    (ok : ∀ c, P c → P {c with kernel := k}) : ContextKeeps P (setKernel k) := by
  intro ctx last v h ran
  simp only [setKernel, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.run] at ran
  cases ran
  exact ok ctx h

private theorem ck_failStore {P : Context → Prop}
    (ok : ∀ c k, k.drivers.nsmRequests = c.kernel.drivers.nsmRequests → k.tasks = c.kernel.tasks →
      P c → P {c with kernel := k}) (addr count) :
    ContextKeeps P (failStore addr count) := by
  intro ctx last v h ran
  simp only [failStore, modifyKernel, StateT.run] at ran
  cases ran
  have fs := failedStore_nsm_tasks ctx.kernel addr.toNat count
  exact ok ctx _ fs.1 fs.2 h

private theorem clone_start_silent {address : BitVec 64} {ctx last : Context} {v}
    (ran : (Clone.start address).run ctx = .ok (v, last)) :
    last.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests ∧ last.events = ctx.events ∧
      last.kernel.tasks = ctx.kernel.tasks := by
  have bodySilent : ∀ {c d : Context} {r},
      ((do
        let tid ← getCurrent
        if address != 0 then
          let _ ← writeUser32 address (BitVec.ofNat 32 tid.val)
        return (0 : BitVec 64)) : SysM (BitVec 64)).run c = .ok (r, d) →
      d.kernel.drivers.nsmRequests = c.kernel.drivers.nsmRequests ∧ d.events = c.events ∧
        d.kernel.tasks = c.kernel.tasks := by
    intro c d r h
    let P (x : Context) : Prop :=
      x.kernel.drivers.nsmRequests = c.kernel.drivers.nsmRequests ∧ x.events = c.events ∧
        x.kernel.tasks = c.kernel.tasks
    have invAns : ∀ x a, P x → P {x with answers := a} := fun _ _ hx => hx
    have invFail : ∀ x f, P x → P {x with failedGrowths := f} := fun _ _ hx => hx
    have invKern : ∀ x k, k.drivers.nsmRequests = x.kernel.drivers.nsmRequests → k.tasks = x.kernel.tasks →
        P x → P {x with kernel := k} :=
      fun _ _ hn ht hx => ⟨hn.trans hx.1, hx.2.1, ht.trans hx.2.2⟩
    have ckWrite : ∀ tid : Tid, ContextKeeps P (writeUser32 address (BitVec.ofNat 32 tid.val)) := by
      intro tid
      unfold writeUser32; unfold_writeUserScalar
      dsimp only
      repeat' first
        | with_reducible apply ck_checkUserAccess invAns invFail
        | with_reducible apply ck_succeeds invAns
        | with_reducible apply ck_failStore invKern
        | with_reducible exact ck_setKernel (fun x hx => by
            rename_i _ _ _ hcopy _
            split at hcopy
            · have nt := copyToUser_nsm_tasks hcopy
              exact ⟨nt.1.trans (by assumption : P _).1,
                hx.2.1, nt.2.trans (by assumption : P _).2.2⟩
            · cases hcopy)
        | with_reducible refine ck_inspect _ (fun _ saved => ?_)
        | ck_step invAns
    have ckBody : ContextKeeps P (do
        let tid ← getCurrent
        if address != 0 then
          let _ ← writeUser32 address (BitVec.ofNat 32 tid.val)
        return (0 : BitVec 64)) := by
      repeat' first
        | with_reducible exact ck_getCurrent
        | with_reducible apply ckWrite
        | ck_step invAns
    exact ckBody ⟨rfl, rfl, rfl⟩ h
  unfold Clone.start growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · have grown := ih (ran := ran)
        unfold StackGrowth.grow at grown
        split at grown <;> exact grown
      · contradiction
    · rename_i value after done
      cases ran
      exact bodySilent done
    · contradiction

/-- Named premise (`Pid1Phase`): PID 1 never enters the `.exec` phase. -/
def Pid1NotExec : Prop :=
  ∀ {h s w t}, Invariant installed h s w → MachineInv s →
    s.external.task? pid1 = some t → t.phase ≠ .exec

/-- Every reply with no pending PID-1 call is silent once `.exec` is excluded. -/
theorem noCallSilent_of_not_exec (notExec : Pid1NotExec) : NoCallSilent where
  stage := by
    intro h s w answers u es inv mi cur pending step
    obtain ⟨_, procs⟩ := mi.procs
    obtain ⟨t, found, _, live, _⟩ := mi.pid1.pid1Process.task
    have quiet : t.signalPending = false := mi.pid1.pid1Quiet.not_pending found
    have step' := step
    simp only [Engine.step, cur, procs.noNotification, Option.isNone_some, Option.isSome_none,
      Bool.false_and, Bool.false_eq_true, ite_false, pending, found, Option.map_some] at step'
    cases ph : t.phase with
    | exiting work => simp [Task.exitWork, ph] at live
    | exec => exact (notExec inv mi found ph).elim
    | starting ctx addr =>
      simp only [ph] at step'
      cases ran : Syscalls.run s.external answers (Clone.start addr) (Engine.cpuInfo P) with
      | error stop => rw [ran] at step'; cases stop <;> contradiction
      | ok res =>
        simp only [ran, Rseq.guardTransition] at step'
        split at step' <;> try contradiction
        unfold Syscalls.run Syscalls.runOutcome at ran
        rw [StateT.run_map] at ran
        cases execOk : (Clone.start addr).run {kernel := s.external, answers, cpu := Engine.cpuInfo P} with
        | error stop => simp [execOk, Functor.map, Except.map, bind, Except.bind] at ran
        | ok pair =>
          simp only [execOk, Functor.map, Except.map, bind, Except.bind] at ran
          split at ran <;> try contradiction
          cases ran
          obtain ⟨hnsm, hev, htasks⟩ := clone_start_silent execOk
          change pair.2.events = [] at hev
          dsimp only at step'
          rw [hev] at step'
          have del := deliverSignals_quiet_silent (tid := pid1) (by
            intro x hx
            have look : (pair.2.kernel.modifyTask pid1 fun task => {task with phase := .user}).task? pid1 = some x := hx
            rw [task?_modifyTask] at look
            simp only [↓reduceIte] at look
            change Option.map (fun task => {task with phase := .user}) (pair.2.kernel.tasks.get? pid1) = some x at look
            rw [htasks] at look
            change Option.map (fun task => {task with phase := .user}) (s.external.task? pid1) = some x at look
            rw [found] at look
            cases Option.some.inj look
            exact quiet) step'
          exact ⟨del.1, del.2.trans hnsm⟩
    | user | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
      simp [ph] at step'

/-- `SiteCensus` at any non-launch site from `NoCallSilent` alone (`Pid1SwitchIn` eliminated). -/
theorem site_census_of_noCall {site : Site} (parent : site ≠ .launch)
    (silent : NoCallSilent) : SiteCensus site := by
  intro h s u w d es inv mi network turn atSite step call
  cases d with
  | run i => exact .inl (site_runs_silent parent (siteRunCovered_of_machineInv parent) inv mi atSite step)
  | reply answers =>
    exact noCall_silent silent inv mi atSite parent (.inl ⟨answers, rfl⟩) step call
  | resume t answers =>
    exact noCall_silent silent inv mi atSite parent (.inr ⟨t, answers, rfl⟩) step call
  | schedule t =>
    obtain rfl := site_actor atSite parent t rfl
    exact .inl (pid1_schedule_silent mi step)
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact .inl (reap_silent step)
  | trigger file answers => exact (trigger_impossible mi step).elim
  | network id a => cases network

/-- `SiteCensus` at any non-launch site from `Pid1NotExec` alone. -/
theorem site_census_of_not_exec {site : Site} (parent : site ≠ .launch)
    (notExec : Pid1NotExec) : SiteCensus site :=
  site_census_of_noCall parent (noCallSilent_of_not_exec notExec)

end ProvableZdr.Gate.Proof.Receive
