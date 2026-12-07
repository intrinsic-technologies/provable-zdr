import ProvableZdr.Gate.Proof.Files.RefRelease

/-! # `RefKept` for exit, execve completion, signal delivery, and engine transitions

Proves `RefKept` (identical `fileSystem.metadata` and preserved `defaultActions`) for:
- Process exit and parent notification (`Exit.cleanup`, `Exit.advance`, `Exit.runStages`,
  `Exit.fatal`, `Exit.group`, `Syscalls.advanceExit`)
- `Execve.complete` and `Syscalls.finishExec`
- `Rseq.refresh`, `Rseq.onUserReturn`, `Engine.killProcessStep`, `Engine.deliverSignals`
- `Engine.completeSyscall`, `Engine.schedule`, `Engine.step` on `.run`, `.schedule`,
  `.reapExternal`, `.trigger`, `.network`, `notifyParent`, non-allow seccomp verdicts,
  and non-syscall `.reply` phases (`.exiting`, `.exec`, `.starting`). -/

namespace ProvableZdr.Gate.Proof.Files.Ref
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option quotPrecheck false
expose_eqn LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath as handleDeath_eq
expose_eqn LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk as exitWalk_eq
expose_eqn LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors as passOverAncestors_eq
expose_eqn LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.initAdopter as initAdopter_eq
expose_eqn LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.adoptChildren as adoptChildren_eq
expose_eqn LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.reparent as reparent_eq
expose_eqn LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit as checkInitExit_eq
expose_eqn LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal as execFatal_eq
expose_eqn LinuxUser.Rseq LinuxUser.Rseq.writeIdFields as rseqWriteIdFields_eq

/-! ## Process exit and parent notification (`ProcessExit.lean`) -/

theorem RefKept.prepareParentNotification {k u : KernelData} {pid q}
    (ok : k.prepareParentNotification pid = .ok (u, q)) : RefKept k u := by
  unfold KernelData.prepareParentNotification at ok
  dsimp +zetaHave only [throw, throwThe, MonadExceptOf.throw] at ok
  repeat' first
    | (cases ok; done)
    | (cases ok; first
        | exact RefKept.refl _
        | exact RefKept.eraseProcess _ _
        | (split <;> first | exact RefKept.reapProcess _ _ | exact RefKept.refl _))
    | split at ok

theorem RefKept.finishProcess {k u : KernelData} {pid status notifyStatus es}
    (ok : k.finishProcess pid status notifyStatus = .ok (u, es)) : RefKept k u := by
  unfold KernelData.finishProcess at ok
  dsimp +zetaHave only at ok
  obtain ⟨⟨k1, q⟩, hp, ok⟩ := except_bind_ok ok
  have h0 : RefKept k (k.modifyProcess pid fun p => { p with groupExit := some status, leaderExitStatus := some notifyStatus }) :=
    RefKept.modifyProcess k pid _ (fun _ => rfl)
  have h1 := h0.trans (RefKept.prepareParentNotification hp)
  cases q with
  | true => cases ok; exact h1.trans RefKept.of_fields
  | false => cases ok; exact h1

theorem RefKept.queueParentNotification {k u : KernelData} {pid alloc answers rem}
    (ok : k.queueParentNotification pid alloc answers = some (u, rem)) : RefKept k u := by
  unfold KernelData.queueParentNotification at ok
  dsimp +zetaHave only at ok
  cases h1 : k.process? pid with
  | none => simp [h1] at ok
  | some child =>
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at ok
    cases h2 : child.leaderExitStatus with
    | none => simp [h2] at ok
    | some ns =>
      simp only [h2, Option.bind_some] at ok
      cases h3 : child.parentThread with
      | none => simp [h3] at ok
      | some suggested =>
        simp only [h3, Option.bind_some] at ok
        cases h4 : k.task? suggested with
        | none => simp [h4] at ok
        | some t =>
          simp only [h4, Option.bind_some] at ok
          cases h5 : k.process? t.process with
          | none => simp [h5] at ok
          | some parent =>
            simp only [h5, Option.bind_some] at ok
            cases h6 : child.exitedLeader with
            | none => simp [h6] at ok
            | some leader =>
              simp only [h6, Option.bind_some] at ok
              have hfin (info : Signal.Info) (dumped : Option Bool) (remaining : List Answer)
                  (h : some (if ((parent.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0) then
                    (((k.wakeForSignal t.process suggested Signal.SIGCHLD).1.modifyProcess t.process fun p =>
                      { p with sharedPending := p.sharedPending ++ [info] }).modifyProcess pid fun p =>
                      { p with coreDumped := dumped }).reapProcess pid
                    else
                    ((k.wakeForSignal t.process suggested Signal.SIGCHLD).1.modifyProcess t.process fun p =>
                      { p with sharedPending := p.sharedPending ++ [info] }).modifyProcess pid fun p =>
                      { p with coreDumped := dumped }, remaining) = some (u, rem)) : RefKept k u := by
                cases h
                have ha := RefKept.wakeForSignal k t.process suggested Signal.SIGCHLD
                have hb := ha.trans (RefKept.modifyProcess _ t.process
                  (fun p => { p with sharedPending := p.sharedPending ++ [info] }) (fun _ => rfl))
                have hc := hb.trans (RefKept.modifyProcess _ pid
                  (fun p => { p with coreDumped := dumped }) (fun _ => rfl))
                split
                · exact hc.trans (RefKept.reapProcess _ pid)
                · exact hc
              cases alloc with
              | false => exact hfin _ _ _ ok
              | true =>
                cases answers with
                | nil => cases ok
                | cons a1 rest1 =>
                  cases a1 <;> try cases ok
                  cases rest1 with
                  | nil => cases ok
                  | cons a2 tail =>
                    cases a2 <;> try cases ok
                    dsimp +zetaHave only [guard, pure, Option.pure_def] at ok
                    split at ok <;> try cases ok
                    cases ns with
                    | exited n => exact hfin _ _ _ ok
                    | killed n core =>
                      cases core with
                      | false => exact hfin _ _ _ ok
                      | true =>
                        cases hcd : child.coreDumped with
                        | some d => simp only [hcd] at ok; exact hfin _ _ _ ok
                        | none =>
                          simp only [hcd] at ok
                          cases tail with
                          | nil => cases ok
                          | cons a3 rest3 =>
                            cases a3 with
                            | flag _ => exact hfin _ _ _ ok
                            | _ => cases ok

/-! ## `Exit` `SysM` actions (`Syscalls/Exit.lean`) -/

namespace RefWalk

theorem Action.selectChild {α : Type} (pidOf : α → ProcessId) (first : α) (others : List α) :
    Action (Syscalls.selectChild pidOf first others) := by
  unfold Syscalls.selectChild; repeat' ref_step

private theorem Action.exitHandleDeath (caller : Tid) (addr : BitVec 64) (pi pending : Bool) :
    Action ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath) caller addr pi pending) := by
  rw [handleDeath_eq]
  repeat' first
    | with_reducible apply Action.read32
    | with_reducible apply Action.write32
    | with_reducible apply Action.futexWakeAt
    | ref_step

private theorem Action.exitWalk (caller : Tid) (head offset pending : BitVec 64) (fuel : Nat) (tagged : BitVec 64) :
    Action ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk) caller head offset pending fuel tagged) := by
  induction fuel generalizing tagged with
  | zero => rw [exitWalk_eq]; exact Action.ret _
  | succ fuel ih =>
    rw [exitWalk_eq]
    repeat' first
      | with_reducible apply Action.read64
      | with_reducible apply Action.exitHandleDeath
      | with_reducible apply ih
      | ref_step

theorem Action.exitCleanup (tid : Tid) (task : Task) (shared : Bool) :
    Action (Exit.cleanup tid task shared) := by
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible apply Action.read64
    | with_reducible apply Action.write32
    | with_reducible apply Action.futexWakeAt
    | with_reducible apply Action.exitWalk
    | with_reducible apply Action.exitHandleDeath
    | ref_step

theorem Action.checkInitExit (k : KernelData) (pid : ProcessId) :
    Action ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit) k pid) := by
  rw [checkInitExit_eq]; exact Action.liftRequire _

theorem Action.commitGroup (pid : ProcessId) (status : ExitStatus) :
    Action ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status) := by
  apply From.action; intro k
  rw [commit_group_eq]
  refine From.getContext _ fun ctx saved => ?_
  dsimp +zetaHave only
  split
  · rename_i group _
    refine From.seq ?_ (fun _ => From.of_action (Action.ret _))
    apply From.set
    let k1 : KernelData := { ctx.kernel with pendingExecs := ctx.kernel.pendingExecs.filter fun t _ =>
      !((ctx.kernel.task? t).any (fun task : Task => task.process == pid)) }
    let st := group.groupExit.getD status
    let k2 : KernelData := k1.modifyProcess pid fun p => { p with groupExit := some st }
    have h1 : RefKept ctx.kernel k1 := RefKept.of_erase
    have h2 : RefKept k1 k2 := RefKept.modifyProcess k1 pid _ (fun _ => rfl)
    refine (saved.trans (h1.trans h2)).trans ?_
    exact List.foldlRecOn (motive := RefKept k2) (ctx.kernel.threadsInOrder pid)
      (fun u p => Exit.beginThread u p.1 p.2 st false) (RefKept.refl k2)
      (fun u ih p _ => ih.trans (RefKept.beginThread u p.1 p.2 st false))
  · intro _ _ _ _ ran; cases ran

private theorem readAnswer_kernel {ctx mid : Context} {ans}
    (h : readAnswer.run ctx = .ok (ans, mid)) : mid.kernel = ctx.kernel := by
  cases ctx with | mk _ ansList _ _ _ => cases ansList <;> cases h; rfl

private theorem liftM_mapError_run {ε α : Type} {f : ε → Stop} {e : Except ε α} {ctx mid : Context} {v : α}
    (h : (liftM (e.mapError f) : SysM α).run ctx = .ok (v, mid)) :
    e = .ok v ∧ mid = ctx := by
  cases e with
  | error err => cases h
  | ok a => cases h; exact ⟨rfl, rfl⟩

/-- A step that leaves the kernel untouched (reply reads and choices). -/
private def KeepsKernel {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, op.run ctx = .ok (v, last) → last.kernel = ctx.kernel

private theorem KeepsKernel.bind {α β : Type} {a : SysM α} {f : α → SysM β}
    (ha : KeepsKernel a) (hf : ∀ x, KeepsKernel (f x)) : KeepsKernel (a >>= f) := by
  intro ctx last v ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact (hf x r2).trans (ha r1)

private theorem KeepsKernel.ret {α : Type} (x : α) : KeepsKernel (pure x : SysM α) := by
  rintro _ _ _ ⟨⟩; rfl

private theorem KeepsKernel.stop {α : Type} (err : Stop) : KeepsKernel (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

private theorem KeepsKernel.getState : KeepsKernel (get : SysM Context) := by
  rintro _ _ _ ⟨⟩; rfl

private theorem KeepsKernel.answer : KeepsKernel readAnswer := fun ran => readAnswer_kernel ran

private theorem KeepsKernel.mapConst {α β : Type} (v : β) {a : SysM α} (ha : KeepsKernel a) :
    KeepsKernel (Functor.mapConst v a) := by
  intro ctx last x ran
  rw [show Functor.mapConst v a = (a >>= fun _ => pure v) from rfl] at ran
  exact KeepsKernel.bind ha (fun _ => KeepsKernel.ret v) ran

local macro "keep_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KeepsKernel.getState
  | with_reducible exact KeepsKernel.answer
  | with_reducible exact KeepsKernel.mapConst _ KeepsKernel.answer
  | with_reducible apply KeepsKernel.ret
  | with_reducible apply KeepsKernel.stop
  | with_reducible refine KeepsKernel.bind ?_ (fun _ => ?_)
  | split)

private theorem KeepsKernel.readIfNext (answer : Answer) : KeepsKernel (Syscalls.readIfNext answer) := by
  unfold Syscalls.readIfNext peekAnswer? discard; repeat' keep_step

private theorem KeepsKernel.subreaperChoice : KeepsKernel Exit.SubreaperChoice.read := by
  unfold Exit.SubreaperChoice.read; repeat' keep_step

private theorem KeepsKernel.reaperChoice (tid : Tid) : KeepsKernel (Exit.ReaperChoice.read tid) := by
  unfold Exit.ReaperChoice.read; repeat' keep_step

private theorem KeepsKernel.yieldChoice : KeepsKernel Exit.YieldChoice.read := by
  unfold Exit.YieldChoice.read
  repeat' first | exact KeepsKernel.readIfNext _ | keep_step

private theorem KeepsKernel.lastHolderChoice (external : Bool) (holders : List Tid) :
    KeepsKernel (Exit.LastHolderChoice.read external holders) := by
  unfold Exit.LastHolderChoice.read; repeat' keep_step

theorem Action.readIfNext (answer : Answer) : Action (Syscalls.readIfNext answer) := by
  intro ctx last v ran; rw [KeepsKernel.readIfNext answer ran]; exact RefKept.refl _

theorem Action.yieldChoice : Action Exit.YieldChoice.read := by
  intro ctx last v ran; rw [KeepsKernel.yieldChoice ran]; exact RefKept.refl _

theorem Action.lastHolderChoice (external : Bool) (holders : List Tid) :
    Action (Exit.LastHolderChoice.read external holders) := by
  intro ctx last v ran; rw [KeepsKernel.lastHolderChoice external holders ran]; exact RefKept.refl _

private theorem readWith_ok {α : Type} {reader : List Answer → Option (α × List Answer)}
    {c l : Context} {v : α} (ran : (readWith reader).run c = .ok (v, l)) :
    ∃ rest, reader c.answers = some (v, rest) ∧ l = { c with answers := rest } := by
  unfold readWith at ran
  obtain ⟨c0, m0, hget, ran⟩ := run_bind_ok ran
  cases hget
  split at ran
  · next value rest heq =>
    obtain ⟨_, m1, rm, rfin⟩ := run_bind_ok ran
    cases rm; cases rfin
    exact ⟨rest, heq, rfl⟩
  · cases ran

/-- `releaseDeparted` lifted into `SysM`: the released kernel keeps the metadata. -/
theorem Ends.liftRelease {k s : KernelData} {tasks : List Task} {f : KernelData → SysM Outcome}
    (hm : RefKept k s) (hf : ∀ u, RefKept k u → Ends k (f u)) :
    Ends k (liftM ((s.releaseDeparted tasks).mapError Stop.gap) >>= f) := by
  intro c last v prior ran
  obtain ⟨u, c1, hl, rest⟩ := run_bind_ok ran
  obtain ⟨hrel, rfl⟩ := liftM_mapError_run hl
  exact hf u (hm.trans (RefKept.releaseDeparted (KernelData.releaseDepartedE_of_ok hrel))) prior rest

/-- `setReleased` keeps any kernel the metadata reached. -/
private theorem From.released {k u : KernelData} (hm : RefKept k u) : From k (setReleased u) := by
  intro ctx last v _ ran
  rw [setReleased_run] at ran
  cases ran
  exact hm

private theorem passOverAncestors_meta (intervening : List ProcessId) {k : KernelData}
    {ctx last : Context} {u : KernelData}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) k intervening).run ctx = .ok (u, last)) :
    RefKept k u ∧ last.kernel = ctx.kernel := by
  rw [passOverAncestors_eq] at ran
  dsimp +zetaHave only at ran
  obtain ⟨u', mid, hloop, hret⟩ := run_bind_ok ran
  cases hret
  suffices ∀ (xs : List ProcessId) (a : KernelData) (c1 c2 : Context) (r : KernelData),
      (forIn xs a (fun ancestor kernel =>
        if (kernel.aliveThread? ancestor).isSome then
          match (kernel.process? ancestor).bind (·.childSubreaper.toOption) with
          | some true => do
            let _ ← (throw (Stop.input ReplyError.invalid) : SysM Unit)
            pure (ForInStep.yield kernel)
          | some false => pure (ForInStep.yield kernel)
          | none => pure (ForInStep.yield (kernel.modifyProcess ancestor fun p => { p with childSubreaper := .known false }))
        else pure (ForInStep.yield kernel))).run c1 = .ok (r, c2) →
      RefKept a r ∧ c2.kernel = c1.kernel by
    exact this intervening k ctx last u hloop
  intro xs
  induction xs with
  | nil =>
    intro a c1 c2 r h
    simp only [List.forIn_nil] at h; cases h; exact ⟨RefKept.refl a, rfl⟩
  | cons x xs ih =>
    intro a c1 c2 r h
    rw [List.forIn_cons] at h
    obtain ⟨w, c', h1, h2⟩ := run_bind_ok h
    by_cases hal : (a.aliveThread? x).isSome = true
    · simp only [hal, ite_true] at h1
      cases ha : a.process? x with
      | none =>
        simp only [ha, Option.bind_none] at h1; cases h1
        obtain ⟨hrest, hk⟩ := ih _ c1 c2 r h2
        exact ⟨(RefKept.modifyProcess a x (fun p => { p with childSubreaper := .known false }) (fun _ => rfl)).trans hrest, hk⟩
      | some p =>
        cases hp : p.childSubreaper.toOption with
        | none =>
          simp only [ha, Option.bind_some, hp] at h1; cases h1
          obtain ⟨hrest, hk⟩ := ih _ c1 c2 r h2
          exact ⟨(RefKept.modifyProcess a x (fun p => { p with childSubreaper := .known false }) (fun _ => rfl)).trans hrest, hk⟩
        | some b =>
          cases b with
          | false => simp only [ha, Option.bind_some, hp] at h1; cases h1; exact ih a c1 c2 r h2
          | true =>
            simp only [ha, Option.bind_some, hp] at h1
            obtain ⟨_, _, hthrow, _⟩ := run_bind_ok h1; cases hthrow
    · simp only [hal, Bool.false_eq_true, ite_false] at h1
      cases h1; exact ih a c1 c2 r h2

private theorem initAdopter_meta {k : KernelData} {ctx last : Context} {u : KernelData} {t : Tid}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.initAdopter) k).run ctx = .ok ((u, t), last)) :
    RefKept k u ∧ last.kernel = ctx.kernel := by
  rw [initAdopter_eq] at ran
  dsimp +zetaHave only at ran
  split at ran
  · split at ran
    · cases ran; exact ⟨RefKept.refl k, rfl⟩
    · split at ran
      · split at ran
        · cases ran; exact ⟨RefKept.refl k, rfl⟩
        · cases ran; exact ⟨RefKept.refl k, rfl⟩
        · obtain ⟨choice, mid, ha, ran⟩ := run_bind_ok ran
          cases ran
          exact ⟨RefKept.modifyProcess k .namespaceInit _ (fun _ => rfl), KeepsKernel.subreaperChoice ha⟩
      · cases ran; exact ⟨RefKept.refl k, rfl⟩
  · cases ran; exact ⟨RefKept.refl k, rfl⟩

private theorem adoptChildren_meta {k : KernelData} {children adopter} {ctx last : Context} {u : KernelData}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.adoptChildren) k children adopter).run ctx = .ok (u, last)) :
    RefKept k u ∧ last.kernel = ctx.kernel := by
  rw [adoptChildren_eq] at ran
  dsimp +zetaHave only at ran
  have hk0 : RefKept k (k.reparentChildren children (some adopter)) :=
    RefKept.reparentChildren k children (some adopter)
  have hloop_fn : ∀ (rem : List ProcessId) (a : KernelData) (c1 c2 : Context) (r : KernelData),
      (forIn rem a (fun pid kernel => do
        let p ← liftM ((kernel.prepareParentNotification pid).mapError Stop.gap)
        pure (ForInStep.yield p.1)) : SysM KernelData).run c1 = Except.ok (r, c2) →
      RefKept a r ∧ c2.kernel = c1.kernel := by
    intro rem a c1 c2 r hl
    induction rem generalizing a c1 with
    | nil => simp only [List.forIn_nil] at hl; cases hl; exact ⟨RefKept.refl _, rfl⟩
    | cons pid ps ih =>
      rw [List.forIn_cons] at hl
      obtain ⟨w, c0, hs, htail⟩ := run_bind_ok hl
      obtain ⟨⟨p1, _⟩, c0', hp1, hw⟩ := run_bind_ok hs
      obtain ⟨hp, hc0⟩ := liftM_mapError_run hp1
      subst c0'
      cases hw
      obtain ⟨hrest, hk⟩ := ih p1 c1 htail
      exact ⟨(RefKept.prepareParentNotification hp).trans hrest, hk⟩
  cases hz : children.filter (fun pid => ((k.reparentChildren children (some adopter)).process? pid).any (·.exitStatus.isSome)) with
  | nil =>
    rw [hz] at ran; cases ran; exact ⟨hk0, rfl⟩
  | cons first others =>
    rw [hz] at ran
    obtain ⟨⟨prep, queue⟩, mid1, hprep, ran⟩ := run_bind_ok ran
    obtain ⟨hp, hmid1⟩ := liftM_mapError_run hprep
    subst mid1
    have hprep_m := RefKept.prepareParentNotification hp
    cases queue with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      obtain ⟨u', c', hloop, hret⟩ := run_bind_ok ran
      cases hret
      obtain ⟨hfin, hkf⟩ := hloop_fn others prep ctx last u hloop
      exact ⟨(hk0.trans hprep_m).trans hfin, hkf⟩
    | true =>
      simp only [ite_true] at ran
      obtain ⟨alloc, c1, ha, ran⟩ := run_bind_ok ran
      have hc1 : c1.kernel = ctx.kernel := by
        unfold readSucceedsOr at ha
        obtain ⟨ans, c0, h0, h1⟩ := run_bind_ok ha
        have h0k := readAnswer_kernel h0
        split at h1 <;> cases h1; exact h0k
      cases alloc with
      | true =>
        simp only [ite_true] at ran
        obtain ⟨pid, c2, hpid, ran⟩ := run_bind_ok ran
        have hc2 : c2.kernel = ctx.kernel := by
          unfold Syscalls.selectChild at hpid
          split at hpid
          · cases hpid; exact hc1
          · obtain ⟨ans, c0, h0, h1⟩ := run_bind_ok hpid
            have h0k := readAnswer_kernel h0
            cases ans with
            | value v =>
              cases hfind : List.find? (fun child => (id child).val == v) (first :: others) with
              | none => simp only [hfind] at h1; cases h1
              | some ch => simp only [hfind] at h1; cases h1; exact h0k.trans hc1
            | _ => cases h1
        obtain ⟨queued, cq, rq, ran⟩ := run_bind_ok ran
        obtain ⟨rest, hq, rfl⟩ := readWith_ok rq
        try dsimp only at ran
        obtain ⟨u', c5, hloop, hret⟩ := run_bind_ok ran
        cases hret
        obtain ⟨hfin, hkf⟩ := hloop_fn _ queued _ last u hloop
        exact ⟨(hk0.trans (RefKept.queueParentNotification hq)).trans hfin, hkf.trans hc2⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at ran
        obtain ⟨pid, c2, hpid, ran⟩ := run_bind_ok ran
        cases hpid
        obtain ⟨queued, cq, rq, ran⟩ := run_bind_ok ran
        obtain ⟨rest, hq, rfl⟩ := readWith_ok rq
        try dsimp only at ran
        obtain ⟨u', c5, hloop, hret⟩ := run_bind_ok ran
        cases hret
        obtain ⟨hfin, hkf⟩ := hloop_fn _ queued _ last u hloop
        exact ⟨(hk0.trans (RefKept.queueParentNotification hq)).trans hfin, hkf.trans hc1⟩

private theorem reparent_meta {k : KernelData} {tid task} {ctx last : Context} {u : KernelData}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.reparent) k tid task).run ctx = .ok (u, last)) :
    RefKept k u ∧ last.kernel = ctx.kernel := by
  rw [reparent_eq] at ran
  dsimp +zetaHave only at ran
  by_cases hinit : (task.process == ProcessId.namespaceInit && tid == k.namespaceReaper) = true
  · simp only [hinit, ite_true] at ran
    cases hsib : k.aliveThread? task.process with
    | some id =>
      simp only [hsib] at ran
      split at ran
      · cases ran; exact ⟨RefKept.of_fields, rfl⟩
      · cases ran; exact ⟨(RefKept.of_fields).trans (RefKept.reparentChildren _ _ _), rfl⟩
    | none =>
      simp only [hsib] at ran
      obtain ⟨_, c1, hchk, ran⟩ := run_bind_ok ran
      have hc1 : c1 = ctx := by
        rw [checkInitExit_eq] at hchk
        unfold liftRequire at hchk
        split at hchk <;> cases hchk; rfl
      subst c1
      obtain ⟨u', c2, hloop, hret⟩ := run_bind_ok ran
      simp only [pure] at hret
      obtain ⟨rfl, rfl⟩ := hret
      have loop : ∀ {α : Type} (xs : List α) (f : α → KernelData → SysM (ForInStep KernelData))
          (a r : KernelData) (c1 c2 : Context),
          (∀ x cur w c1' c2', (f x cur).run c1' = Except.ok (w, c2') →
            match w with | .done v | .yield v => RefKept cur v ∧ c2'.kernel = c1'.kernel) →
          (forIn xs a f).run c1 = Except.ok (r, c2) → RefKept a r ∧ c2.kernel = c1.kernel := by
        intro α xs f
        induction xs with
        | nil => intro a r c1 c2 _ h; simp only [List.forIn_nil] at h; cases h; exact ⟨RefKept.refl _, rfl⟩
        | cons x xs ih =>
          intro a r c1 c2 hstep h
          rw [List.forIn_cons] at h
          obtain ⟨w, c0, h1, h2⟩ := run_bind_ok h
          have hs := hstep x a w c1 c0 h1
          cases w with
          | done v => cases h2; exact hs
          | yield v =>
            obtain ⟨hr, hk⟩ := ih v r c0 c2 hstep h2
            exact ⟨hs.1.trans hr, hk.trans hs.2⟩
      refine loop _ _ k u ctx last (fun ⟨pid, child⟩ cur w c1' c2' hs => ?_) hloop
      dsimp only at hs
      by_cases hne : (pid != ProcessId.namespaceInit) = true
      · simp only [hne, ite_true] at hs
        by_cases hown : (child.exitStatus.isSome &&
            (child.parentThread == some tid || cur.parentProcess? child == some ProcessId.namespaceInit)) = true
        · simp only [hown, ite_true] at hs; cases hs; exact ⟨RefKept.reapProcess cur pid, rfl⟩
        · simp only [hown, Bool.false_eq_true, ite_false] at hs
          obtain ⟨_, _, hthrow, _⟩ := run_bind_ok hs; cases hthrow
      · simp only [hne, Bool.false_eq_true, ite_false] at hs; cases hs; exact ⟨RefKept.refl cur, rfl⟩
  · simp only [hinit, Bool.false_eq_true, ite_false] at ran
    by_cases h1 : (k.childrenOf tid).isEmpty = true
    · simp only [h1, ite_true] at ran; cases ran; exact ⟨RefKept.refl k, rfl⟩
    · simp only [h1, Bool.false_eq_true, ite_false] at ran
      cases h2 : k.aliveThread? task.process with
      | some id => simp only [h2] at ran; cases ran; exact ⟨RefKept.reparentChildren _ _ _, rfl⟩
      | none =>
        simp only [h2] at ran
        by_cases h3 : ((k.task? k.namespaceReaper).any (fun x : Task => x.process == ProcessId.namespaceInit) &&
            task.process == ProcessId.namespaceInit) = true
        · simp only [h3, ite_true] at ran; cases ran; exact ⟨RefKept.reparentChildren _ _ _, rfl⟩
        · simp only [h3, Bool.false_eq_true, ite_false] at ran
          by_cases h4 : (((k.task? k.namespaceReaper).any (fun x : Task => x.process == ProcessId.namespaceInit) &&
              (k.ancestors task.process).contains ProcessId.namespaceInit) &&
              !((k.ancestors task.process).takeWhile (· != ProcessId.namespaceInit)).any fun pid =>
                (k.aliveThread? pid).isSome && (k.process? pid).any (fun p : Process => p.childSubreaper.toOption != some false)) = true
          · simp only [h4, ite_true] at ran
            obtain ⟨⟨upd, ad⟩, c1, hi, ran⟩ := run_bind_ok ran
            obtain ⟨ha1, hk1⟩ := initAdopter_meta hi
            obtain ⟨ha2, hk2⟩ := adoptChildren_meta ran
            exact ⟨ha1.trans ha2, hk2.trans hk1⟩
          · simp only [h4, Bool.false_eq_true, ite_false] at ran
            by_cases h5 : (!k.tasks.toList.any (fun x : Tid × Task => !x.2.pfExiting)) = true
            · simp only [h5, ite_true] at ran; cases ran; exact ⟨RefKept.reparentChildren _ _ _, rfl⟩
            · simp only [h5, Bool.false_eq_true, ite_false] at ran
              obtain ⟨⟨reaper, _⟩, c1, ha1, ran⟩ := run_bind_ok ran
              have hk1 := KeepsKernel.reaperChoice tid ha1
              dsimp only at ran
              by_cases h7 : (reaper == ProcessId.namespaceInit.val &&
                  (k.task? k.namespaceReaper).any (fun x : Task => x.process == ProcessId.namespaceInit)) = true
              · simp only [h7, ite_true] at ran
                obtain ⟨u1, c2, hp, ran⟩ := run_bind_ok ran
                obtain ⟨ha1, hk2⟩ := passOverAncestors_meta _ hp
                obtain ⟨⟨u2, ad⟩, c3, hi, ran⟩ := run_bind_ok ran
                obtain ⟨ha2, hk3⟩ := initAdopter_meta hi
                obtain ⟨ha3, hk4⟩ := adoptChildren_meta ran
                exact ⟨(ha1.trans ha2).trans ha3, (hk4.trans hk3).trans (hk2.trans hk1)⟩
              · simp only [h7, Bool.false_eq_true, ite_false] at ran
                by_cases h8 : (k.signalGroup? ⟨reaper⟩).isSome = true
                · simp only [h8, ite_true] at ran
                  cases h9 : k.process? ⟨reaper⟩ with
                  | none => simp only [h9] at ran; cases ran
                  | some group =>
                    simp only [h9] at ran
                    by_cases hsub : (((k.ancestors task.process).takeWhile (· != ProcessId.namespaceInit)).contains ⟨reaper⟩ &&
                        group.childSubreaper.toOption != some false) = true
                    · simp only [hsub, ite_true] at ran
                      cases h10 : k.aliveThread? ⟨reaper⟩ with
                      | none => simp only [h10] at ran; cases ran
                      | some adopter =>
                        simp only [h10] at ran
                        obtain ⟨u1, c2, hp, ran⟩ := run_bind_ok ran
                        obtain ⟨ha1, hk2⟩ := passOverAncestors_meta _ hp
                        have hmod : RefKept u1 (if group.childSubreaper.toOption.isNone then
                            u1.modifyProcess ⟨reaper⟩ fun p => { p with childSubreaper := .known true } else u1) := by
                          split
                          · exact RefKept.modifyProcess u1 _ _ (fun _ => rfl)
                          · exact RefKept.refl u1
                        obtain ⟨ha2, hk3⟩ := adoptChildren_meta ran
                        exact ⟨(ha1.trans hmod).trans ha2, (hk3.trans hk2).trans hk1⟩
                    · simp only [hsub, Bool.false_eq_true, ite_false] at ran; cases ran
                · simp only [h8, Bool.false_eq_true, ite_false] at ran
                  have hrest_ext (b : Bool)
                      (hr : (if ((k.task? k.namespaceReaper).any (fun x : Task => x.process == ProcessId.namespaceInit) &&
                          (k.ancestors task.process).contains ProcessId.namespaceInit ||
                          b && reaper != ProcessId.namespaceInit.val) = true then
                          throw (Stop.input ReplyError.invalid)
                        else do
                          let updated ← (privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) k
                            ((k.ancestors task.process).takeWhile (· != ProcessId.namespaceInit))
                          pure (updated.reparentChildren (k.childrenOf tid) none (.pid (BitVec.ofNat 32 reaper))) : SysM KernelData).run c1 = Except.ok (u, last)) :
                      RefKept k u ∧ last.kernel = ctx.kernel := by
                    by_cases hb : ((k.task? k.namespaceReaper).any (fun x : Task => x.process == ProcessId.namespaceInit) &&
                        (k.ancestors task.process).contains ProcessId.namespaceInit ||
                        b && reaper != ProcessId.namespaceInit.val) = true
                    · simp only [hb, ite_true] at hr; cases hr
                    · simp only [hb, Bool.false_eq_true, ite_false] at hr
                      obtain ⟨u1, c2, hp, hr⟩ := run_bind_ok hr
                      obtain ⟨ha1, hk2⟩ := passOverAncestors_meta _ hp
                      cases hr
                      exact ⟨ha1.trans (RefKept.reparentChildren _ _ _ _), hk2.trans hk1⟩
                  exact hrest_ext _ ran

theorem Yields.exitAdvance (work : Task.ExitWork) (clear : Option Bool := none) :
    Yields (Exit.advance work clear) := by
  apply Ends.yields; intro k
  unfold Exit.advance
  refine Ends.seq (From.of_action Action.current) fun tid => ?_
  refine Ends.seq (From.of_action Action.task) fun task => ?_
  refine Ends.getContext _ fun ctx saved => ?_
  dsimp +zetaHave only
  cases hst : work.stage with
  | cleanup =>
    dsimp +zetaHave only
    split
    · refine Ends.seq (From.of_action (Action.write32 _ _)) fun _ => ?_
      refine Ends.seq (From.of_action (Action.modifyKernel _ fun _ => RefKept.of_fields)) fun _ =>
        Ends.of_yields Yields.exits
    · split
      · refine Ends.seq (From.of_action (Action.modifyKernel _ fun _ => RefKept.of_fields)) fun _ =>
          Ends.of_yields Yields.exits
      · refine Ends.seq (From.of_action (Action.exitCleanup tid task _)) fun _ => ?_
        refine Ends.seq (From.of_action (Action.modifyKernel _ fun _ => RefKept.of_fields)) fun _ =>
          Ends.of_yields Yields.exits
  | release =>
    dsimp +zetaHave only
    exact Ends.liftRelease (saved.trans RefKept.of_fields) fun u hu =>
      Ends.seq (From.released hu) fun _ => Ends.of_yields Yields.exits
  | notify =>
    dsimp +zetaHave only
    let k1 := ctx.kernel.retireSignalTarget task.process tid
    let k2 := if tid == task.process.leaderTid then k1.rememberLeader task.process else k1
    let k3 : KernelData := { k2 with
      current := none, tasks := k2.tasks.erase tid,
      time.observations := k2.time.observations.erase (.threadCpu tid) }
    have hk3 : RefKept k k3 := by
      have h1 : RefKept ctx.kernel k1 := RefKept.retireSignalTarget _ _ _
      have h2 : RefKept k1 k2 := by
        dsimp only [k2]; split
        · exact RefKept.rememberLeader _ _
        · exact RefKept.refl _
      exact ((saved.trans h1).trans h2).trans RefKept.of_fields
    intro c0 last out _ ran
    obtain ⟨k4, c', hrep, hbranch⟩ := run_bind_ok ran
    obtain ⟨hm4, _⟩ := reparent_meta hrep
    have hk4 : RefKept k k4 := hk3.trans hm4
    split at hbranch
    · obtain ⟨_, c1, hset, hret⟩ := run_bind_ok hbranch
      cases hset; cases hret
      exact ⟨hk4, fun _ _ h => by cases h⟩
    · obtain ⟨_, c'', hchk, hbranch⟩ := run_bind_ok hbranch
      split at hbranch
      · obtain ⟨⟨k5, es⟩, c3, hfin, hbranch⟩ := run_bind_ok hbranch
        obtain ⟨hf, _⟩ := liftM_mapError_run hfin
        obtain ⟨_, c4, hmod, hret⟩ := run_bind_ok hbranch
        cases hmod; cases hret
        exact ⟨hk4.trans (RefKept.finishProcess hf), fun _ _ h => by cases h⟩
      · obtain ⟨_, _, hthrow, _⟩ := run_bind_ok hbranch
        cases hthrow

theorem Action.exitRunStages (tid : Tid) (stages : List Task.ExitStage := [.cleanup, .release, .notify])
    (clear : Option Bool := none) : Action (Exit.runStages tid stages clear) := by
  unfold Exit.runStages
  dsimp +zetaHave only
  refine Action.bind (Action.forIn_list _ PUnit.unit _ fun due _ => ?_) fun _ => Action.ret ()
  apply From.action; intro k
  refine From.getContext _ fun ctx saved => ?_
  split
  · split
    · refine From.seq (From.set (saved.trans RefKept.of_fields)) fun _ => ?_
      refine From.seq (From.of_action (fun ran => (Yields.exitAdvance _ clear ran).1)) fun _ =>
        From.of_action (Action.ret _)
    · exact From.of_action (Action.ret _)
  · exact From.of_action (Action.ret _)

theorem Yields.exitFatal (pid : ProcessId) (status : ExitStatus) : Yields (Exit.fatal pid status) := by
  unfold Exit.fatal
  dsimp +zetaHave only
  refine Yields.bind Action.getContext fun _ => ?_
  refine Yields.bind (Action.checkInitExit _ _) fun _ => ?_
  refine Yields.bind (Action.commitGroup _ _) fun _ => ?_
  refine Yields.bind Action.getContext fun _ => ?_
  refine Yields.bind (Action.modifyKernel _ fun _ => RefKept.of_fields) fun _ => ?_
  split
  · refine Yields.bind (Action.forIn_list _ PUnit.unit _ fun _ _ => ?_) fun _ => Yields.exits
    exact Action.bind (Action.exitRunStages _) fun _ => Action.ret _
  · exact Yields.exits

theorem Yields.exitGroup (status : BitVec 32) : Yields (Exit.group status) := by
  unfold Exit.group
  dsimp +zetaHave only
  refine Yields.bind Action.current fun _ => ?_
  refine Yields.bind Action.task fun _ => ?_
  refine Yields.bind Action.getContext fun _ => ?_
  refine Yields.bind (Action.checkInitExit _ _) fun _ => ?_
  refine Yields.bind (Action.commitGroup _ _) fun _ => ?_
  split
  · exact Yields.stop _
  · refine Yields.bind Action.yieldChoice fun y => ?_
    split
    · refine Yields.bind (Action.modifyKernel _ fun _ => RefKept.of_fields) fun _ => Yields.exits
    · refine Yields.bind Action.getContext fun _ => ?_
      refine Yields.bind (Action.lastHolderChoice _ _) fun choice => ?_
      obtain ⟨holder, _⟩ := choice
      dsimp only
      refine Yields.bind (Action.exitRunStages _ _ _) fun _ => ?_
      refine Yields.bind (Action.forIn_list _ PUnit.unit _ fun _ _ => ?_) fun _ => Yields.exits
      split
      · exact Action.bind (Action.exitRunStages _ _ _) fun _ => Action.ret _
      · exact Action.ret _

/-! ## `Execve.complete` and `Syscalls.finishExec` -/

theorem Action.mapConst {α β : Type} (v : β) {a : SysM α} (ha : Action a) :
    Action (Functor.mapConst v a) := by
  intro ctx last x ran
  rw [show Functor.mapConst v a = (a >>= fun _ => pure v) from rfl] at ran
  exact Action.bind ha (fun _ => Action.ret v) ran

theorem Yields.execFatal (file : FileId) :
    Yields ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file) := by
  rw [execFatal_eq]
  refine Yields.bind Action.task fun task => ?_
  refine Yields.bind (by rintro _ _ _ ⟨⟩; exact RefKept.refl _) fun _ => ?_
  refine Yields.bind (Action.modifyKernel _ fun k => RefKept.clearUnkillable k task.process) fun _ =>
    Yields.exitFatal task.process _

/-- The exec image of `file` with `interpreter` names only `file` and the interpreter's file: its
executable is `file`, its interpreter the interpreter's file, and ELF and anonymous regions
introduce no other inode (the region half of the exec-image fact). -/
theorem exec_image_below {n file : Nat} {interpreter : Option Loader.Interpreter}
    (small : ∀ id ∈ file :: (interpreter.map (·.file)).toList, id < n) (layout : Loader.Layout)
    (exe : Loader.Executable) (input : Loader.Input) (choice : Loader.Choice) (backing) :
    let sp := (layout.image exe input choice backing (some file) interpreter).space
    (∀ i, sp.executable = some i → i < n) ∧ (∀ i, sp.interpreter = some i → i < n) ∧
      Files.regionsBelow n sp := by
  refine ⟨?_, ?_, ?_⟩
  · rintro i eq
    obtain rfl : file = i := Option.some.inj eq
    exact small _ List.mem_cons_self
  · intro i eq
    change interpreter.map (·.file) = some i at eq
    exact small i (List.mem_cons_of_mem _ (by rw [eq]; exact List.mem_singleton_self _))
  · have segment (exe : Loader.Executable) (im : Loader.Image) (seg : Loader.LoadSegment)
        (old : Files.regionsBelow n im.space) :
        Files.regionsBelow n (Loader.mapSegment exe im seg).space := by
      have elf : Files.regionsBelow n (Loader.mapFile exe im seg).space := by
        rw [VM.mapFile_eq]
        split
        · apply Files.regions_mapFresh @old
          trivial
        · exact @old
      unfold Loader.mapSegment Loader.mapBss
      split
      · intro i r hit
        exact Files.regions_mapFresh @elf _ _ _ _ .privateAnonymous false trivial hit
      · exact @elf
    have fold (exe : Loader.Executable) (off : Nat) (xs : List Loader.LoadSegment) (im : Loader.Image)
        (old : Files.regionsBelow n im.space) :
        Files.regionsBelow n (xs.foldl (fun a seg =>
          Loader.mapSegment exe a (seg.shift off)) im).space := by
      induction xs generalizing im with
      | nil => exact @old
      | cons seg xs ih => exact ih _ (segment _ _ _ @old)
    unfold Loader.Layout.image
    cases interpreter with
    | none =>
      apply fold
      apply Files.regions_mapFresh (kind := .privateAnonymous)
      · intro i r hit
        contradiction
      · trivial
    | some interp =>
      apply fold
      apply fold
      apply Files.regions_mapFresh (kind := .privateAnonymous)
      · intro i r hit
        contradiction
      · trivial

/-- Installing the exec image of a file below the bound keeps the bound. -/
theorem exec_install_references {n : Nat} {k : KernelData} (old : BoundedReferences n k)
    {file : Nat} {interpreter : Option Loader.Interpreter}
    (small : ∀ id ∈ file :: (interpreter.map (·.file)).toList, id < n) (layout : Loader.Layout)
    (exe : Loader.Executable)
    (input : Loader.Input) (choice : Loader.Choice) (backing) (sid : AddressSpaceId)
    (bk tasks procs fts) :
    BoundedReferences n
      { k with backing := bk, tasks := tasks, processes := procs, fileTables := fts,
               spaces := k.spaces.insert sid
                 (layout.image exe input choice backing (some file) interpreter).space } := by
  refine ⟨old.tree, old.cwd, old.opened, ?_, old.execs⟩
  rintro ⟨sid', sp⟩ mem
  have lookup := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (k.spaces.insert sid _)[sid']? = some sp at lookup
  rw [Std.TreeMap.getElem?_insert] at lookup
  split at lookup
  · cases lookup
    obtain ⟨exe', interp', reg⟩ := exec_image_below small layout exe input choice backing
    exact ⟨exe', interp', fun p hp => reg (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)⟩
  · exact old.spaces (sid', sp) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr lookup)

/-- `Execve.complete` from `k`, for a pending exec whose files (the executable and the opened
interpreter) are below `k`'s cursor whenever the reference bound holds at `k` (the files `execve`
read from the tree of its entry kernel). -/
theorem Ends.execveComplete {k : KernelData} (work : PendingExec)
    (small : Kept k.fileSystem.nextFile k → ∀ id ∈ work.files, id < k.fileSystem.nextFile) :
    Ends k (Execve.complete work) := by
  unfold Execve.complete
  refine Ends.seq (From.of_action Action.current) fun callerId => ?_
  refine Ends.seq (From.of_action Action.task) fun caller => ?_
  refine Ends.getContext _ fun ctx saved => ?_
  dsimp +zetaHave only
  split
  · exact Ends.of_yields (Yields.stop _)
  · refine Ends.seq (From.set ?_) fun _ => ?_
    · have h1 : RefKept ctx.kernel (if callerId == caller.process.leaderTid then ctx.kernel else
          ctx.kernel.reparentChildren (ctx.kernel.childrenOf callerId) (some caller.process.leaderTid)) := by
        split
        · exact RefKept.refl _
        · exact RefKept.reparentChildren _ _ _
      exact ((saved.trans h1).trans (RefKept.modifyProcess _ caller.process
        (fun p => { p with exitedLeader := none, signalTarget := none }) (fun _ => rfl))).trans RefKept.of_erase
    refine Ends.seq (From.of_action (Action.exitCleanup _ _ _)) fun _ => ?_
    refine Ends.seq (From.of_action (Action.modifyCurrentTask _)) fun _ => ?_
    cases work with
    | killed file _ => exact Ends.of_yields (Yields.execFatal file)
    | install file executable input choice layout stackLimit interpreter =>
      refine Ends.seq (From.of_action (Action.readIfNext _)) fun failed => ?_
      split
      · exact Ends.of_yields (Yields.execFatal file)
      · refine Ends.getContext _ fun ctx2 saved2 => ?_
        refine Ends.seq (From.of_action Action.table) fun files => ?_
        refine Ends.seq (From.of_action Action.process) fun process => ?_
        refine Ends.seq (From.of_action Action.task) fun current => ?_
        refine Ends.liftRelease ?_ fun u hu =>
          Ends.seq (From.released hu) fun _ => Ends.of_yields (Yields.executes _ _)
        refine ⟨fun old => ?_⟩
        obtain ⟨cur, kept2⟩ := saved2.step old
        refine ⟨cur, ?_, vsock_of_sockets rfl kept2.2⟩
        exact exec_install_references kept2.1 (small old) _ _ _ _ _ _ _ _ _ _

end RefWalk

end ProvableZdr.Gate.Proof.Files.Ref
