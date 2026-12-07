import ProvableZdr.Gate.Proof.Files.MetadataRelease
import ProvableZdr.Gate.Proof.Files.GroupExit
import ProvableZdr.Gate.Proof.Files.DefaultDelivery
import ProvableZdr.Gate.Proof.Files.AttemptProcesses
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `MetaKept` for exit, execve completion, signal delivery, and engine transitions

Proves `MetaKept` (identical `fileSystem.metadata` and preserved `defaultActions`) for:
- Process exit and parent notification (`Exit.cleanup`, `Exit.advance`, `Exit.runStages`,
  `Exit.fatal`, `Exit.group`, `Syscalls.advanceExit`)
- `Execve.complete` and `Syscalls.finishExec`
- `Rseq.refresh`, `Rseq.onUserReturn`, `Engine.killProcessStep`, `Engine.deliverSignals`
- `Engine.completeSyscall`, `Engine.schedule`, `Engine.step` on `.run`, `.schedule`,
  `.reapExternal`, `.trigger`, `.network`, `notifyParent`, non-allow seccomp verdicts,
  and non-syscall `.reply` phases (`.exiting`, `.exec`, `.starting`). -/

namespace ProvableZdr.Gate.Proof.Files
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

theorem MetaKept.prepareParentNotification {k u : KernelData} {pid q}
    (ok : k.prepareParentNotification pid = .ok (u, q)) : MetaKept k u := by
  unfold KernelData.prepareParentNotification at ok
  dsimp +zetaHave only [throw, throwThe, MonadExceptOf.throw] at ok
  repeat' first
    | (cases ok; done)
    | (cases ok; first
        | exact MetaKept.refl _
        | exact MetaKept.eraseProcess _ _
        | (split <;> first | exact MetaKept.reapProcess _ _ | exact MetaKept.refl _))
    | split at ok

theorem MetaKept.finishProcess {k u : KernelData} {pid status notifyStatus es}
    (ok : k.finishProcess pid status notifyStatus = .ok (u, es)) : MetaKept k u := by
  unfold KernelData.finishProcess at ok
  dsimp +zetaHave only at ok
  obtain ⟨⟨k1, q⟩, hp, ok⟩ := except_bind_ok ok
  have h0 : MetaKept k (k.modifyProcess pid fun p => { p with groupExit := some status, leaderExitStatus := some notifyStatus }) :=
    MetaKept.modifyProcess k pid _ (fun _ => rfl)
  have h1 := h0.trans (MetaKept.prepareParentNotification hp)
  cases q with
  | true => cases ok; exact h1.trans MetaKept.of_fields
  | false => cases ok; exact h1

theorem MetaKept.queueParentNotification {k u : KernelData} {pid alloc answers rem}
    (ok : k.queueParentNotification pid alloc answers = some (u, rem)) : MetaKept k u := by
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
                      { p with coreDumped := dumped }, remaining) = some (u, rem)) : MetaKept k u := by
                cases h
                have ha := MetaKept.wakeForSignal k t.process suggested Signal.SIGCHLD
                have hb := ha.trans (MetaKept.modifyProcess _ t.process
                  (fun p => { p with sharedPending := p.sharedPending ++ [info] }) (fun _ => rfl))
                have hc := hb.trans (MetaKept.modifyProcess _ pid
                  (fun p => { p with coreDumped := dumped }) (fun _ => rfl))
                split
                · exact hc.trans (MetaKept.reapProcess _ pid)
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

theorem MetaKept.notifyParent {k u : KernelData} {answers es}
    (ok : k.notifyParent answers = some (u, es)) : MetaKept k u := by
  unfold KernelData.notifyParent at ok
  cases h1 : k.notifyingChild with
  | none => simp [h1] at ok
  | some pid =>
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at ok
    cases h2 : (k.process? pid).bind Process.exitStatus with
    | none => simp [h2] at ok
    | some st =>
      simp only [h2, Option.bind_some] at ok
      cases answers with
      | nil => simp at ok
      | cons head tail =>
        cases h3 : head.succeedsOr? Errno.EAGAIN with
        | none => simp [h3] at ok
        | some alloc =>
          simp only [h3, Option.bind_some] at ok
          cases h4 : k.queueParentNotification pid alloc tail with
          | none => simp [h4] at ok
          | some p =>
            obtain ⟨k1, rem⟩ := p
            simp only [h4, Option.bind_some] at ok
            cases rem with
            | cons _ _ => simp at ok
            | nil =>
              cases ok
              exact (MetaKept.queueParentNotification h4).trans MetaKept.of_fields

theorem MetaKept.reapExternal {k u : KernelData} {pid}
    (ok : k.reapExternal pid = some u) : MetaKept k u := by
  unfold KernelData.reapExternal at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_, _, _, _, rfl⟩ := ok
  exact MetaKept.reapProcess k pid

/-! ## `Exit` `SysM` actions (`Syscalls/Exit.lean`) -/

namespace MetaWalk

theorem Action.selectChild {α : Type} (pidOf : α → ProcessId) (first : α) (others : List α) :
    Action (Syscalls.selectChild pidOf first others) := by
  unfold Syscalls.selectChild; repeat' meta_step

private theorem Action.exitHandleDeath (caller : Tid) (addr : BitVec 64) (pi pending : Bool) :
    Action ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath) caller addr pi pending) := by
  rw [handleDeath_eq]
  repeat' first
    | with_reducible apply Action.read32
    | with_reducible apply Action.write32
    | with_reducible apply Action.futexWakeAt
    | meta_step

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
      | meta_step

theorem Action.exitCleanup (tid : Tid) (task : Task) (shared : Bool) :
    Action (Exit.cleanup tid task shared) := by
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible apply Action.read64
    | with_reducible apply Action.write32
    | with_reducible apply Action.futexWakeAt
    | with_reducible apply Action.exitWalk
    | with_reducible apply Action.exitHandleDeath
    | meta_step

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
    have h1 : MetaKept ctx.kernel k1 := MetaKept.of_fields
    have h2 : MetaKept k1 k2 := MetaKept.modifyProcess k1 pid _ (fun _ => rfl)
    refine (saved.trans (h1.trans h2)).trans ?_
    exact List.foldlRecOn (motive := MetaKept k2) (ctx.kernel.threadsInOrder pid)
      (fun u p => Exit.beginThread u p.1 p.2 st false) (MetaKept.refl k2)
      (fun u ih p _ => ih.trans (MetaKept.beginThread u p.1 p.2 st false))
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
  intro ctx last v ran; rw [KeepsKernel.readIfNext answer ran]; exact MetaKept.refl _

theorem Action.yieldChoice : Action Exit.YieldChoice.read := by
  intro ctx last v ran; rw [KeepsKernel.yieldChoice ran]; exact MetaKept.refl _

theorem Action.lastHolderChoice (external : Bool) (holders : List Tid) :
    Action (Exit.LastHolderChoice.read external holders) := by
  intro ctx last v ran; rw [KeepsKernel.lastHolderChoice external holders ran]; exact MetaKept.refl _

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
    (hm : MetaKept k s) (hf : ∀ u, MetaKept k u → Ends k (f u)) :
    Ends k (liftM ((s.releaseDeparted tasks).mapError Stop.gap) >>= f) := by
  intro c last v prior ran
  obtain ⟨u, c1, hl, rest⟩ := run_bind_ok ran
  obtain ⟨hrel, rfl⟩ := liftM_mapError_run hl
  exact hf u (hm.trans (MetaKept.releaseDeparted (KernelData.releaseDepartedE_of_ok hrel))) prior rest

private theorem passOverAncestors_meta (intervening : List ProcessId) {k : KernelData}
    {ctx last : Context} {u : KernelData}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) k intervening).run ctx = .ok (u, last)) :
    MetaKept k u ∧ last.kernel = ctx.kernel := by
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
      MetaKept a r ∧ c2.kernel = c1.kernel by
    exact this intervening k ctx last u hloop
  intro xs
  induction xs with
  | nil =>
    intro a c1 c2 r h
    simp only [List.forIn_nil] at h; cases h; exact ⟨MetaKept.refl a, rfl⟩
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
        exact ⟨(MetaKept.modifyProcess a x (fun p => { p with childSubreaper := .known false }) (fun _ => rfl)).trans hrest, hk⟩
      | some p =>
        cases hp : p.childSubreaper.toOption with
        | none =>
          simp only [ha, Option.bind_some, hp] at h1; cases h1
          obtain ⟨hrest, hk⟩ := ih _ c1 c2 r h2
          exact ⟨(MetaKept.modifyProcess a x (fun p => { p with childSubreaper := .known false }) (fun _ => rfl)).trans hrest, hk⟩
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
    MetaKept k u ∧ last.kernel = ctx.kernel := by
  rw [initAdopter_eq] at ran
  dsimp +zetaHave only at ran
  split at ran
  · split at ran
    · cases ran; exact ⟨MetaKept.refl k, rfl⟩
    · split at ran
      · split at ran
        · cases ran; exact ⟨MetaKept.refl k, rfl⟩
        · cases ran; exact ⟨MetaKept.refl k, rfl⟩
        · obtain ⟨choice, mid, ha, ran⟩ := run_bind_ok ran
          cases ran
          exact ⟨MetaKept.modifyProcess k .namespaceInit _ (fun _ => rfl), KeepsKernel.subreaperChoice ha⟩
      · cases ran; exact ⟨MetaKept.refl k, rfl⟩
  · cases ran; exact ⟨MetaKept.refl k, rfl⟩

private theorem adoptChildren_meta {k : KernelData} {children adopter} {ctx last : Context} {u : KernelData}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.adoptChildren) k children adopter).run ctx = .ok (u, last)) :
    MetaKept k u ∧ last.kernel = ctx.kernel := by
  rw [adoptChildren_eq] at ran
  dsimp +zetaHave only at ran
  have hk0 : MetaKept k (k.reparentChildren children (some adopter)) :=
    MetaKept.reparentChildren k children (some adopter)
  have hloop_fn : ∀ (rem : List ProcessId) (a : KernelData) (c1 c2 : Context) (r : KernelData),
      (forIn rem a (fun pid kernel => do
        let p ← liftM ((kernel.prepareParentNotification pid).mapError Stop.gap)
        pure (ForInStep.yield p.1)) : SysM KernelData).run c1 = Except.ok (r, c2) →
      MetaKept a r ∧ c2.kernel = c1.kernel := by
    intro rem a c1 c2 r hl
    induction rem generalizing a c1 with
    | nil => simp only [List.forIn_nil] at hl; cases hl; exact ⟨MetaKept.refl _, rfl⟩
    | cons pid ps ih =>
      rw [List.forIn_cons] at hl
      obtain ⟨w, c0, hs, htail⟩ := run_bind_ok hl
      obtain ⟨⟨p1, _⟩, c0', hp1, hw⟩ := run_bind_ok hs
      obtain ⟨hp, hc0⟩ := liftM_mapError_run hp1
      subst c0'
      cases hw
      obtain ⟨hrest, hk⟩ := ih p1 c1 htail
      exact ⟨(MetaKept.prepareParentNotification hp).trans hrest, hk⟩
  cases hz : children.filter (fun pid => ((k.reparentChildren children (some adopter)).process? pid).any (·.exitStatus.isSome)) with
  | nil =>
    rw [hz] at ran; cases ran; exact ⟨hk0, rfl⟩
  | cons first others =>
    rw [hz] at ran
    obtain ⟨⟨prep, queue⟩, mid1, hprep, ran⟩ := run_bind_ok ran
    obtain ⟨hp, hmid1⟩ := liftM_mapError_run hprep
    subst mid1
    have hprep_m := MetaKept.prepareParentNotification hp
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
        exact ⟨(hk0.trans (MetaKept.queueParentNotification hq)).trans hfin, hkf.trans hc2⟩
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
        exact ⟨(hk0.trans (MetaKept.queueParentNotification hq)).trans hfin, hkf.trans hc1⟩

private theorem reparent_meta {k : KernelData} {tid task} {ctx last : Context} {u : KernelData}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.reparent) k tid task).run ctx = .ok (u, last)) :
    MetaKept k u ∧ last.kernel = ctx.kernel := by
  rw [reparent_eq] at ran
  dsimp +zetaHave only at ran
  by_cases hinit : (task.process == ProcessId.namespaceInit && tid == k.namespaceReaper) = true
  · simp only [hinit, ite_true] at ran
    cases hsib : k.aliveThread? task.process with
    | some id =>
      simp only [hsib] at ran
      split at ran
      · cases ran; exact ⟨MetaKept.of_fields, rfl⟩
      · cases ran; exact ⟨(MetaKept.of_fields).trans (MetaKept.reparentChildren _ _ _), rfl⟩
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
            match w with | .done v | .yield v => MetaKept cur v ∧ c2'.kernel = c1'.kernel) →
          (forIn xs a f).run c1 = Except.ok (r, c2) → MetaKept a r ∧ c2.kernel = c1.kernel := by
        intro α xs f
        induction xs with
        | nil => intro a r c1 c2 _ h; simp only [List.forIn_nil] at h; cases h; exact ⟨MetaKept.refl _, rfl⟩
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
        · simp only [hown, ite_true] at hs; cases hs; exact ⟨MetaKept.reapProcess cur pid, rfl⟩
        · simp only [hown, Bool.false_eq_true, ite_false] at hs
          obtain ⟨_, _, hthrow, _⟩ := run_bind_ok hs; cases hthrow
      · simp only [hne, Bool.false_eq_true, ite_false] at hs; cases hs; exact ⟨MetaKept.refl cur, rfl⟩
  · simp only [hinit, Bool.false_eq_true, ite_false] at ran
    by_cases h1 : (k.childrenOf tid).isEmpty = true
    · simp only [h1, ite_true] at ran; cases ran; exact ⟨MetaKept.refl k, rfl⟩
    · simp only [h1, Bool.false_eq_true, ite_false] at ran
      cases h2 : k.aliveThread? task.process with
      | some id => simp only [h2] at ran; cases ran; exact ⟨MetaKept.reparentChildren _ _ _, rfl⟩
      | none =>
        simp only [h2] at ran
        by_cases h3 : ((k.task? k.namespaceReaper).any (fun x : Task => x.process == ProcessId.namespaceInit) &&
            task.process == ProcessId.namespaceInit) = true
        · simp only [h3, ite_true] at ran; cases ran; exact ⟨MetaKept.reparentChildren _ _ _, rfl⟩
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
            · simp only [h5, ite_true] at ran; cases ran; exact ⟨MetaKept.reparentChildren _ _ _, rfl⟩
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
                        have hmod : MetaKept u1 (if group.childSubreaper.toOption.isNone then
                            u1.modifyProcess ⟨reaper⟩ fun p => { p with childSubreaper := .known true } else u1) := by
                          split
                          · exact MetaKept.modifyProcess u1 _ _ (fun _ => rfl)
                          · exact MetaKept.refl u1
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
                      MetaKept k u ∧ last.kernel = ctx.kernel := by
                    by_cases hb : ((k.task? k.namespaceReaper).any (fun x : Task => x.process == ProcessId.namespaceInit) &&
                        (k.ancestors task.process).contains ProcessId.namespaceInit ||
                        b && reaper != ProcessId.namespaceInit.val) = true
                    · simp only [hb, ite_true] at hr; cases hr
                    · simp only [hb, Bool.false_eq_true, ite_false] at hr
                      obtain ⟨u1, c2, hp, hr⟩ := run_bind_ok hr
                      obtain ⟨ha1, hk2⟩ := passOverAncestors_meta _ hp
                      cases hr
                      exact ⟨ha1.trans (MetaKept.reparentChildren _ _ _ _), hk2.trans hk1⟩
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
      refine Ends.seq (From.of_action (Action.modifyKernel _ fun _ => MetaKept.of_fields)) fun _ =>
        Ends.of_yields Yields.exits
    · split
      · refine Ends.seq (From.of_action (Action.modifyKernel _ fun _ => MetaKept.of_fields)) fun _ =>
          Ends.of_yields Yields.exits
      · refine Ends.seq (From.of_action (Action.exitCleanup tid task _)) fun _ => ?_
        refine Ends.seq (From.of_action (Action.modifyKernel _ fun _ => MetaKept.of_fields)) fun _ =>
          Ends.of_yields Yields.exits
  | release =>
    dsimp +zetaHave only
    exact Ends.liftRelease (saved.trans MetaKept.of_fields) fun u hu =>
      Ends.seq (From.setReleased hu) fun _ => Ends.of_yields Yields.exits
  | notify =>
    dsimp +zetaHave only
    let k1 := ctx.kernel.retireSignalTarget task.process tid
    let k2 := if tid == task.process.leaderTid then k1.rememberLeader task.process else k1
    let k3 : KernelData := { k2 with
      current := none, tasks := k2.tasks.erase tid,
      time.observations := k2.time.observations.erase (.threadCpu tid) }
    have hk3 : MetaKept k k3 := by
      have h1 : MetaKept ctx.kernel k1 := MetaKept.retireSignalTarget _ _ _
      have h2 : MetaKept k1 k2 := by
        dsimp only [k2]; split
        · exact MetaKept.rememberLeader _ _
        · exact MetaKept.refl _
      exact ((saved.trans h1).trans h2).trans MetaKept.of_fields
    intro c0 last out _ ran
    obtain ⟨k4, c', hrep, hbranch⟩ := run_bind_ok ran
    obtain ⟨hm4, _⟩ := reparent_meta hrep
    have hk4 : MetaKept k k4 := hk3.trans hm4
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
        exact ⟨hk4.trans (MetaKept.finishProcess hf), fun _ _ h => by cases h⟩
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
    · refine From.seq (From.set (saved.trans MetaKept.of_fields)) fun _ => ?_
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
  refine Yields.bind (Action.modifyKernel _ fun _ => MetaKept.of_fields) fun _ => ?_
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
    · refine Yields.bind (Action.modifyKernel _ fun _ => MetaKept.of_fields) fun _ => Yields.exits
    · refine Yields.bind Action.getContext fun _ => ?_
      refine Yields.bind (Action.lastHolderChoice _ _) fun choice => ?_
      obtain ⟨holder, _⟩ := choice
      dsimp only
      refine Yields.bind (Action.exitRunStages _ _ _) fun _ => ?_
      refine Yields.bind (Action.forIn_list _ PUnit.unit _ fun _ _ => ?_) fun _ => Yields.exits
      split
      · exact Action.bind (Action.exitRunStages _ _ _) fun _ => Action.ret _
      · exact Action.ret _

theorem Yields.advanceExit (work : Task.ExitWork) : Yields (Syscalls.advanceExit work) :=
  Yields.growing (Yields.exitAdvance work)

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
  refine Yields.bind (by rintro _ _ _ ⟨⟩; exact MetaKept.refl _) fun _ => ?_
  refine Yields.bind (Action.modifyKernel _ fun k => MetaKept.clearUnkillable k task.process) fun _ =>
    Yields.exitFatal task.process _

theorem Yields.execveComplete (work : PendingExec) : Yields (Execve.complete work) := by
  apply Ends.yields; intro k
  unfold Execve.complete
  refine Ends.seq (From.of_action Action.current) fun callerId => ?_
  refine Ends.seq (From.of_action Action.task) fun caller => ?_
  refine Ends.getContext _ fun ctx saved => ?_
  dsimp +zetaHave only
  split
  · exact Ends.of_yields (Yields.stop _)
  · refine Ends.seq (From.set ?_) fun _ => ?_
    · have h1 : MetaKept ctx.kernel (if callerId == caller.process.leaderTid then ctx.kernel else
          ctx.kernel.reparentChildren (ctx.kernel.childrenOf callerId) (some caller.process.leaderTid)) := by
        split
        · exact MetaKept.refl _
        · exact MetaKept.reparentChildren _ _ _
      exact ((saved.trans h1).trans (MetaKept.modifyProcess _ caller.process
        (fun p => { p with exitedLeader := none, signalTarget := none }) (fun _ => rfl))).trans MetaKept.of_fields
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
        refine Ends.liftRelease (saved2.trans ?_) fun u hu =>
          Ends.seq (From.setReleased hu) fun _ => Ends.of_yields (Yields.executes _ _)
        refine ⟨rfl, fun d id p got sig => ?_⟩
        simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at got
        split at got
        · cases got
          simpa only [Process.action] using MetaKept.afterExec_action _ sig
        · exact d id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

theorem Yields.finishExec : Yields Syscalls.finishExec := by
  unfold Syscalls.finishExec
  apply Yields.growing
  refine Yields.bind Action.getContext fun _ => ?_
  refine Yields.bind Action.current fun _ => ?_
  split
  · exact Yields.execveComplete _
  · exact Yields.stop _

end MetaWalk

/-! ## `Rseq`, signal delivery, and `Engine` step preservation -/

theorem MetaKept.rseq_refresh {k u : KernelData} {tid}
    (ok : Rseq.refresh k tid = .ok u) : MetaKept k u := by
  unfold Rseq.refresh at ok
  dsimp +zetaHave only at ok
  cases ht : k.task? tid with
  | none => simp [ht] at ok; cases ok; exact MetaKept.refl k
  | some task =>
    simp only [ht] at ok
    cases hr : task.rseq with
    | none =>
      simp only [hr] at ok
      cases ok
      split <;> first | exact MetaKept.of_fields | exact MetaKept.refl k
    | some reg =>
      simp only [hr] at ok
      repeat' (first | cases ok | split at ok)
      obtain ⟨k1, hw, ok⟩ := except_bind_ok ok
      cases ok
      rw [rseqWriteIdFields_eq] at hw
      have hfold : MetaKept k k1 := by
        have loop : ∀ {α : Type} (xs : List α) (f : KernelData → α → Except Stop KernelData) (a b : KernelData),
            (∀ x u v, f u x = .ok v → MetaKept u v) → xs.foldlM f a = .ok b → MetaKept a b := by
          intro α xs f
          induction xs with
          | nil => intro a b _ h; cases h; exact MetaKept.refl a
          | cons x xs ih =>
            intro a b hstep h
            rw [List.foldlM_cons] at h
            obtain ⟨a', h1, h2⟩ := except_bind_ok h
            exact (hstep x a a' h1).trans (ih a' b hstep h2)
        refine loop _ _ k k1 (fun ⟨off, val⟩ a v hv => ?_) hw
        cases hc : a.copyToUser (reg.address + off).toNat (littleEndianBytes val.toNat 4) with
        | none => simp only [hc] at hv; cases hv
        | some nxt => simp only [hc] at hv; cases hv; exact MetaKept.copyToUser hc
      exact hfold.trans MetaKept.of_fields

theorem MetaKept.rseq_onUserReturn {s u : KernelState} {tid out} {res : Step.Result}
    (hres : ∀ v evs, res = .next v evs → MetaKept s.external v.external)
    (ran : Rseq.onUserReturn tid res = .next u out) : MetaKept s.external u.external := by
  cases res with
  | next v evs =>
    have hv := hres v evs rfl
    unfold Rseq.onUserReturn Rseq.refreshIfNotified at ran
    by_cases hcond : (v.external.current == some tid &&
        (v.external.task? tid).any (fun task => task.phase.isUser && task.rseqNotify)) = true
    · simp only [hcond, ite_true] at ran
      cases hr : Rseq.refresh v.external tid with
      | error stop => rw [hr] at ran; cases stop <;> cases ran
      | ok ext => rw [hr] at ran; cases ran; exact hv.trans (MetaKept.rseq_refresh hr)
    · simp only [hcond, Bool.false_eq_true, ite_false] at ran
      cases ran; exact hv
  | _ => cases ran

theorem MetaKept.killProcessStep {s u : KernelState} {pid status es out forced}
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced = .next u out) :
    MetaKept s.external u.external := by
  rw [fatal_delivery_eq] at step
  dsimp +zetaHave only at step
  have hc : MetaKept s.external (if forced then s.external.clearUnkillable pid else s.external) := by
    split
    · exact MetaKept.clearUnkillable _ _
    · exact MetaKept.refl _
  cases hr : Syscalls.runOutcome (if forced then s.external.clearUnkillable pid else s.external) []
      (Exit.fatal pid status) with
  | error stop => rw [hr] at step; cases stop <;> cases step
  | ok r =>
    rw [hr] at step; cases step
    exact hc.trans (MetaWalk.Yields.runOutcome (MetaWalk.Yields.exitFatal pid status) hr).1

private theorem finishSignal_meta {s u : KernelState} {es out intr}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es intr = .next u out) :
    MetaKept s.external u.external := by
  rw [finish_signal_eq] at ran
  cases intr with
  | none => cases ran; exact MetaKept.refl _
  | some p => obtain ⟨_, _⟩ := p; cases ran; exact MetaKept.refl _

private theorem finishWake_meta {s u : KernelState} {t es out intr}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      { s with external := if (s.external.task? t).any (·.sharedSignalWake) then
          s.external.modifyTask t fun task => { task with sharedSignalWake := false } else s.external }
      es intr = .next u out) : MetaKept s.external u.external := by
  split at ran
  · exact (MetaKept.of_fields).trans (finishSignal_meta ran)
  · exact finishSignal_meta ran

theorem MetaKept.deliverSignalsUpTo {p : Machine.Platform} (fuel : Nat) {s u : KernelState}
    {t es out intr growths}
    (acts : defaultActions s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growths = .next u out) :
    MetaKept s.external u.external := by
  induction fuel generalizing s with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finishWake_meta ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finishWake_meta ran
    rename_i task isTask
    split at ran <;> try exact finishWake_meta ran
    rename_i info selected
    split at ran <;> try cases ran
    rename_i proc isProc
    let k := dequeueSignal s.external t task info
    have hk : MetaKept s.external k := by
      unfold k dequeueSignal
      dsimp +zetaHave only
      split
      · exact (MetaKept.of_fields).trans MetaKept.of_fields
      · let k1 := s.external.modifyProcess task.process fun p => { p with sharedPending := p.sharedPending.erase info }
        have h1 : MetaKept s.external k1 := MetaKept.modifyProcess s.external task.process _ (fun _ => rfl)
        exact h1.trans MetaKept.of_fields
    have acts' : defaultActions k := hk.actions acts
    split at ran
    · exact hk.trans (ih acts' ran)
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases acts _ _ isProc info.number with hdef | hign
        · exact hdef
        · simp [Signal.Action.ignores, hign] at notIgnored
      simp only [isDefault, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      by_cases hprot : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left hprot] at ran
        exact hk.trans (ih acts' ran)
      · rw [ite_eq_right hprot] at ran
        cases hact : Signal.defaultAction info.number <;> rw [hact] at ran <;> try cases ran
        exact hk.trans (MetaKept.killProcessStep ran)

theorem MetaKept.deliverSignals {p : Machine.Platform} {s u : KernelState} {t es out intr growths}
    (acts : defaultActions s.external)
    (ran : Engine.deliverSignals p s t es intr growths = .next u out) :
    MetaKept s.external u.external := by
  unfold Engine.deliverSignals at ran
  apply MetaKept.rseq_onUserReturn _ ran
  intro v evs h
  cases ht : s.external.task? t with
  | none => simp only [ht] at h; exact finishSignal_meta h
  | some task =>
    simp only [ht] at h
    split at h
    · exact MetaKept.deliverSignalsUpTo _ acts h
    · exact finishSignal_meta h

theorem MetaKept.completeSyscall_from_result {p : Machine.Platform} {s u : KernelState} {t}
    {r : Syscalls.Result} {es}
    (noRestore : MetaWalk.NoRestore r.outcome)
    (acts_r : defaultActions r.kernel)
    (ran : Engine.completeSyscall p s t r = .next u es) : MetaKept r.kernel u.external := by
  unfold Engine.completeSyscall Rseq.guardTransition at ran
  dsimp +zetaHave only at ran
  split at ran <;> try cases ran
  cases hout : r.outcome with
  | returns val =>
    simp only [hout] at ran
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases hcall : r.kernel.pendingSyscall? t with
    | none => simp [hcall] at ran
    | some c =>
      simp only [hcall] at ran
      exact (MetaKept.of_fields).trans (MetaKept.deliverSignals acts_r ran)
  | executes entry sp =>
    simp only [hout] at ran
    split at ran <;> try cases ran
    split at ran <;> try cases ran
    exact MetaKept.deliverSignals acts_r ran
  | restores ctx fp => exact False.elim (noRestore ctx fp hout)
  | blocked =>
    simp only [hout] at ran
    split at ran
    · cases ran; exact MetaKept.of_fields
    · split at ran <;> try cases ran
      split at ran
      · cases ran
      · cases ran; exact MetaKept.of_fields
  | exits =>
    simp only [hout] at ran
    split at ran
    · cases ran
    · cases ran; exact MetaKept.refl _

theorem MetaKept.completeSyscall {p : Machine.Platform} {s u : KernelState} {t} {r : Syscalls.Result} {es}
    (kept : MetaKept s.external r.kernel)
    (noRestore : MetaWalk.NoRestore r.outcome)
    (acts : defaultActions s.external)
    (ran : Engine.completeSyscall p s t r = .next u es) : MetaKept s.external u.external :=
  kept.trans (MetaKept.completeSyscall_from_result noRestore (kept.actions acts) ran)

theorem MetaKept.trapped {p : Machine.Platform} {s u : KernelState} {t trap failing es}
    (ref : KernelData.TaskAt s.external t)
    (acts : defaultActions s.external)
    (step : Engine.trapped p s ref trap failing = .next u es) : MetaKept s.external u.external := by
  unfold Engine.trapped at step
  dsimp only [Id.run, bind, pure] at step
  split at step <;> try cases step
  rename_i proc hproc
  split at step <;> try cases step
  split at step <;> try cases step
  rename_i sig _
  have hnone : Engine.forcedHandler proc ref.task sig = none := by
    unfold Engine.forcedHandler
    rcases acts _ _ hproc sig with hdef | hign
    · simp [hdef]
    · simp [hign]
  rw [hnone] at step
  exact MetaKept.killProcessStep step

theorem MetaKept.run {s u : KernelState} {i es}
    (acts : defaultActions s.external)
    (step : Engine.step P s (.run i) = .next u es) : MetaKept s.external u.external := by
  have plat := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  have gsf := generatedStepFrame_of_platform plat
  unfold Engine.step at step
  dsimp +zetaHave only at step
  by_cases hn : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp [hn] at step
  · simp only [hn, Bool.false_eq_true, ite_false] at step
    cases hc : s.external.current with
    | none => simp [hc] at step
    | some t =>
      simp only [hc] at step
      cases hu : s.external.userExecution? t with
      | none => simp [hu] at step
      | some ut =>
        simp only [hu] at step
        cases hr : Attempt.run P s ut i with
        | reject => rw [hr] at step; cases step
        | gap _ => rw [hr] at step; cases step
        | completed after =>
          rw [hr] at step; cases step
          exact MetaKept.of_fs_procs (attempt_frame gsf i ut (.inl hr)).filesystem
            (attempt_processes plat i ut (.inl hr)).2.1
        | syscall after =>
          rw [hr] at step
          cases hue : after.external.userExecution? t with
          | none => simp only [hue] at step; cases step
          | some caller =>
            simp only [hue, Engine.enterSyscall] at step
            cases step
            exact (MetaKept.of_fs_procs (attempt_frame gsf i ut (.inr (.inl hr))).filesystem
              (attempt_processes plat i ut (.inr (.inl hr))).2.1).trans MetaKept.of_fields
        | trap tr after =>
          rw [hr] at step
          cases hta : after.external.taskAt? t with
          | none => simp only [hta] at step; cases step
          | some caller =>
            simp only [hta] at step
            have hm1 : MetaKept s.external after.external :=
              MetaKept.of_fs_procs (attempt_frame gsf i ut (.inr (.inr ⟨tr, hr⟩))).filesystem
                (attempt_processes plat i ut (.inr (.inr ⟨tr, hr⟩))).2.1
            exact hm1.trans (MetaKept.trapped caller (hm1.actions acts) step)

theorem MetaKept.schedule {s u : KernelState} {t es}
    (acts : defaultActions s.external)
    (step : Engine.step P s (.schedule t) = .next u es) : MetaKept s.external u.external := by
  unfold Engine.step at step
  dsimp +zetaHave only at step
  by_cases hn : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp [hn] at step
  · simp only [hn, Bool.false_eq_true, ite_false] at step
    unfold Engine.schedule at step
    dsimp +zetaHave only [Id.run, bind, pure] at step
    cases href : s.external.taskAt? t with
    | none => simp [href] at step
    | some ref =>
      simp only [href] at step
      by_cases hcur : (s.external.current == some t) = true
      · simp only [hcur, ite_true] at step
        cases hph : ref.task.phase <;> simp only [hph] at step <;> cases step <;> exact MetaKept.refl _
      · simp only [hcur, Bool.false_eq_true, ite_false] at step
        by_cases hexec : (ref.task.phase == .exec &&
            ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
            !s.external.onlyThread t ref.task.process) = true
        · simp only [hexec, ite_true] at step; cases step
        · simp only [hexec, Bool.false_eq_true, ite_false] at step
          split at step <;> try (cases step; done)
          all_goals try (split at step; rotate_left; cases step)
          all_goals
            (split at step
             · split at step <;> try (cases step; done)
               split at step <;> try (cases step; done)
               · split at step <;> try (cases step; done)
                 split at step <;> try (cases step; done)
                 split at step <;> try (cases step; done)
                 split at step
                 · cases step; exact MetaKept.of_fields
                 · split at step
                   · split at step
                     · rename_i nxt evs hkill
                       have hmk : MetaKept s.external nxt.external :=
                         (MetaKept.of_fields).trans (MetaKept.killProcessStep hkill)
                       split at step
                       · cases step; exact hmk.trans MetaKept.of_fields
                       · cases step; exact hmk
                     · rename_i hnot
                       exact False.elim (hnot u es step)
                   · first
                     | (cases step; exact MetaKept.of_fields)
                     | (refine MetaKept.trans ?_ (MetaKept.deliverSignals ?_ step)
                        · exact MetaKept.of_fields
                        · exact (MetaKept.of_fields).actions acts)
               all_goals
                 (split at step
                  · cases step; exact MetaKept.of_fields
                  · split at step
                    · split at step
                      · rename_i nxt evs hkill
                        have hmk : MetaKept s.external nxt.external :=
                          (MetaKept.of_fields).trans (MetaKept.killProcessStep hkill)
                        split at step
                        · cases step; exact hmk.trans MetaKept.of_fields
                        · cases step; exact hmk
                      · rename_i hnot
                        exact False.elim (hnot u es step)
                    · first
                      | (cases step; exact MetaKept.of_fields)
                      | (refine MetaKept.trans ?_ (MetaKept.deliverSignals ?_ step)
                         · exact MetaKept.of_fields
                         · exact (MetaKept.of_fields).actions acts))
             · split at step
               · cases step; exact MetaKept.of_fields
               · split at step
                 · split at step
                   · rename_i nxt evs hkill
                     have hmk : MetaKept s.external nxt.external :=
                       (MetaKept.of_fields).trans (MetaKept.killProcessStep hkill)
                     split at step
                     · cases step; exact hmk.trans MetaKept.of_fields
                     · cases step; exact hmk
                   · rename_i hnot
                     exact False.elim (hnot u es step)
                 · first
                   | (cases step; exact MetaKept.of_fields)
                   | (refine MetaKept.trans ?_ (MetaKept.deliverSignals ?_ step)
                      · exact MetaKept.of_fields
                      · exact (MetaKept.of_fields).actions acts))

theorem MetaKept.nontask {s u : KernelState} {d es}
    (outside : TaskDecision d = false)
    (step : Engine.step P s d = .next u es) : MetaKept s.external u.external := by
  cases d <;> try contradiction
  case network id event =>
    have frame := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    exact MetaKept.of_fs_procs
      (congrArg (a₁ := (EngineProjection.engineSocketView u).machine)
        (a₂ := (EngineProjection.engineSocketView s).machine)
        (fun x : KernelState => x.external.fileSystem) frame)
      (congrArg (a₁ := (EngineProjection.engineSocketView u).machine)
        (a₂ := (EngineProjection.engineSocketView s).machine)
        (fun x : KernelState => x.external.processes) frame)
  case externalPipeEnd => external_pipe_end
  case reapExternal pid =>
    unfold Engine.step at step
    dsimp +zetaHave only at step
    by_cases hn : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
    · simp [hn] at step
    · simp only [hn, Bool.false_eq_true, ite_false] at step
      cases hr : s.external.reapExternal pid with
      | none => rw [hr] at step; cases step
      | some nxt => rw [hr] at step; cases step; exact MetaKept.reapExternal hr
  case trigger fd answers =>
    rcases VM.engine_trigger_every P s fd answers with rej | ⟨_, _, _, _, _, _, _, exp, _⟩
    · rw [rej] at step; cases step
    · rw [exp] at step; cases step; exact MetaKept.of_fields

theorem MetaKept.reply_nonallow {p : Machine.Platform} {s u : KernelState} {t}
    (call : KernelData.PendingSyscall s.external t) {answers es}
    (nonallow : Engine.seccompVerdict s.external call ≠ .allow)
    (acts : defaultActions s.external)
    (step : Engine.replySyscall p s call answers = .next u es) : MetaKept s.external u.external := by
  unfold Engine.replySyscall at step
  dsimp +zetaHave only at step
  cases hv : Engine.seccompVerdict s.external call with
  | allow => exact False.elim (nonallow hv)
  | returns val =>
    simp only [hv] at step
    split at step <;> try cases step
    split at step <;> try cases step
    have hm : MetaKept s.external (Engine.resumeSyscall s call (Engine.returnFromSyscall call.entry val)).external :=
      MetaKept.of_fields
    exact hm.trans (MetaKept.deliverSignals (hm.actions acts) step)
  | trap data =>
    simp only [hv] at step
    split at step <;> try cases step
    cases hp : s.external.process? call.task.process with
    | none => simp [hp] at step
    | some proc =>
      simp only [hp] at step
      have hnone : Engine.forcedHandler proc call.task Signal.SIGSYS = none := by
        unfold Engine.forcedHandler
        rcases acts _ _ hp Signal.SIGSYS with hdef | hign
        · simp [hdef]
        · simp [hign]
      rw [hnone] at step
      exact MetaKept.killProcessStep step
  | killProcess =>
    simp only [hv] at step
    split at step <;> try cases step
    exact MetaKept.killProcessStep step
  | killThread =>
    simp only [hv] at step
    split at step
    · cases step
    · cases step
      exact (MetaKept.beginThread s.external t call.task _).trans MetaKept.of_fields

theorem MetaKept.reply_nonSyscall {s u : KernelState} {answers es}
    (acts : defaultActions s.external)
    (noPend : ∀ t, s.external.current = some t → s.external.pendingSyscall? t = none)
    (step : Engine.step P s (.reply answers) = .next u es) : MetaKept s.external u.external := by
  unfold Engine.step at step
  dsimp +zetaHave only at step
  by_cases hn : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp only [hn, ite_true] at step
    cases hnp : s.external.notifyParent answers with
    | none => rw [hnp] at step; cases step
    | some p => obtain ⟨nxt, evs⟩ := p; rw [hnp] at step; cases step; exact MetaKept.notifyParent hnp
  · simp only [hn, Bool.false_eq_true, ite_false] at step
    cases hc : s.external.current with
    | none => simp [hc] at step
    | some t =>
      simp only [hc, noPend t hc] at step
      cases ht : (s.external.task? t).map Task.phase with
      | none => simp [ht] at step
      | some ph =>
        simp only [ht] at step
        cases ph with
        | exiting work =>
          dsimp only at step
          cases hr : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) with
          | error stop => rw [hr] at step; cases stop <;> cases step
          | ok res =>
            rw [hr] at step
            obtain ⟨hm, hnr⟩ := MetaWalk.Yields.runOutcome (MetaWalk.Yields.advanceExit work) hr
            exact MetaKept.completeSyscall hm hnr acts step
        | exec =>
          dsimp only at step
          cases hr : Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) with
          | error stop => rw [hr] at step; cases stop <;> cases step
          | ok res =>
            rw [hr] at step
            obtain ⟨hm, hnr⟩ := MetaWalk.Yields.runOutcome MetaWalk.Yields.finishExec hr
            exact MetaKept.completeSyscall hm hnr acts step
        | starting ctx addr =>
          dsimp only at step
          cases hr : Syscalls.run s.external answers (Clone.start addr) (Engine.cpuInfo P) with
          | error stop => rw [hr] at step; cases stop <;> cases step
          | ok res =>
            simp only [hr, Rseq.guardTransition] at step
            split at step
            · have hm1 : MetaKept s.external res.kernel :=
                MetaWalk.Action.run (MetaWalk.Action.cloneStart addr) hr
              have hm2 : MetaKept res.kernel (res.kernel.modifyTask t fun task => { task with phase := .user }) :=
                MetaKept.of_fields
              exact (hm1.trans hm2).trans (MetaKept.deliverSignals ((hm1.trans hm2).actions acts) step)
            · cases step
        | _ => cases step

end ProvableZdr.Gate.Proof.Files
