import ProvableZdr.Gate.Proof.Files.MetadataEngine

/-! # Unconditional `MetaKept` for `Syscalls.resume` and shared transfer/wait operations

Proves `MetaKept` (identical `fileSystem.metadata` and preserved `defaultActions`) unconditionally
for every wait operation in `Syscalls.waitOperations` and
`Engine.step P s (.resume tid answers) = .next u es`. Also exports `MetaWalk` lemmas for
`Pipe`, `Wait4`, `Time.Nanosleep`, `Tkill`, `SendSignal`, `Iovec`, and `Socket.*` so
`MetadataSyscalls.lean` reuses them directly. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option quotPrecheck false

/-! ## Additional `KernelData` and `MetaWalk` combinators -/

theorem MetaKept.consumeEventfd (k : KernelData) (id : OpenFileId) :
    MetaKept k (k.consumeEventfdCounter id).2 := by
  unfold KernelData.consumeEventfdCounter
  repeat' first | exact MetaKept.refl _ | exact MetaKept.of_fields | split

theorem MetaKept.raiseEventfd (k : KernelData) (id : OpenFileId) (f : OpenFile) (st : Eventfd.State) :
    MetaKept k (k.raiseEventfdCounter id f st) := by
  unfold KernelData.raiseEventfdCounter KernelData.driverTakesEventfdWake KernelData.notifyReady
  dsimp +zetaHave only
  split
  · exact (MetaKept.of_fields).trans (MetaKept.consumeEventfd _ id)
  · exact (MetaKept.of_fields).trans MetaKept.of_fields

theorem MetaKept.signalEventfd (k : KernelData) (id : OpenFileId) (n : Nat) :
    MetaKept k (k.signalEventfd id n) := by
  unfold KernelData.signalEventfd
  repeat' first | exact MetaKept.refl _ | exact MetaKept.raiseEventfd _ _ _ _ | split

theorem MetaKept.unmapPages (k : KernelData) (sid : AddressSpaceId) (s c : Nat) :
    MetaKept k (k.unmapPages sid s c) := MetaKept.of_fields

theorem MetaKept.modifySpace (k : KernelData) (sid : AddressSpaceId) (f : AddressSpace → AddressSpace) :
    MetaKept k (k.modifySpace sid f) := MetaKept.of_fields

namespace MetaWalk

open Lean Meta Elab Tactic in
/-- Peel one outermost `have`/`let` inside `Action`, `Yields`, `From`, `Ends`, or `KeepsStep`.
If it is a monadic join point (`__do_jp : A₁ → … → SysM R`), abstract it into an opaque local
`jp` + hypothesis `hjp` so it is proved once instead of duplicated across branches. Otherwise
zeta-reduce only that single outer `let` without touching inner join points. -/
elab "peel_jp" : tactic => withMainContext do
  let mvarId ← getMainGoal
  let target := (← instantiateMVars (← mvarId.getType)).consumeMData
  let fn := target.getAppFn
  let args := target.getAppArgs
  if args.isEmpty then throwError "peel_jp: not an application"
  let op := args.back!.consumeMData.headBeta
  let .letE name ty val body _ := op | throwError "peel_jp: inner term is not a let/have"
  let mkGoal (e : Expr) : Expr := mkAppN fn (args.pop.push e)
  let opTy ← inferType op
  let isJp ← forallTelescope ty fun _ retTy => isDefEq retTy opTy
  if isJp then
    let (nArgs, hType) ← forallTelescope ty fun xs _ => do
      pure (xs.size, ← mkForallFVars xs (mkGoal (mkAppN val xs)))
    let m1 ← mkFreshExprMVar hType
    let m2Type ← withLocalDeclD name ty fun jp => do
      let hJpTy ← forallTelescope ty fun xs _ =>
        mkForallFVars xs (mkGoal (mkAppN jp xs))
      withLocalDeclD `hjp hJpTy fun hjp =>
        mkForallFVars #[jp, hjp] (mkGoal (body.instantiate1 jp))
    let m2 ← mkFreshExprMVar m2Type
    mvarId.assign (mkApp2 m2 val m1)
    let (_, m1') ← m1.mvarId!.introNP nArgs
    let (_, m2') ← m2.mvarId!.introNP 2
    replaceMainGoal [m1', m2']
  else
    let newTarget := mkGoal (body.instantiate1 val)
    let m' ← mkFreshExprMVar newTarget
    mvarId.assign m'
    replaceMainGoal [m'.mvarId!]

open Lean Meta Elab Tactic in
elab "use_jp" : tactic => withMainContext do
  let mvarId ← getMainGoal
  let lctx ← getLCtx
  for ldecl in lctx do
    if !ldecl.isImplementationDetail && ldecl.userName == `hjp then
      let s ← saveState
      try
        let gs ← withTransparency .reducible <| mvarId.apply ldecl.toExpr
        if gs.isEmpty then
          replaceMainGoal gs
          return
      catch _ => pure ()
      restoreState s
  throwError "use_jp: no matching hjp"

theorem Action.mapM_list {α β : Type} (xs : List α) (f : α → SysM β) (hf : ∀ x, Action (f x)) :
    Action (xs.mapM f) := by
  have hloop : ∀ (ys : List α) (acc : List β), Action (List.mapM.loop f ys acc) := by
    intro ys
    induction ys with
    | nil => intro acc; unfold List.mapM.loop; exact Action.ret _
    | cons y ys ih =>
      intro acc; unfold List.mapM.loop
      exact Action.bind (hf y) fun v => ih (v :: acc)
  intro ctx last v ran
  exact hloop xs [] ran

theorem Action.modifyEvents (f : List Event → List Event) :
    Action (modify fun ctx => { ctx with events := f ctx.events } : SysM Unit) := by
  rintro _ _ _ ⟨⟩; exact MetaKept.refl _

theorem Action.requireHolds (r : Recorded Bool) (f : MissingFact) : Action (r.requireHolds f) :=
  Action.liftRequire _

theorem Yields.bind_yields {a : SysM Outcome} (ha : Yields a)
    {f : Outcome → SysM Outcome} (hf : ∀ o, NoRestore o → Yields (f o)) :
    Yields (a >>= f) := by
  intro ctx last out ran
  obtain ⟨o, mid, r1, r2⟩ := run_bind_ok ran
  obtain ⟨h1, hnr1⟩ := ha r1
  obtain ⟨h2, hnr2⟩ := hf o hnr1 r2
  exact ⟨h1.trans h2, hnr2⟩

theorem Yields.of_noRestore {o : Outcome} (h : NoRestore o) : Yields (pure o) := by
  rintro _ _ _ ⟨⟩; exact ⟨MetaKept.refl _, h⟩

theorem Action.bind_stop {α β : Type} (err : Stop) (f : α → SysM β) :
    Action ((throw err : SysM α) >>= f) := by
  intro ctx last v ran
  obtain ⟨_, _, r1, _⟩ := run_bind_ok ran
  cases r1

theorem From.seq_stop {k : KernelData} {α β : Type} (err : Stop) (f : α → SysM β) :
    From k ((throw err : SysM α) >>= f) :=
  From.of_action (Action.bind_stop err f)

theorem From.seq_pure {k : KernelData} {α β : Type} {a : α} {f : α → SysM β}
    (h : From k (f a)) : From k ((pure a : SysM α) >>= f) := by
  intro ctx last v prior ran
  obtain ⟨_, _, r1, r2⟩ := run_bind_ok ran
  cases r1
  exact h prior r2

theorem Yields.bind_stop {α : Type} (err : Stop) (f : α → SysM Outcome) :
    Yields ((throw err : SysM α) >>= f) := by
  intro ctx last out ran
  obtain ⟨_, _, r1, _⟩ := run_bind_ok ran
  cases r1

private def KeepsStep {β : Type} (a : SysM (ForInStep (Option Outcome × β))) : Prop :=
  ∀ {ctx last step}, a.run ctx = .ok (step, last) →
    MetaKept ctx.kernel last.kernel ∧
      match step with | .done p | .yield p => ∀ v, p.1 = some v → NoRestore v

private theorem KeepsStep.yield_none {β : Type} (b : β) : KeepsStep (pure (.yield (none, b))) := by
  rintro _ _ _ ⟨⟩; exact ⟨MetaKept.refl _, fun _ h => by cases h⟩

private theorem KeepsStep.done_none {β : Type} (b : β) : KeepsStep (pure (.done (none, b))) := by
  rintro _ _ _ ⟨⟩; exact ⟨MetaKept.refl _, fun _ h => by cases h⟩

private theorem KeepsStep.done_some {β : Type} {o : Outcome} (h : NoRestore o) (b : β) :
    KeepsStep (pure (.done (some o, b))) := by
  rintro _ _ _ ⟨⟩; exact ⟨MetaKept.refl _, fun _ hv => by cases hv; exact h⟩

private theorem KeepsStep.done_returns {β : Type} (v : BitVec 64) (b : β) :
    KeepsStep (pure (.done (some (Outcome.returns v), b))) :=
  KeepsStep.done_some (fun _ _ h => by cases h) b

private theorem KeepsStep.stop {β : Type} (err : Stop) :
    KeepsStep (throw err : SysM (ForInStep (Option Outcome × β))) := by
  rintro _ _ _ ⟨⟩

private theorem KeepsStep.bind {α β : Type} {a : SysM α} (ha : Action a)
    {f : α → SysM (ForInStep (Option Outcome × β))} (hf : ∀ x, KeepsStep (f x)) :
    KeepsStep (a >>= f) := by
  intro ctx last step ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  obtain ⟨hm, hnr⟩ := hf x r2
  exact ⟨(ha r1).trans hm, hnr⟩

private theorem KeepsStep.branch {β : Type} (c : Prop) [Decidable c]
    {y n : SysM (ForInStep (Option Outcome × β))} (hy : KeepsStep y) (hn : KeepsStep n) :
    KeepsStep (if c then y else n) := by
  split <;> assumption

private theorem Action.forIn_opt_outcome {α β : Type} (xs : List α) (init : β)
    (f : α → Option Outcome × β → SysM (ForInStep (Option Outcome × β)))
    (hf : ∀ x o b, (∀ v, o = some v → NoRestore v) → KeepsStep (f x (o, b))) :
    ∀ {ctx last p}, (forIn xs (none, init) f).run ctx = .ok (p, last) →
      MetaKept ctx.kernel last.kernel ∧ ∀ v, p.1 = some v → NoRestore v := by
  suffices ∀ (o : Option Outcome) (b : β), (∀ v, o = some v → NoRestore v) →
      ∀ {ctx last p}, (forIn xs (o, b) f).run ctx = .ok (p, last) →
        MetaKept ctx.kernel last.kernel ∧ ∀ v, p.1 = some v → NoRestore v by
    intro ctx last p h
    exact this none init (fun _ h => by cases h) h
  induction xs with
  | nil => intro o b hnr ctx last p h; simp only [List.forIn_nil] at h; cases h; exact ⟨MetaKept.refl _, hnr⟩
  | cons x xs ih =>
    intro o b hnr ctx last p h
    rw [List.forIn_cons] at h
    obtain ⟨step, mid, h1, h2⟩ := run_bind_ok h
    obtain ⟨hm1, hnr1⟩ := hf x o b hnr h1
    cases step with
    | done q => cases h2; exact ⟨hm1, hnr1⟩
    | yield q =>
      obtain ⟨hm2, hnr2⟩ := ih q.1 q.2 hnr1 h2
      exact ⟨hm1.trans hm2, hnr2⟩

private theorem Action.forIn_range_opt_outcome {β : Type} (r : Std.Legacy.Range) (init : β)
    (f : Nat → Option Outcome × β → SysM (ForInStep (Option Outcome × β)))
    (hf : ∀ x o b, (∀ v, o = some v → NoRestore v) → KeepsStep (f x (o, b))) :
    ∀ {ctx last p}, (forIn r (none, init) f).run ctx = .ok (p, last) →
      MetaKept ctx.kernel last.kernel ∧ ∀ v, p.1 = some v → NoRestore v := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Action.forIn_opt_outcome _ init f hf

private theorem Yields.forIn_range_opt {β : Type} (r : Std.Legacy.Range) (init : β)
    (body : Nat → Option Outcome × β → SysM (ForInStep (Option Outcome × β)))
    (hbody : ∀ x o b, (∀ v, o = some v → NoRestore v) → KeepsStep (body x (o, b)))
    {cont : Option Outcome × β → SysM Outcome}
    (hcont : ∀ o b, (∀ v, o = some v → NoRestore v) → Yields (cont (o, b))) :
    Yields (forIn r (none, init) body >>= cont) := by
  intro ctx last out ran
  obtain ⟨⟨o, b⟩, mid, r1, r2⟩ := run_bind_ok ran
  obtain ⟨hm1, hnr1⟩ := Action.forIn_range_opt_outcome r init body hbody r1
  obtain ⟨hm2, hnr2⟩ := hcont o b hnr1 r2
  exact ⟨hm1.trans hm2, hnr2⟩

macro "rstep" : tactic => `(tactic| (try dsimp only) <;> first
  | peel_jp
  | use_jp
  | with_reducible exact MetaWalk.Action.getContext
  | with_reducible exact MetaWalk.Action.answer
  | with_reducible apply MetaWalk.Action.ret
  | with_reducible apply MetaWalk.Action.stop
  | with_reducible apply MetaWalk.Action.bind_stop
  | with_reducible refine MetaWalk.Action.bind ?_ (fun _ => ?_)
  | with_reducible apply MetaWalk.Action.branch
  | ((with_reducible apply MetaWalk.Action.modifyKernel); intro _; exact MetaKept.of_fields)
  | split)

macro "ryield" : tactic => `(tactic| (try dsimp only) <;> first
  | peel_jp
  | use_jp
  | with_reducible apply MetaWalk.Yields.block
  | with_reducible apply MetaWalk.Yields.ret
  | with_reducible apply MetaWalk.Yields.stop
  | with_reducible apply MetaWalk.Yields.bind_stop
  | with_reducible apply MetaWalk.Yields.blocked
  | with_reducible apply MetaWalk.Yields.exits
  | with_reducible apply MetaWalk.Yields.branch
  | with_reducible refine MetaWalk.Yields.bind ?_ (fun _ => ?_)
  | rstep)

theorem Action.descriptorContext? (k : KernelData) (t : FileTable) (fd : DescriptorNumber) :
    Action (Files.descriptorContext? k t fd) := by
  unfold Files.descriptorContext?; repeat' rstep

theorem Action.openDescription32 (fd : BitVec 32) : Action (Files.openDescription? fd) := by
  unfold Files.openDescription?
  repeat' first | with_reducible exact Action.table | with_reducible apply Action.descriptorContext? | rstep

theorem Action.resourceLimit (res : Nat) : Action (Files.resourceLimit res) := by
  unfold Files.resourceLimit
  repeat' first | with_reducible exact Action.process | with_reducible apply Action.require | rstep

theorem Action.descriptorReservation (t : FileTable) (lim : Nat) (ceil : Option Nat) (minFd : Nat) :
    Action (Files.DescriptorReservationChoice.read t lim ceil minFd) := by
  unfold Files.DescriptorReservationChoice.read; repeat' rstep

/-! ## Time & Iovec helpers -/

theorem Action.readTimeSpec (addr : BitVec 64) : Action (readUserTimeSpec addr) := by
  unfold readUserTimeSpec
  repeat' first | with_reducible apply Action.readBytes | meta_step

theorem Action.readAtOrAfter (d : Deadline) : Action (Time.readAtOrAfter d) := by
  unfold Time.readAtOrAfter
  repeat' first | with_reducible apply Action.readTime | meta_step

theorem Action.readExpiry (d : Option Deadline) : Action (Time.readExpiry d) := by
  unfold Time.readExpiry discard
  repeat' first | with_reducible apply Action.mapConst () (Action.readAtOrAfter _) | meta_step

theorem Action.deadlineIn (c : Clock) (dur : Int) : Action (Time.deadlineIn c dur) := by
  unfold Time.deadlineIn
  repeat' first | with_reducible apply Action.readTime | meta_step

theorem Action.checkIovecsAccess (acc : AddressSpace.Access) (bs : List Files.Iovec) (n : Nat) :
    Action (Files.checkIovecsAccess acc bs n) := by
  induction bs generalizing n with
  | nil => exact Action.ret _
  | cons b rest ih =>
    cases n with
    | zero => exact Action.ret _
    | succ n =>
      unfold Files.checkIovecsAccess
      exact Action.bind (Action.access _ _ _) fun _ => ih _

theorem Action.peekAnswers (n : Nat) : Action (LinuxUser.Syscalls.peekAnswers n) := by
  unfold LinuxUser.Syscalls.peekAnswers; repeat' rstep

theorem Action.readCount : Action LinuxUser.Syscalls.readCount := by
  unfold LinuxUser.Syscalls.readCount; repeat' rstep

private theorem Action.peekErrorR : Action LinuxUser.Syscalls.peekError? := by
  unfold LinuxUser.Syscalls.peekError? LinuxUser.Syscalls.peekAnswer?; repeat' rstep

private theorem Action.readIfNextR (a : Answer) : Action (LinuxUser.Syscalls.readIfNext a) := by
  unfold LinuxUser.Syscalls.readIfNext LinuxUser.Syscalls.peekAnswer?
  try unfold discard
  repeat' first | with_reducible apply Action.mapConst () Action.answer | rstep

private theorem Action.timerfdReadChoice (n : Nat) : Action (Timerfd.ReadChoice.ofCount n) := by
  unfold Timerfd.ReadChoice.ofCount; repeat' rstep

private theorem Action.dumpChoice : Action Wait4.DumpChoice.read := by
  unfold Wait4.DumpChoice.read; repeat' rstep

private theorem Action.epollResumeChoice : Action Epoll.ResumeChoice.read := by
  unfold Epoll.ResumeChoice.read; repeat' rstep

private theorem Action.epollScanChoice : Action Epoll.ScanChoice.read := by
  unfold Epoll.ScanChoice.read; repeat' rstep

private theorem Action.queueAllocation : Action SendSignal.QueueAllocation.read := by
  unfold SendSignal.QueueAllocation.read
  repeat' first | with_reducible apply Action.succeeds | rstep

private theorem Action.pipeWriteChoice (n : Nat) : Action (LinuxUser.Syscalls.Pipe.WriteChoice.read n) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  try unfold discard
  repeat' first
    | with_reducible apply Action.peekAnswers
    | with_reducible apply Action.mapConst () Action.answer
    | rstep

theorem Action.copyIovecs (vec count : Nat) : Action (Files.copyIovecs vec count) := by
  have hloop (rem : Nat) (acc : List Files.Iovec) :
      Action (Files.copyIovecs.loop vec rem acc) := by
    induction rem generalizing acc with
    | zero => exact Action.ret _
    | succ rem ih =>
      unfold Files.copyIovecs.loop
      repeat' (first | with_reducible apply Action.readBytes | with_reducible apply ih | with_reducible apply Action.access | with_reducible exact Action.space | meta_step)
  unfold Files.copyIovecs
  repeat' first | with_reducible apply hloop | meta_step

theorem Action.importUserIovecs (addr : BitVec 64) (count : Nat) :
    Action (Files.importUserIovecs addr count) := by
  unfold Files.importUserIovecs Files.IovecAllocationChoice.read
  repeat' first | with_reducible apply Action.copyIovecs | with_reducible exact Action.peekErrorR | meta_step

theorem Action.readBuffers (bs : List UserBuffer) (count : Nat) (fault : Option Nat := none) :
    Action (Files.readBuffers bs count fault) := by
  unfold Files.readBuffers
  try dsimp +zetaHave only
  refine Action.bind (Action.forIn_list bs _ _ fun b st => ?_) fun _ => by repeat' rstep
  try dsimp +zetaHave only
  repeat' first | with_reducible apply Action.access | with_reducible exact Action.space | rstep

theorem Action.errorsOrGap (es us : List Errno) (gap : String) :
    Action (readErrorAnswerOrGap? es us gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft; repeat' rstep

private theorem Action.discardR {α : Type} {op : SysM α} (h : Action op) : Action (discard op) :=
  Action.mapConst () h

theorem Action.scatterWithCount (bs : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Action (Files.scatterWithCount bs bytes count) := by
  unfold Files.scatterWithCount
  try dsimp +zetaHave only
  refine Action.bind (Action.forIn_list bs _ _ fun b st => ?_) fun _ => by repeat' rstep
  try dsimp +zetaHave only
  repeat' first | with_reducible apply Action.writeEnd | rstep

/-! ## `SendSignal` & `Tkill` -/

theorem Action.sendSignalPrepare (target : Tid) (recv : Task) (sig : Nat) (code : BitVec 32) :
    Action (SendSignal.prepare target recv sig code) := by
  have hdisc : Action (SendSignal.discardInitStop recv.process sig) := by
    apply From.action; intro k
    unfold SendSignal.discardInitStop
    try dsimp +zetaHave only
    split
    · exact From.of_action (Action.ret _)
    · apply From.getContext; intro ctx saved
      try dsimp +zetaHave only
      split
      · exact From.of_action (Action.ret _)
      · refine From.seq ?_ (fun _ => From.of_action (Action.ret _))
        apply From.set
        have hmp := MetaKept.modifyProcess ctx.kernel recv.process
          (fun p => { p with sharedPending := p.sharedPending.filter fun i => i.number != Signal.SIGCONT })
          (fun _ => rfl)
        exact (saved.trans hmp).trans MetaKept.of_fields
  have hact (p) : Action (SendSignal.action p sig) := by unfold SendSignal.action; repeat' rstep
  have hign (k pid blk act) : Action (SendSignal.ignored k pid blk act sig) := by
    unfold SendSignal.ignored
    repeat' first | with_reducible apply Action.require | rstep
  have hq (s sp t u) : Action (SendSignal.queueEntry s sp t u sig code) := by
    unfold SendSignal.queueEntry
    repeat' first | with_reducible apply Action.succeeds | with_reducible exact Action.queueAllocation | rstep
  unfold SendSignal.prepare
  repeat' first
    | with_reducible exact Action.task
    | with_reducible exact Action.process
    | with_reducible exact hdisc
    | with_reducible apply hact
    | with_reducible apply hign
    | with_reducible apply hq
    | rstep

theorem Action.sendSignalQueue (target : Tid) (info : Signal.Info) :
    Action (SendSignal.queue target info) :=
  Action.modifyKernel _ (fun _ => MetaKept.of_fields)

theorem Yields.tkillSend (target : Tid) (recv : Task) (sig : Nat) (code : BitVec 32 := Signal.SI_TKILL) :
    Yields (Tkill.send target recv sig code) := by
  unfold Tkill.send SendSignal.killCaller
  refine Yields.bind (Action.sendSignalPrepare target recv sig code) fun del => ?_
  cases del with
  | dropped res => exact Yields.ret res
  | fatal => refine Yields.bind Action.task fun t => Yields.exitFatal t.process _
  | queued info => refine Yields.bind (Action.sendSignalQueue target info) fun _ => Yields.ret 0

theorem Action.sendFileSizeSignal : Action SendSignal.sendFileSizeSignal := by
  unfold SendSignal.sendFileSizeSignal
  refine Action.bind Action.current fun tid => ?_
  refine Action.bind Action.task fun task => ?_
  refine Action.bind (Action.sendSignalPrepare tid task _ _) fun del => ?_
  cases del with
  | dropped _ => exact Action.ret _
  | fatal => exact Action.ret _
  | queued info => exact Action.sendSignalQueue tid info

/-! ## Non-socket wait operations (`Futex`, `Eventfd`, `Timerfd`, `Pipe`, `Wait4`, `Nanosleep`, `Poll`, `Epoll`, `Mremap`, `Kvm`) -/

theorem Action.futexResume (tid : Tid) (task : Task) (entry : SyscallEntry) (wait : FutexWait) :
    Action (Futex.resume tid task entry wait) := by
  have hchoice (sp : Bool) : Action (Futex.ResumeChoice.read sp) := by
    unfold Futex.ResumeChoice.read; repeat' rstep
  have hretry : Action ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.retry) tid task entry wait) := by
    apply From.action; intro k
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.retry))))
    have hacc : Action (checkUserAccessFor task .read wait.address.toNat 4) := by
      unfold checkUserAccessFor
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
      repeat' first
        | with_reducible exact Action.space
        | with_reducible exact Action.task
        | with_reducible exact Action.current
        | with_reducible apply Action.succeeds
        | (rintro _ _ _ ⟨⟩; exact MetaKept.refl _)
        | rstep
    apply From.getContext; intro ctx saved
    peel_jp
    cases hsp : ctx.kernel.space? task.space with
    | none => exact From.of_action (Action.stop _)
    | some space =>
      dsimp only
      have hbody : From k (do
          checkUserAccessFor task .read wait.address.toNat 4
          let some (key, kernel) := Futex.lookup? ctx.kernel task wait.address wait.key.isPrivate
            | throw (.input .invalid)
          let some space := kernel.space? task.space | throw (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.waiterSpaceMissing)
          let some word := (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wordAt) kernel space wait.address | throw (.input .invalid)
          setKernel kernel
          if word != wait.expected then return some Errno.EAGAIN.result
          Syscalls.modifyKernel fun kernel => kernel.modifyTask tid fun task =>
            { task with phase := .blocked entry (.futex { wait with key }) }
          return none) := by
        refine From.seq (From.of_action hacc) fun _ => ?_
        cases hl : Futex.lookup? ctx.kernel task wait.address wait.key.isPrivate with
        | none => exact From.of_action (Action.stop _)
        | some p =>
          obtain ⟨key, k'⟩ := p
          dsimp only
          have hm' : MetaKept ctx.kernel k' := by
            unfold Futex.lookup? at hl
            repeat' (try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq, Prod.mk.injEq] at hl); first
              | contradiction
              | exact MetaKept.refl _
              | (obtain ⟨_, _, hl⟩ := hl)
              | (have h := MetaKept.cow_page ctx.kernel task.space (wait.address.toNat / BackingStore.pageSize)
                 rw [‹ctx.kernel.copyFilePage task.space (wait.address.toNat / BackingStore.pageSize) = some k'›] at h
                 exact h)
              | (subst ‹ctx.kernel = k'›; exact MetaKept.refl _)
              | split at hl
          cases hksp : k'.space? task.space with
          | none => dsimp only; with_reducible apply From.of_action; exact Action.stop _
          | some space' =>
            dsimp only
            cases hw : (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wordAt) k' space' wait.address with
            | none => dsimp only; with_reducible apply From.of_action; exact Action.stop _
            | some word =>
              dsimp only
              with_reducible apply From.seq
              · exact From.set (saved.trans hm')
              · intro _
                apply From.branch
                · with_reducible apply From.of_action; exact Action.ret _
                · with_reducible apply From.seq
                  · exact From.of_action (Action.modifyKernel _ fun _ => MetaKept.of_fields)
                  · intro _; with_reducible apply From.of_action; exact Action.ret _
      apply From.branch
      · exact From.seq (From.of_action (Action.futexCheckBacking _ _)) fun _ => hbody
      · exact hbody
  unfold Futex.resume
  repeat' first
    | with_reducible exact hretry
    | with_reducible apply hchoice
    | with_reducible apply Action.readExpiry
    | rstep

theorem Yields.eventfdResumeRead (file : OpenFileId) (buf : BitVec 64) :
    Yields (Eventfd.resumeRead file buf) := by
  unfold Eventfd.resumeRead
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.getCounter))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.readCounter))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.setCounter))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.copyResult))))
  repeat' first
    | with_reducible apply Action.writeBytes
    | ryield

theorem Yields.eventfdResumeWrite (file : OpenFileId) (val : BitVec 64) :
    Yields (Eventfd.resumeWrite file val) := by
  unfold Eventfd.resumeWrite
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.getCounter))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.writeCounter))))
  repeat' first
    | ((with_reducible apply Action.modifyKernel); intro k; exact MetaKept.raiseEventfd k _ _ _)
    | ryield

theorem Yields.eventfdInterrupt (file : OpenFileId) (waits : Eventfd.State → Bool) :
    Yields (Eventfd.interrupt file waits) := by
  unfold Eventfd.interrupt
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.getCounter))))
  repeat' ryield

theorem Yields.eventfdRead (file : OpenFileId) (opened : OpenFile) (state : Eventfd.State)
    (buf count : BitVec 64) : Yields (Eventfd.read file opened state buf count) := by
  unfold Eventfd.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.readCounter))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.setCounter))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.copyResult))))
  repeat' first
    | with_reducible apply Action.writeBytes
    | ryield

theorem Yields.eventfdWrite (file : OpenFileId) (opened : OpenFile) (state : Eventfd.State)
    (buf count : BitVec 64) : Yields (Eventfd.write file opened state buf count) := by
  unfold Eventfd.write
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.writeCounter))))
  repeat' first
    | with_reducible apply Action.read64
    | ((with_reducible apply Action.modifyKernel); intro k; exact MetaKept.raiseEventfd k _ _ _)
    | ryield

private theorem Action.timerfdSetState (file : OpenFileId) (st : Timerfd.State) :
    Action ((privconst% LinuxUser.Syscalls.Timerfd LinuxUser.Syscalls.Timerfd.setState) file st) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.setState))))
  rintro _ _ _ ⟨⟩; exact MetaKept.of_fields

theorem Yields.timerfdResumeRead (file : OpenFileId) (buf : BitVec 64) :
    Yields (Timerfd.resumeRead file buf) := by
  have hfwd (st d) : Action ((privconst% LinuxUser.Syscalls.Timerfd LinuxUser.Syscalls.Timerfd.forward) st d) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.forward))))
    repeat' first | with_reducible apply Action.readAtOrAfter | rstep
  unfold Timerfd.resumeRead
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.getState))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.readExpirations))))
  unfold discard
  repeat' first
    | with_reducible apply hfwd
    | with_reducible apply Action.timerfdSetState
    | with_reducible apply Action.mapConst () (Action.writeCount _ _ _ _)
    | with_reducible exact Action.readCount
    | with_reducible apply Action.timerfdReadChoice
    | ryield

theorem Yields.timerfdRead (file : OpenFileId) (opened : OpenFile) (state : Timerfd.State)
    (buf count : BitVec 64) : Yields (Timerfd.read file opened state buf count) := by
  have hfwd (st d) : Action ((privconst% LinuxUser.Syscalls.Timerfd LinuxUser.Syscalls.Timerfd.forward) st d) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.forward))))
    repeat' first | with_reducible apply Action.readAtOrAfter | rstep
  unfold Timerfd.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.readExpirations))))
  unfold discard
  repeat' first
    | with_reducible apply hfwd
    | with_reducible apply Action.timerfdSetState
    | with_reducible apply Action.mapConst () (Action.writeCount _ _ _ _)
    | with_reducible exact Action.readCount
    | with_reducible apply Action.timerfdReadChoice
    | ryield

theorem Yields.timerfdInterrupt (file : OpenFileId) : Yields (Timerfd.interrupt file) := by
  unfold Timerfd.interrupt
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.getState))))
  repeat' ryield

theorem Yields.pipeReadPass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (bs : List UserBuffer) (count : Nat) (first : Bool) :
    Yields ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id bs count first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.setPipe))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyReaders))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyWriters))))
  have hof (a c : Nat) : Action (Pipe.ReadChoice.ofCount a c) := by
    unfold Pipe.ReadChoice.ofCount; repeat' meta_step
  repeat' first
    | with_reducible apply Yields.block
    | with_reducible apply Yields.ret
    | with_reducible apply Yields.stop
    | with_reducible refine Yields.bind ?_ (fun _ => ?_)
    | with_reducible exact Action.readCount
    | with_reducible apply Action.discardR
    | with_reducible apply hof
    | with_reducible apply Action.scatterWithCount
    | with_reducible apply Action.modifyKernel _ (fun _ => MetaKept.of_fields)
    | with_reducible apply Action.modifyKernel _ (fun k => (MetaKept.notifyPipe k _ _).1)
    | with_reducible apply Action.modifyKernel _ (fun k => (MetaKept.notifyPipe k _ _).2)
    | meta_step

theorem Yields.pipeResumeRead (file : OpenFileId) (bs : List UserBuffer) (count : Nat) :
    Yields (Pipe.resumeRead file bs count) := by
  unfold Pipe.resumeRead
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' first
    | with_reducible apply Yields.pipeReadPass
    | with_reducible apply Yields.stop
    | with_reducible refine Yields.bind ?_ (fun _ => ?_)
    | meta_step

theorem Yields.pipeRead (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) :
    Yields (Pipe.read file opened id buf count) := by
  unfold Pipe.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' first
    | with_reducible apply Yields.pipeReadPass
    | with_reducible apply Yields.ret
    | with_reducible apply Yields.stop
    | with_reducible refine Yields.bind ?_ (fun _ => ?_)
    | meta_step

theorem Yields.pipeInterruptRead (file : OpenFileId) : Yields (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' first
    | with_reducible apply Yields.ret
    | with_reducible apply Yields.stop
    | with_reducible refine Yields.bind ?_ (fun _ => ?_)
    | meta_step

private theorem Action.pipeNotifyAfterWrite (id : PipeId) (first : Bool) :
    Action ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyReaders))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyWriters))))
  repeat' first
    | with_reducible apply Action.modifyKernel _ (fun k => (MetaKept.notifyPipe k _ _).1)
    | with_reducible apply Action.modifyKernel _ (fun k => (MetaKept.notifyPipe k _ _).2)
    | meta_step

theorem Yields.pipeWritePass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (bs : List UserBuffer) (count written : Nat) (first : Bool) :
    Yields ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id bs count written first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.setPipe))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyReaders))))
  try unfold discard
  repeat' first
    | with_reducible apply Action.pipeWriteChoice
    | ((with_reducible refine Yields.bind_yields (Yields.tkillSend _ _ _ _) fun o hnr => ?_);
       repeat' first
         | with_reducible apply Action.pipeNotifyAfterWrite
         | (cases o <;> first | exact Yields.exits | exact Yields.ret _)
         | ryield)
    | with_reducible apply Action.pipeNotifyAfterWrite
    | with_reducible apply Action.mapConst () Action.answer
    | ((with_reducible apply Action.forIn_list); intro _ _;
       repeat' first | with_reducible apply Action.readBuffers | rstep)
    | ((with_reducible apply Action.modifyKernel); intro k; exact (MetaKept.notifyPipe k _ _).1)
    | with_reducible exact Action.current
    | with_reducible exact Action.task
    | ryield

theorem Yields.pipeResumeWrite (file : OpenFileId) (bs : List UserBuffer) (count written : Nat) :
    Yields (Pipe.resumeWrite file bs count written) := by
  unfold Pipe.resumeWrite
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' first
    | with_reducible apply Yields.pipeWritePass
    | ryield

theorem Yields.pipeWrite (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) :
    Yields (Pipe.write file opened id buf count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply Yields.pipeWritePass | ryield

theorem Yields.pipeVector (file : OpenFileId) (opened : OpenFile) (id : PipeId) (addr : BitVec 64)
    (count : BitVec 32) (writing : Bool) : Yields (Pipe.vector file opened id addr count writing) := by
  unfold Pipe.vector
  refine Yields.bind (Action.importUserIovecs _ _) fun imp => ?_
  cases imp with
  | failed e => exact Yields.ret _
  | empty => exact Yields.ret _
  | imported iter =>
    dsimp only
    split
    · exact Yields.pipeWritePass _ _ _ _ _ _ _
    · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))
        $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
      repeat' first
        | with_reducible apply Yields.pipeReadPass
        | ryield

theorem Yields.pipeInterruptWrite (file : OpenFileId) (written : Nat) :
    Yields (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' first
    | with_reducible apply Action.pipeNotifyAfterWrite
    | ryield

theorem Yields.wait4DoWait (target : WaitTarget) (addr usage : BitVec 64) (nohang : Bool) :
    Yields ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
  have hru : Action LinuxUser.Syscalls.Wait4.UsageChoice.read := by
    unfold LinuxUser.Syscalls.Wait4.UsageChoice.read
    repeat' rstep
  have hsw (cd st) : Action ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) cd st) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.statusWord))))
    cases st <;> repeat' first | with_reducible exact Action.dumpChoice | rstep
  apply Ends.yields; intro k
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.doWait))))
  refine Ends.seq (From.of_action Action.task) fun caller => ?_
  apply Ends.getContext; intro ctx saved
  repeat' peel_jp
  split
  · repeat' first
      | with_reducible exact Ends.of_yields (Yields.ret _)
      | with_reducible exact Ends.of_yields (Yields.block _)
      | split
  · refine Ends.seq (From.of_action (Action.selectChild _ _ _)) fun p => ?_
    refine Ends.seq (From.of_action hru) fun own => ?_
    repeat' peel_jp
    · have hmp := MetaKept.modifyProcess (ctx.kernel.reapProcess p.1) caller.process
        (fun parent => { parent with reapedUsage := parent.reapedUsage.add (p.2.1.reapedUsage.add own) })
        (fun _ => rfl)
      with_reducible apply Ends.seq
      · exact From.set ((saved.trans (MetaKept.reapProcess ctx.kernel p.1)).trans hmp)
      · intro _
        refine Ends.of_yields ?_
        repeat' first
          | with_reducible apply hsw
          | with_reducible apply Action.write32
          | with_reducible apply Action.writeBytes
          | ryield
    · apply Ends.branch
      · with_reducible apply Ends.seq
        · exact From.of_action (Action.stop _)
        · intro _; use_jp
      · use_jp

theorem Yields.wait4Resume (target : WaitTarget) (addr usage : BitVec 64) :
    Yields (Wait4.resume target addr usage) := Yields.wait4DoWait target addr usage false

theorem Yields.wait4Execute (raw : RawArguments) : Yields (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' first
    | with_reducible apply Yields.wait4DoWait
    | ryield

theorem Yields.nanosleepResume (sleep : Sleep) : Yields (Time.Nanosleep.resume sleep) := by
  unfold Time.Nanosleep.resume
  exact Yields.bind (Action.readExpiry _) fun _ => Yields.ret 0

theorem Yields.nanosleepInterrupt (sleep : Sleep) : Yields (Time.Nanosleep.interrupt sleep) := by
  unfold Time.Nanosleep.interrupt
  repeat' first
    | with_reducible apply Action.readTime
    | with_reducible apply Action.writeBytes
    | ryield

theorem Yields.nanosleepExecute (args : Time.Nanosleep.Arguments) :
    Yields (Time.Nanosleep.execute args) := by
  have htc (id abs) : Action ((privconst% LinuxUser.Syscalls.Time.Nanosleep LinuxUser.Syscalls.Time.Nanosleep.timerClock) id abs) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
    repeat' rstep
  unfold Time.Nanosleep.execute
  repeat' first
    | with_reducible apply htc
    | with_reducible apply Action.readTimeSpec
    | with_reducible apply Action.modifyCurrentTask
    | with_reducible apply Action.deadlineIn
    | with_reducible exact Action.task
    | ryield

private theorem Action.pollQuery (entries : List Poll.Entry) :
    Action ((privconst% LinuxUser.Syscalls.Files.Poll LinuxUser.Syscalls.Files.Poll.query) entries) := by
  have hread (k t e) : Action (Files.Poll.readiness k t e) := by
    unfold Files.Poll.readiness Files.FileOperations.pollReadiness
      Files.gapOnDeviceNodeOrDevtmpfsFile Files.deviceNodeGap
    repeat' first
      | with_reducible apply Action.descriptorContext?
      | rstep
  have hrev (f) : Action (Files.Poll.ReventsChoice.read f) := by
    unfold Files.Poll.ReventsChoice.read; repeat' rstep
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Poll `LinuxUser.Syscalls.Files.Poll.query))))
  repeat' first
    | with_reducible exact Action.table
    | ((with_reducible apply Action.mapM_list); intro _;
       repeat' first | with_reducible apply hread | with_reducible apply Action.map _ (hrev _) | rstep)
    | rstep

private theorem Yields.pollFinish (addr : Nat) (revents : List (BitVec 16)) (fail : Option Errno := none) :
    Yields ((privconst% LinuxUser.Syscalls.Files.Poll LinuxUser.Syscalls.Files.Poll.finish) addr revents fail) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Poll `LinuxUser.Syscalls.Files.Poll.finish))))
  repeat' first
    | with_reducible exact Action.readCount
    | ((with_reducible apply Action.forIn_list); intro _ _;
       apply From.action; intro k; apply From.getContext; intro ctx saved;
       cases hc : ctx.kernel.copyToUser _ _ with
       | none => exact From.of_action (Action.stop _)
       | some nxt => exact From.seq (From.set (saved.trans (MetaKept.copyToUser hc))) fun _ => From.of_action (Action.ret _))
    | with_reducible apply Action.fault
    | with_reducible apply Action.failStore
    | ryield

theorem Yields.pollResume (wait : Poll.Wait) : Yields (Files.Poll.resume wait) := by
  have hch : Action Files.Poll.ResumeChoice.read := by
    unfold Files.Poll.ResumeChoice.read; repeat' rstep
  unfold Files.Poll.resume
  repeat' first
    | with_reducible exact hch
    | with_reducible apply Action.access
    | with_reducible apply Yields.pollFinish
    | with_reducible apply Action.readExpiry
    | with_reducible apply Action.pollQuery
    | with_reducible exact Action.task
    | ryield

theorem Yields.pollInterrupt (wait : Poll.Wait) : Yields (Files.Poll.interrupt wait) := by
  unfold Files.Poll.interrupt
  repeat' first
    | with_reducible apply Action.access
    | with_reducible apply Yields.pollFinish
    | with_reducible apply Action.pollQuery
    | ryield

theorem Yields.epollResume (pending : Epoll.Wait) : Yields (Epoll.resume pending) := by
  have hst (id) : Action ((privconst% LinuxUser.Syscalls.Epoll LinuxUser.Syscalls.Epoll.stateFor) id) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Epoll `LinuxUser.Syscalls.Epoll.stateFor))))
    repeat' first | with_reducible exact Action.epollResumeChoice | with_reducible exact Action.epollScanChoice | rstep
  have hset (id s) : Action ((privconst% LinuxUser.Syscalls.Epoll LinuxUser.Syscalls.Epoll.setState) id s) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Epoll `LinuxUser.Syscalls.Epoll.setState))))
    rintro _ _ _ ⟨⟩; exact MetaKept.of_fields
  have hfr (f ev) : Action ((privconst% LinuxUser.Syscalls.Epoll LinuxUser.Syscalls.Epoll.fileReadiness) f ev) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Epoll `LinuxUser.Syscalls.Epoll.fileReadiness))))
    repeat' first | with_reducible exact Action.epollResumeChoice | with_reducible exact Action.epollScanChoice | rstep
  have hrd (id ev) : Action ((privconst% LinuxUser.Syscalls.Epoll LinuxUser.Syscalls.Epoll.readiness) id ev) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Epoll `LinuxUser.Syscalls.Epoll.readiness))))
    repeat' first
    | with_reducible exact Action.epollResumeChoice
    | with_reducible exact Action.epollScanChoice | with_reducible apply hfr | rstep
  have hscan (prog) : Yields ((privconst% LinuxUser.Syscalls.Epoll LinuxUser.Syscalls.Epoll.scanStep) pending prog) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Epoll `LinuxUser.Syscalls.Epoll.scanStep))))
    repeat' first
    | with_reducible exact Action.epollResumeChoice
    | with_reducible exact Action.epollScanChoice
      | with_reducible apply hst
      | with_reducible apply hset
      | with_reducible apply hrd
      | with_reducible apply Action.write32
      | with_reducible apply Action.write64
      | with_reducible exact Action.task
      | ryield
  unfold Epoll.resume
  repeat' first
    | with_reducible exact Action.epollResumeChoice
    | with_reducible exact Action.epollScanChoice
    | with_reducible apply hscan
    | with_reducible apply Action.readExpiry
    | with_reducible apply hst
    | with_reducible apply hset
    | with_reducible exact Action.task
    | ryield

theorem Yields.epollInterrupt (pending : Epoll.Wait) : Yields (Epoll.interrupt pending) := by
  unfold Epoll.interrupt
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Epoll `LinuxUser.Syscalls.Epoll.stateFor))))
  repeat' ryield

theorem Yields.mremapResume (args : Memory.Mremap.Arguments) : Yields (Memory.Mremap.resume args) := by
  have hresize (k sid sp addr u) (ok : Memory.Mremap.resize k sid sp args addr = some u) : MetaKept k u := by
    unfold Memory.Mremap.resize at ok
    dsimp +zetaHave only at ok
    split at ok
    · simp only [pure, Option.some.injEq] at ok; subst ok; exact MetaKept.unmapPages k _ _ _
    · cases hreg : sp.region? (args.address.toNat / BackingStore.pageSize) with
      | none => simp [hreg] at ok
      | some p =>
        simp only [hreg, Option.bind_eq_bind, Option.bind_some] at ok
        have hbase (f : Option FileId) (g : AddressSpace → AddressSpace) :
            MetaKept k ((((if f.isNone then k.allocateZeroed (args.newBytes / BackingStore.pageSize - args.oldBytes / BackingStore.pageSize) else (0, k)).2).unmapPages sid (args.address.toNat / BackingStore.pageSize) (args.oldBytes / BackingStore.pageSize)).modifySpace sid g) := by
          have h1 : MetaKept k (if f.isNone then k.allocateZeroed (args.newBytes / BackingStore.pageSize - args.oldBytes / BackingStore.pageSize) else (0, k)).2 := by
            split <;> first | exact MetaKept.of_fields | exact MetaKept.refl k
          exact (h1.trans (MetaKept.unmapPages _ sid (args.address.toNat / BackingStore.pageSize) (args.oldBytes / BackingStore.pageSize))).trans (MetaKept.modifySpace _ sid g)
        have hstep (f : Option FileId) (g : AddressSpace → AddressSpace) :
            MetaKept k (match f with
              | some file => ((((if f.isNone then k.allocateZeroed (args.newBytes / BackingStore.pageSize - args.oldBytes / BackingStore.pageSize) else (0, k)).2).unmapPages sid (args.address.toNat / BackingStore.pageSize) (args.oldBytes / BackingStore.pageSize)).modifySpace sid g).syncFile file
              | none => (((if f.isNone then k.allocateZeroed (args.newBytes / BackingStore.pageSize - args.oldBytes / BackingStore.pageSize) else (0, k)).2).unmapPages sid (args.address.toNat / BackingStore.pageSize) (args.oldBytes / BackingStore.pageSize)).modifySpace sid g) := by
          cases f with
          | none => exact hbase none g
          | some file => exact (hbase (some file) g).trans (MetaKept.syncFile _ file)
        split at ok
        · split at ok
          · simp only [pure, Option.some.injEq] at ok
            subst ok
            exact hstep _ _
          · simp at ok
        · simp only [pure, Option.some.injEq] at ok
          subst ok
          exact hstep _ _
  have heff (k sid sp) (bounds : Memory.Mremap.Bounds) (ch : Memory.Mremap.Choice sp args bounds) (res)
      (ok : Memory.Mremap.effect k sid sp args ch = some res) :
      MetaKept k res.kernel := by
    unfold Memory.Mremap.effect at ok
    cases hv : Memory.Mremap.validate args with
    | some err => simp only [hv] at ok; cases ok; exact MetaKept.refl k
    | none =>
      simp only [hv] at ok
      cases ch with
      | failed err _ =>
        dsimp only at ok
        split at ok
        · cases ok
          unfold Memory.Munmap.effect
          repeat' split
          all_goals first | exact MetaKept.of_fields | exact MetaKept.refl k
        · cases ok
          exact MetaKept.refl k
      | resized addr =>
        dsimp only at ok
        unfold Memory.Mremap.resizedEffect at ok
        cases hm : sp.mappingAt? args.address.toNat with
        | none => simp only [hm, pure] at ok; cases ok; exact MetaKept.refl k
        | some m =>
          simp only [hm] at ok
          cases h0 : (args.oldBytes == 0) with
          | true =>
            simp only [h0, ↓reduceIte] at ok
            cases hk : m.kind with
            | sharedFile _ _ | sharedAnonymous =>
              simp only [hk] at ok
              cases hsame : (addr.val == args.address.toNat) with
              | true => simp only [hsame, ↓reduceIte, pure] at ok; cases ok; exact MetaKept.refl k
              | false =>
                simp only [hsame, Bool.false_eq_true, ↓reduceIte] at ok
                cases hr : Memory.Mremap.resize k sid sp args addr.val with
                | none => simp only [hr, Option.bind_eq_bind, Option.bind_none] at ok; cases ok
                | some u => simp only [hr, Option.bind_eq_bind, Option.bind_some, pure] at ok; cases ok; exact hresize k sid sp _ u hr
            | _ =>
              simp only [hk, pure] at ok; cases ok; exact MetaKept.refl k
          | false =>
            simp only [h0, Bool.false_eq_true, ↓reduceIte] at ok
            cases hshr : (decide (args.newBytes < args.oldBytes) &&
                decide (args.address.toNat + args.oldBytes > Memory.Range.taskSize)) with
            | true => simp only [hshr, ↓reduceIte, pure] at ok; cases ok; exact MetaKept.refl k
            | false =>
              simp only [hshr, Bool.false_eq_true, ↓reduceIte] at ok
              have hfin (b : Bool) : (if (b && addr.val == args.address.toNat &&
                  (!args.growsInPlace sp || args.exceedsAddressSpaceLimit sp bounds.limits)) = true then
                  pure (Syscalls.Effect.returning Errno.ENOMEM.result k)
                else do
                  let u ← Memory.Mremap.resize k sid sp args addr.val
                  pure (Syscalls.Effect.returning (BitVec.ofNat 64 addr.val) u)) = some res →
                  MetaKept k res.kernel := by
                intro h
                cases hnomem : (b && addr.val == args.address.toNat &&
                    (!args.growsInPlace sp || args.exceedsAddressSpaceLimit sp bounds.limits)) with
                | true => simp only [hnomem, ↓reduceIte, pure] at h; cases h; exact MetaKept.refl k
                | false =>
                  simp only [hnomem, Bool.false_eq_true, ↓reduceIte] at h
                  cases hr : Memory.Mremap.resize k sid sp args addr.val with
                  | none => simp only [hr, Option.bind_eq_bind, Option.bind_none] at h; cases h
                  | some u => simp only [hr, Option.bind_eq_bind, Option.bind_some, pure] at h; cases h; exact hresize k sid sp _ u hr
              by_cases hgrow : args.oldBytes < args.newBytes
              · simp only [hgrow, ↓reduceIte] at ok
                cases hw : Memory.withinOneVma? sp (args.address.toNat / BackingStore.pageSize)
                    (args.oldBytes / BackingStore.pageSize) with
                | none => simp only [hw, Option.bind_eq_bind, Option.bind_none] at ok; cases ok
                | some within =>
                  simp only [hw, Option.bind_eq_bind, Option.bind_some] at ok
                  cases within with
                  | false =>
                    simp only [Bool.not_false, ↓reduceIte, pure] at ok; cases ok; exact MetaKept.refl k
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
                    exact hfin (decide True) ok
              · simp only [hgrow, ↓reduceIte] at ok
                exact hfin (decide False) ok
  have hchk (ref) : Action (Memory.Mremap.checkModeled args ref) := by
    unfold Memory.Mremap.checkModeled
    repeat' first | with_reducible exact Action.task | with_reducible exact Action.space | rstep
  have hgb : Action Memory.Mremap.getBounds := by
    unfold Memory.Mremap.getBounds
    repeat' first | with_reducible exact Action.process | with_reducible exact Action.task | rstep
  have hci (fs sp b) : Action (Memory.Mremap.checkInterruptible args fs sp b) := by
    unfold Memory.Mremap.checkInterruptible; repeat' rstep
  have hch (fs sp b) : Action (Memory.Mremap.Choice.read fs sp args b) := by
    unfold Memory.Mremap.Choice.read
    repeat' first | with_reducible apply hci | rstep
  have hcomp : Yields (Memory.Mremap.complete args) := by
    apply Ends.yields; intro k
    unfold Memory.Mremap.complete
    refine Ends.seq (From.of_action Action.task) fun task => ?_
    refine Ends.seq (From.of_action Action.space) fun sp => ?_
    apply Ends.getContext; intro ctx saved
    refine Ends.seq (From.of_action hgb) fun b => ?_
    refine Ends.seq (From.of_action (hch ctx.kernel.fileSystem sp b)) fun ch => ?_
    cases he : Memory.Mremap.effect ctx.kernel task.space sp args ch with
    | none => exact Ends.of_yields (Yields.stop _)
    | some eff =>
      dsimp only
      have hm := heff ctx.kernel task.space sp b ch eff he
      unfold applyEffect
      with_reducible apply Ends.seq
      · exact From.seq (From.set (saved.trans hm)) fun _ => From.of_action (Action.ret _)
      · intro _; exact Ends.of_yields (Yields.ret _)
  unfold Memory.Mremap.resume Memory.Mremap.resumeInterrupted
  repeat' first
    | with_reducible exact hcomp
    | with_reducible apply hchk
    | with_reducible apply hci
    | with_reducible exact hgb
    | with_reducible exact Action.space
    | with_reducible exact Action.task
    | with_reducible apply Action.readIfNextR
    | ryield

theorem Action.kvmResume (tid : Tid) (task : Task) (entry : SyscallEntry) (id : KvmVcpuId) :
    Action (Kvm.resume tid task entry id) := by
  have hws (k sp addr bytes u)
      (ok : (privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeSpace) k sp addr bytes = some u) :
      MetaKept k u := by
    revert ok
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.writeSpace))))
    intro ok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    exact (MetaKept.cow_pages k sp addr bytes.length).trans MetaKept.of_fields
  have hgs (vm addr bytes) : Action (Kvm.applyGuestStore tid vm addr bytes) := by
    apply From.action; intro k
    unfold Kvm.applyGuestStore
    try dsimp +zetaHave only
    split
    · exact From.of_action (Action.stop _)
    · apply From.getContext; intro ctx saved
      try dsimp +zetaHave only
      split
      · exact From.of_action (Action.stop _)
      · cases hw : (privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeSpace) ctx.kernel vm.space addr bytes with
        | none => exact From.of_action (Action.stop _)
        | some u =>
          exact From.seq (From.set (saved.trans (hws _ _ _ _ _ hw))) fun _ =>
            From.of_action (Action.modifyEvents (· ++ [.guestStore tid vm.space addr bytes]))
  have hsig (w) : Action ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.applyIoeventfdSignal) w) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.applyIoeventfdSignal))))
    exact Action.modifyKernel _ (fun k => MetaKept.signalEventfd k _ _)
  have hrem (vmId sp addr) : Action ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.removeApicAccess) vmId sp addr) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.removeApicAccess))))
    exact Action.modifyKernel _ (fun _ => MetaKept.of_fields)
  have hrr (vcpu) : Action ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.readRun) vcpu) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.readRun))))
    repeat' rstep
  have hwr (vcpu bs) : Action ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeRun) vcpu bs) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.writeRun))))
    exact Action.modifyKernel _ (fun _ => MetaKept.of_fields)
  have hcomp (vcpu c) : Action ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.complete) vcpu c) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.complete))))
    repeat' first | with_reducible apply hrr | with_reducible apply hwr | rstep
  have hwake (vcpu w) : Action ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.wakeFromInitWait) id vcpu w) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.wakeFromInitWait))))
    repeat' first | with_reducible apply hrr | with_reducible apply hwr | rstep
  have himg (m f) : Action ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.Run.readImage) m f) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.Run.readImage))))
    repeat' rstep
  have hiw (s) : Action (Kvm.Run.InitWake.read s) := by
    unfold Kvm.Run.InitWake.read
    repeat' first | with_reducible apply himg | rstep
  have hcompl : Action Kvm.Run.Completion.read := by
    unfold Kvm.Run.Completion.read
    repeat' first | with_reducible apply himg | rstep
  have hgsr : Action Kvm.Run.GuestStore.read := by
    unfold Kvm.Run.GuestStore.read; repeat' rstep
  have hioev (vm) : Action (Kvm.Run.IoeventfdSignal.read vm) := by
    unfold Kvm.Run.IoeventfdSignal.read; repeat' rstep
  have hrc (vm) : Action (Kvm.Run.ResumeChoice.read vm) := by
    unfold Kvm.Run.ResumeChoice.read
    repeat' first
      | with_reducible apply Action.peekAnswers
      | with_reducible apply himg
      | with_reducible exact hcompl
      | with_reducible exact hgsr
      | with_reducible apply hioev
      | rstep
  have hapic : Action Kvm.Run.ApicAccessChoice.read := by
    unfold Kvm.Run.ApicAccessChoice.read; repeat' rstep
  unfold Kvm.resume
  repeat' first
    | with_reducible apply hgs
    | with_reducible apply hsig
    | with_reducible apply hrem
    | with_reducible apply hcomp
    | with_reducible apply hwake
    | with_reducible apply hiw
    | with_reducible apply hrc
    | with_reducible exact hapic
    | rstep

/-! ## Socket helpers, transfer and connect (AF_VSOCK, the only family in the model) -/

theorem Action.heldSocket (file : OpenFileId) : Action (Socket.heldSocket file) := by
  unfold Socket.heldSocket; repeat' rstep

theorem Action.gather (bs : List UserBuffer) (n : Nat) : Action (Socket.Message.gather bs n) := by
  unfold Socket.Message.gather
  repeat' first
    | with_reducible apply Action.discardR
    | with_reducible apply Action.peekAnswers
    | with_reducible apply Action.readBuffers
    | with_reducible apply Action.succeeds
    | rstep

theorem Action.networkEmit (id : SocketId) (out : Socket.NetworkOutput) :
    Action (Socket.Network.emit id out) := by
  unfold Socket.Network.emit; exact Action.modifyEvents (· ++ [.socketOutput id out])

theorem NoRestore.stopped (n : Nat) (e : Errno) : NoRestore (Socket.Stream.stopped n e) := by
  unfold Socket.Stream.stopped; intro _ _ h; cases h

theorem Yields.streamStopped (n : Nat) (e : Errno) : Yields (pure (Socket.Stream.stopped n e)) :=
  Yields.of_noRestore (NoRestore.stopped n e)

theorem Yields.streamBrokenPipe (comp : Nat) (flags : BitVec 32) :
    Yields (Socket.Stream.brokenPipe comp flags) := by
  unfold Socket.Stream.brokenPipe
  repeat' first
    | with_reducible apply Yields.streamStopped
    | ((with_reducible refine Yields.bind_yields (Yields.tkillSend _ _ _ _) fun o hnr => ?_);
       cases o <;> first | exact Yields.streamStopped _ _ | exact Yields.ret _ | exact Yields.of_noRestore hnr)
    | with_reducible exact Action.current
    | with_reducible exact Action.task
    | ryield

private theorem Action.vsockHeld (file : OpenFileId) :
    Action ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  repeat' first | with_reducible apply Action.heldSocket | rstep

private theorem Action.vsockSetState (id : SocketId) (st : Socket.VsockState) :
    Action ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.setState))))
  repeat' rstep

private theorem Yields.vsockWaitFor (it : SocketTransfer) (w : VsockWait) :
    Yields ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply Yields.streamStopped | with_reducible exact Action.task | ryield

private theorem Yields.vsockAwait (file : OpenFileId) :
    Yields ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.awaitConnection) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' first | with_reducible exact Action.task | ryield

theorem Yields.vsockResumeConnect (file : OpenFileId) (intr : Bool) :
    Yields (Socket.Vsock.resumeConnect file intr) := by
  unfold Socket.Vsock.resumeConnect
  repeat' first
    | with_reducible apply Action.vsockHeld
    | with_reducible apply Action.vsockSetState
    | with_reducible exact Action.task
    | ryield

theorem Yields.vsockConnect (file : OpenFileId) (id : SocketId) (sock : LinuxUser.Socket)
    (st : Socket.VsockState) (bytes : List UInt8) (nb : Bool) :
    Yields (Socket.Vsock.connect file id sock st bytes nb) := by
  unfold Socket.Vsock.connect
  repeat' first
    | with_reducible apply Yields.vsockAwait
    | with_reducible apply Action.errorsOrGap
    | with_reducible apply Action.vsockSetState
    | with_reducible apply Action.networkEmit
    | ryield

theorem Yields.vsockSend (iter : SocketTransfer) : Yields (Socket.Vsock.send iter) := by
  unfold Socket.Vsock.send
  repeat' first
    | ((with_reducible apply Yields.forIn_range_opt);
       · intro _ _ _ _
         repeat' first
           | peel_jp
           | use_jp
           | with_reducible apply KeepsStep.yield_none
           | with_reducible apply KeepsStep.done_none
           | with_reducible apply KeepsStep.done_some (NoRestore.stopped _ _)
           | with_reducible apply KeepsStep.done_returns
           | with_reducible apply KeepsStep.stop
           | with_reducible apply KeepsStep.branch
           | with_reducible refine KeepsStep.bind ?_ (fun _ => ?_)
           | with_reducible apply Action.errors
           | with_reducible apply Action.gather
           | with_reducible apply Action.networkEmit
           | with_reducible apply Action.vsockSetState
           | rstep
       · intro o b hnr
         repeat' peel_jp
         cases o with
         | some v => exact Yields.of_noRestore (hnr v rfl)
         | none =>
           repeat' first
             | with_reducible apply Yields.vsockWaitFor
             | ryield)
    | with_reducible apply Yields.streamBrokenPipe
    | with_reducible apply Yields.vsockWaitFor
    | with_reducible apply Action.vsockHeld
    | ryield

theorem Yields.vsockReceive (iter : SocketTransfer) (resuming : Bool := false) :
    Yields (Socket.Vsock.receive iter resuming) := by
  unfold Socket.Vsock.receive
  repeat' first
    | with_reducible apply Yields.vsockWaitFor
    | with_reducible apply Action.vsockHeld
    | with_reducible apply Action.vsockSetState
    | with_reducible exact Action.readCount
    | with_reducible apply Action.scatterWithCount
    | ryield

theorem Yields.vsockResumeTransfer (iter : SocketTransfer) (sending intr : Bool) :
    Yields (Socket.Vsock.resumeTransfer iter sending intr) := by
  unfold Socket.Vsock.resumeTransfer
  repeat' first
    | with_reducible apply Yields.vsockSend
    | with_reducible apply Yields.vsockReceive
    | with_reducible apply Yields.streamStopped
    | with_reducible apply Action.vsockHeld
    | with_reducible exact Action.task
    | ryield

theorem Yields.connectExecute (args : Socket.Connect.Arguments) : Yields (Socket.Connect.execute args) := by
  have hsf (f) : Action (Socket.socketFromFile f) := by unfold Socket.socketFromFile; repeat' rstep
  unfold Socket.Connect.execute
  repeat' first
    | with_reducible apply Yields.vsockConnect
    | with_reducible apply Action.openDescription32
    | with_reducible apply Action.readBytes
    | with_reducible apply Action.errors
    | with_reducible apply hsf
    | ryield

theorem Yields.transferSend (iter : SocketTransfer) (addressed : Bool := false) :
    Yields (Socket.Transfer.send iter addressed) := by
  unfold Socket.Transfer.send
  repeat' first
    | with_reducible apply Yields.vsockSend
    | with_reducible apply Action.heldSocket
    | ryield

theorem Yields.transferReceive (iter : SocketTransfer) (addressed : Bool := false) :
    Yields (Socket.Transfer.receive iter addressed) := by
  unfold Socket.Transfer.receive
  repeat' first
    | with_reducible apply Yields.vsockReceive
    | with_reducible apply Action.heldSocket
    | ryield

theorem Yields.transferVector (file : OpenFileId) (flags : BitVec 32) (addr : BitVec 64)
    (count : BitVec 32) (write : Bool) : Yields (Socket.Transfer.vector file flags addr count write) := by
  unfold Socket.Transfer.vector
  repeat' first
    | with_reducible apply Yields.transferSend
    | with_reducible apply Yields.transferReceive
    | with_reducible apply Action.importUserIovecs
    | ryield

/-! ## Master `Syscalls.resume` and `Engine.step (.resume ..)` theorem -/

private theorem Action.waitOperations_all (tid : Tid) (task : Task) (entry : SyscallEntry) (wait : Wait) :
    let ops := Syscalls.waitOperations tid task entry wait
    (match ops.resume with
     | .signalOnly body => Action body
     | .asCurrent body => Action body
     | .inPlace body => Action body) ∧
    (∀ body, ops.interrupt = some body → Action body) := by
  cases wait with
  | futex w =>
    exact ⟨Action.futexResume tid task entry w, fun _ h => by cases h; exact Action.ret _⟩
  | eventfdRead f b =>
    exact ⟨fun ran => (Yields.eventfdResumeRead f b ran).1,
      fun _ h => by cases h; exact fun ran => (Yields.eventfdInterrupt f _ ran).1⟩
  | eventfdWrite f v =>
    exact ⟨fun ran => (Yields.eventfdResumeWrite f v ran).1,
      fun _ h => by cases h; exact fun ran => (Yields.eventfdInterrupt f _ ran).1⟩
  | timerfdRead f b =>
    exact ⟨fun ran => (Yields.timerfdResumeRead f b ran).1,
      fun _ h => by cases h; exact fun ran => (Yields.timerfdInterrupt f ran).1⟩
  | pipeRead f b c =>
    exact ⟨fun ran => (Yields.pipeResumeRead f _ c ran).1,
      fun _ h => by cases h; exact fun ran => (Yields.pipeInterruptRead f ran).1⟩
  | pipeWrite f b c w =>
    exact ⟨fun ran => (Yields.pipeResumeWrite f _ c w ran).1,
      fun _ h => by cases h; exact fun ran => (Yields.pipeInterruptWrite f w ran).1⟩
  | pipeReadv f bs c =>
    exact ⟨fun ran => (Yields.pipeResumeRead f bs c ran).1,
      fun _ h => by cases h; exact fun ran => (Yields.pipeInterruptRead f ran).1⟩
  | pipeWritev f bs c w =>
    exact ⟨fun ran => (Yields.pipeResumeWrite f bs c w ran).1,
      fun _ h => by cases h; exact fun ran => (Yields.pipeInterruptWrite f w ran).1⟩
  | poll w =>
    exact ⟨fun ran => (Yields.pollResume w ran).1,
      fun _ h => by cases h; exact fun ran => (Yields.pollInterrupt w ran).1⟩
  | epoll w =>
    exact ⟨fun ran => (Yields.epollResume w ran).1,
      fun _ h => by cases h; exact fun ran => (Yields.epollInterrupt w ran).1⟩
  | child tgt st usg =>
    exact ⟨fun ran => (Yields.wait4Resume tgt st usg ran).1,
      fun _ h => by cases h; exact Action.ret _⟩
  | pause =>
    exact ⟨Action.ret _, fun _ h => by cases h⟩
  | sleep sl =>
    exact ⟨fun ran => (Yields.nanosleepResume sl ran).1,
      fun _ h => by cases h; exact fun ran => (Yields.nanosleepInterrupt sl ran).1⟩
  | mremap a ol nl fl na =>
    exact ⟨fun ran => (Yields.mremapResume _ ran).1, fun _ h => by cases h⟩
  | driver dw =>
    cases dw with
    | kvmRun id => exact ⟨Action.kvmResume tid task entry id, fun _ h => by cases h⟩
  | socket sw =>
    cases sw with
    | vsock vw =>
      cases vw with
      | connect f =>
        exact ⟨fun ran => (Yields.vsockResumeConnect f false ran).1,
          fun _ h => by cases h; exact fun ran => (Yields.vsockResumeConnect f true ran).1⟩
      | send it =>
        exact ⟨fun ran => (Yields.vsockResumeTransfer it true false ran).1,
          fun _ h => by cases h; exact fun ran => (Yields.vsockResumeTransfer it true true ran).1⟩
      | receive it =>
        exact ⟨fun ran => (Yields.vsockResumeTransfer it false false ran).1,
          fun _ h => by cases h; exact fun ran => (Yields.vsockResumeTransfer it false true ran).1⟩

/-- The release tail of `resumeStep`: a fold of `releaseOpenFileChecked` from the selected kernel. -/
private theorem From.releasedFold {k c u : KernelData} {sel : Option Tid} {files : List OpenFileId}
    (fold : files.foldlM (fun current file => current.releaseOpenFileChecked file)
      { c with current := sel } = .ok u)
    (base : MetaKept k c) : From k (LinuxUser.Syscalls.setReleased u) :=
  From.setReleased (KernelData.releaseFold_rec (MetaKept k) (base.trans MetaKept.of_fields)
    (fun g file u h _ e => by subst e; exact h.trans (MetaKept.releaseOpenFilePure g file)) fold)

set_option maxHeartbeats 4000000 in
theorem Action.resumeStep (tid : Tid) : Action (Syscalls.resumeStep tid) := by
  apply From.action; intro k
  unfold Syscalls.resumeStep
  apply From.getContext; intro ctx saved
  dsimp +zetaHave only
  split
  · rename_i task _
    split
    · rename_i entry wait _
      obtain ⟨hres, hint⟩ := Action.waitOperations_all tid task entry wait
      apply From.branch
      · exact From.seq_stop _ _
      cases hi : (Syscalls.waitOperations tid task entry wait).interrupt <;>
        cases hr : (Syscalls.waitOperations tid task entry wait).resume <;>
        simp only [hr] at hres <;> simp only [hi, hr]
      all_goals
        repeat' ((try dsimp only) <;> first
          | with_reducible exact From.of_action hres
          | with_reducible refine From.seq (From.of_action hres) fun _ => ?_
          | with_reducible refine From.seq (From.of_action (hint _ hi)) fun _ => ?_
          | with_reducible refine From.seq (From.of_action (Action.readIfNextR _)) fun _ => ?_
          | with_reducible refine From.seq (From.of_action (Action.modifyCurrentTask _)) fun _ => ?_
          | with_reducible refine From.seq (From.of_action Action.task) fun _ => ?_
          | ((with_reducible refine From.seq (From.set ?hm) fun _ => ?_)
             case hm => exact saved.trans MetaKept.of_fields)
          | with_reducible refine From.seq (From.releasedFold ‹_› ‹_›) fun _ => ?_
          | with_reducible apply From.seq_pure
          | with_reducible apply From.seq_stop
          | with_reducible exact From.of_action (Action.ret _)
          | with_reducible exact From.of_action (Action.stop _)
          | with_reducible refine From.getContext _ (fun _ _ => ?_)
          | rw [bind_assoc]
          | with_reducible apply From.branch
          | split)
    · exact From.of_action (Action.stop _)
  · exact From.of_action (Action.stop _)

theorem Action.resume (tid : Tid) : Action (Syscalls.resume tid) := by
  unfold Syscalls.resume Syscalls.withDriverReleaseOnCompletion
  apply Action.growing
  refine Action.bind Action.getContext fun ctx => ?_
  split
  · refine Action.bind (Action.resumeStep tid) fun v => ?_
    refine Action.bind Action.getContext fun ctx2 => ?_
    split
    · exact Action.bind (Action.driverRelease _) fun _ => Action.ret v
    · exact Action.ret v
  · exact Action.stop _

end MetaWalk

private theorem ite_reject_eq_next {b : Bool} {r : Step.Result} {u es}
    (h : (if b = true then Step.Result.reject else r) = .next u es) : r = .next u es := by
  cases b with
  | true => cases h
  | false => exact h

theorem MetaKept.resume {s u : KernelState} {tid answers es}
    (step : Engine.step P s (.resume tid answers) = .next u es) : MetaKept s.external u.external := by
  unfold Engine.step at step
  dsimp +zetaHave only at step
  by_cases hn : (s.external.current.isNone && s.external.notifyingChild.isSome) = true
  · simp [hn] at step
  · simp only [hn, Bool.false_eq_true, ite_false] at step
    have step := ite_reject_eq_next (ite_reject_eq_next step)
    cases hr : Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) with
    | error stop =>
      rw [hr] at step
      unfold Step.Result.ofStop at step
      cases stop <;> cases step
    | ok res =>
      rw [hr] at step
      unfold Rseq.guardTransition at step
      cases hc : Rseq.areasKept s.external res.kernel with
      | false => simp only [hc, Bool.false_eq_true, ite_false] at step; cases step
      | true =>
        simp only [hc, ite_true] at step
        cases step
        exact MetaWalk.Action.run (MetaWalk.Action.resume tid) hr

end ProvableZdr.Gate.Proof.Files
