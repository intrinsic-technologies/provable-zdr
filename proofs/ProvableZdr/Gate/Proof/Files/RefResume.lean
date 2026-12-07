import ProvableZdr.Gate.Proof.Files.RefEngine

/-! # Unconditional `RefKept` for `Syscalls.resume` and shared transfer/wait operations

Proves `RefKept` (identical `fileSystem.metadata` and preserved `defaultActions`) unconditionally
for the wait operations in `Syscalls.waitOperations` and
`Engine.step P s (.resume tid answers) = .next u es`. Also exports `RefWalk` lemmas for
`Pipe`, `Wait4`, `Time.Nanosleep`, `Tkill`, `SendSignal`, `Iovec`, and `Socket.*` so
`MetadataSyscalls.lean` reuses them directly. -/

namespace ProvableZdr.Gate.Proof.Files.Ref
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option quotPrecheck false

/-! ## Additional `KernelData` and `RefWalk` combinators -/

theorem RefKept.consumeEventfd (k : KernelData) (id : OpenFileId) :
    RefKept k (k.consumeEventfdCounter id).2 := by
  unfold KernelData.consumeEventfdCounter
  repeat' first | exact RefKept.refl _ | ref_frame | (dsimp only; exact RefKept.openInsert _ _ _) | split

theorem RefKept.raiseEventfd (k : KernelData) (id : OpenFileId) (f : OpenFile) (st : Eventfd.State) :
    RefKept k (k.raiseEventfdCounter id f st) := by
  unfold KernelData.raiseEventfdCounter KernelData.driverTakesEventfdWake KernelData.notifyReady
  dsimp +zetaHave only
  split
  · exact (RefKept.openInsert _ _ _).trans (RefKept.consumeEventfd _ id)
  · exact (RefKept.openInsert _ _ _).trans (RefKept.mapEpolls _ _)

namespace RefWalk

theorem Action.modifyEvents (f : List Event → List Event) :
    Action (modify fun ctx => { ctx with events := f ctx.events } : SysM Unit) := by
  rintro _ _ _ ⟨⟩; exact RefKept.refl _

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
  rintro _ _ _ ⟨⟩; exact ⟨RefKept.refl _, h⟩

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
    RefKept ctx.kernel last.kernel ∧
      match step with | .done p | .yield p => ∀ v, p.1 = some v → NoRestore v

theorem KeepsStep.yield_none {β : Type} (b : β) : KeepsStep (pure (.yield (none, b))) := by
  rintro _ _ _ ⟨⟩; exact ⟨RefKept.refl _, fun _ h => by cases h⟩

theorem KeepsStep.done_none {β : Type} (b : β) : KeepsStep (pure (.done (none, b))) := by
  rintro _ _ _ ⟨⟩; exact ⟨RefKept.refl _, fun _ h => by cases h⟩

theorem KeepsStep.done_some {β : Type} {o : Outcome} (h : NoRestore o) (b : β) :
    KeepsStep (pure (.done (some o, b))) := by
  rintro _ _ _ ⟨⟩; exact ⟨RefKept.refl _, fun _ hv => by cases hv; exact h⟩

theorem KeepsStep.done_returns {β : Type} (v : BitVec 64) (b : β) :
    KeepsStep (pure (.done (some (Outcome.returns v), b))) :=
  KeepsStep.done_some (fun _ _ h => by cases h) b

theorem KeepsStep.stop {β : Type} (err : Stop) :
    KeepsStep (throw err : SysM (ForInStep (Option Outcome × β))) := by
  rintro _ _ _ ⟨⟩

theorem KeepsStep.bind {α β : Type} {a : SysM α} (ha : Action a)
    {f : α → SysM (ForInStep (Option Outcome × β))} (hf : ∀ x, KeepsStep (f x)) :
    KeepsStep (a >>= f) := by
  intro ctx last step ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  obtain ⟨hm, hnr⟩ := hf x r2
  exact ⟨(ha r1).trans hm, hnr⟩

theorem KeepsStep.branch {β : Type} (c : Prop) [Decidable c]
    {y n : SysM (ForInStep (Option Outcome × β))} (hy : KeepsStep y) (hn : KeepsStep n) :
    KeepsStep (if c then y else n) := by
  split <;> assumption

theorem Action.forIn_opt_outcome {α β : Type} (xs : List α) (init : β)
    (f : α → Option Outcome × β → SysM (ForInStep (Option Outcome × β)))
    (hf : ∀ x o b, (∀ v, o = some v → NoRestore v) → KeepsStep (f x (o, b))) :
    ∀ {ctx last p}, (forIn xs (none, init) f).run ctx = .ok (p, last) →
      RefKept ctx.kernel last.kernel ∧ ∀ v, p.1 = some v → NoRestore v := by
  suffices ∀ (o : Option Outcome) (b : β), (∀ v, o = some v → NoRestore v) →
      ∀ {ctx last p}, (forIn xs (o, b) f).run ctx = .ok (p, last) →
        RefKept ctx.kernel last.kernel ∧ ∀ v, p.1 = some v → NoRestore v by
    intro ctx last p h
    exact this none init (fun _ h => by cases h) h
  induction xs with
  | nil => intro o b hnr ctx last p h; simp only [List.forIn_nil] at h; cases h; exact ⟨RefKept.refl _, hnr⟩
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

theorem Action.forIn_range_opt_outcome {β : Type} (r : Std.Legacy.Range) (init : β)
    (f : Nat → Option Outcome × β → SysM (ForInStep (Option Outcome × β)))
    (hf : ∀ x o b, (∀ v, o = some v → NoRestore v) → KeepsStep (f x (o, b))) :
    ∀ {ctx last p}, (forIn r (none, init) f).run ctx = .ok (p, last) →
      RefKept ctx.kernel last.kernel ∧ ∀ v, p.1 = some v → NoRestore v := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Action.forIn_opt_outcome _ init f hf

theorem Yields.forIn_range_opt {β : Type} (r : Std.Legacy.Range) (init : β)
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

macro "rref_step" : tactic => `(tactic| (try dsimp only) <;> first
  | peel_jp
  | use_jp
  | with_reducible exact RefWalk.Action.getContext
  | with_reducible exact RefWalk.Action.answer
  | with_reducible apply RefWalk.Action.ret
  | with_reducible apply RefWalk.Action.stop
  | with_reducible apply RefWalk.Action.bind_stop
  | with_reducible refine RefWalk.Action.bind ?_ (fun _ => ?_)
  | with_reducible apply RefWalk.Action.branch
  | ((with_reducible apply RefWalk.Action.modifyKernel); intro _; ref_frame)
  | split)

macro "rref_yield" : tactic => `(tactic| (try dsimp only) <;> first
  | peel_jp
  | use_jp
  | with_reducible apply RefWalk.Yields.block
  | with_reducible apply RefWalk.Yields.ret
  | with_reducible apply RefWalk.Yields.stop
  | with_reducible apply RefWalk.Yields.bind_stop
  | with_reducible apply RefWalk.Yields.blocked
  | with_reducible apply RefWalk.Yields.exits
  | with_reducible apply RefWalk.Yields.branch
  | with_reducible refine RefWalk.Yields.bind ?_ (fun _ => ?_)
  | rref_step)

theorem Action.descriptorContext? (k : KernelData) (t : FileTable) (fd : DescriptorNumber) :
    Action (Files.descriptorContext? k t fd) := by
  unfold Files.descriptorContext?; repeat' rref_step

theorem Action.openDescription32 (fd : BitVec 32) : Action (Files.openDescription? fd) := by
  unfold Files.openDescription?
  repeat' first | with_reducible exact Action.table | with_reducible apply Action.descriptorContext? | rref_step

theorem Action.resourceLimit (res : Nat) : Action (Files.resourceLimit res) := by
  unfold Files.resourceLimit
  repeat' first | with_reducible exact Action.process | with_reducible apply Action.require | rref_step

theorem Action.descriptorReservation (t : FileTable) (lim : Nat) (ceil : Option Nat) (minFd : Nat) :
    Action (Files.DescriptorReservationChoice.read t lim ceil minFd) := by
  unfold Files.DescriptorReservationChoice.read; repeat' rref_step

/-! ## Time & Iovec helpers -/

theorem Action.readTimeSpec (addr : BitVec 64) : Action (readUserTimeSpec addr) := by
  unfold readUserTimeSpec
  repeat' first | with_reducible apply Action.readBytes | ref_step

theorem Action.readAtOrAfter (d : Deadline) : Action (Time.readAtOrAfter d) := by
  unfold Time.readAtOrAfter
  repeat' first | with_reducible apply Action.readTime | ref_step

theorem Action.deadlineIn (c : Clock) (dur : Int) : Action (Time.deadlineIn c dur) := by
  unfold Time.deadlineIn
  repeat' first | with_reducible apply Action.readTime | ref_step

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
  unfold LinuxUser.Syscalls.peekAnswers; repeat' rref_step

theorem Action.readCount : Action LinuxUser.Syscalls.readCount := by
  unfold LinuxUser.Syscalls.readCount; repeat' rref_step

private theorem Action.peekErrorR : Action LinuxUser.Syscalls.peekError? := by
  unfold LinuxUser.Syscalls.peekError? LinuxUser.Syscalls.peekAnswer?; repeat' rref_step

private theorem Action.timerfdReadChoice (n : Nat) : Action (Timerfd.ReadChoice.ofCount n) := by
  unfold Timerfd.ReadChoice.ofCount; repeat' rref_step

private theorem Action.dumpChoice : Action Wait4.DumpChoice.read := by
  unfold Wait4.DumpChoice.read; repeat' rref_step

private theorem Action.queueAllocation : Action SendSignal.QueueAllocation.read := by
  unfold SendSignal.QueueAllocation.read
  repeat' first | with_reducible apply Action.succeeds | rref_step

private theorem Action.pipeWriteChoice (n : Nat) : Action (LinuxUser.Syscalls.Pipe.WriteChoice.read n) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  try unfold discard
  repeat' first
    | with_reducible apply Action.peekAnswers
    | with_reducible apply Action.mapConst () Action.answer
    | rref_step

theorem Action.copyIovecs (vec count : Nat) : Action (Files.copyIovecs vec count) := by
  have hloop (rem : Nat) (acc : List Files.Iovec) :
      Action (Files.copyIovecs.loop vec rem acc) := by
    induction rem generalizing acc with
    | zero => exact Action.ret _
    | succ rem ih =>
      unfold Files.copyIovecs.loop
      repeat' (first | with_reducible apply Action.readBytes | with_reducible apply ih | with_reducible apply Action.access | with_reducible exact Action.space | ref_step)
  unfold Files.copyIovecs
  repeat' first | with_reducible apply hloop | ref_step

theorem Action.importUserIovecs (addr : BitVec 64) (count : Nat) :
    Action (Files.importUserIovecs addr count) := by
  unfold Files.importUserIovecs Files.IovecAllocationChoice.read
  repeat' first | with_reducible apply Action.copyIovecs | with_reducible exact Action.peekErrorR | ref_step

theorem Action.readBuffers (bs : List UserBuffer) (count : Nat) (fault : Option Nat := none) :
    Action (Files.readBuffers bs count fault) := by
  unfold Files.readBuffers
  try dsimp +zetaHave only
  refine Action.bind (Action.forIn_list bs _ _ fun b st => ?_) fun _ => by repeat' rref_step
  try dsimp +zetaHave only
  repeat' first | with_reducible apply Action.access | with_reducible exact Action.space | rref_step

theorem Action.errorsOrGap (es us : List Errno) (gap : String) :
    Action (readErrorAnswerOrGap? es us gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft; repeat' rref_step

private theorem Action.discardR {α : Type} {op : SysM α} (h : Action op) : Action (discard op) :=
  Action.mapConst () h

theorem Action.scatterWithCount (bs : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Action (Files.scatterWithCount bs bytes count) := by
  unfold Files.scatterWithCount
  try dsimp +zetaHave only
  refine Action.bind (Action.forIn_list bs _ _ fun b st => ?_) fun _ => by repeat' rref_step
  try dsimp +zetaHave only
  repeat' first | with_reducible apply Action.writeEnd | rref_step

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
        have hmp := RefKept.modifyProcess ctx.kernel recv.process
          (fun p => { p with sharedPending := p.sharedPending.filter fun i => i.number != Signal.SIGCONT })
          (fun _ => rfl)
        exact (saved.trans hmp).trans RefKept.of_fields
  have hact (p) : Action (SendSignal.action p sig) := by unfold SendSignal.action; repeat' rref_step
  have hign (k pid blk act) : Action (SendSignal.ignored k pid blk act sig) := by
    unfold SendSignal.ignored
    repeat' first | with_reducible apply Action.require | rref_step
  have hq (s sp t u) : Action (SendSignal.queueEntry s sp t u sig code) := by
    unfold SendSignal.queueEntry
    repeat' first | with_reducible apply Action.succeeds | with_reducible exact Action.queueAllocation | rref_step
  unfold SendSignal.prepare
  repeat' first
    | with_reducible exact Action.task
    | with_reducible exact Action.process
    | with_reducible exact hdisc
    | with_reducible apply hact
    | with_reducible apply hign
    | with_reducible apply hq
    | rref_step

theorem Action.sendSignalQueue (target : Tid) (info : Signal.Info) :
    Action (SendSignal.queue target info) :=
  Action.modifyKernel _ (fun _ => RefKept.of_fields)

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

theorem Yields.eventfdRead (file : OpenFileId) (opened : OpenFile) (state : Eventfd.State)
    (buf count : BitVec 64) : Yields (Eventfd.read file opened state buf count) := by
  unfold Eventfd.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.readCounter))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.setCounter))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.copyResult))))
  repeat' first
    | with_reducible apply Action.writeBytes
    | rref_yield

theorem Yields.eventfdWrite (file : OpenFileId) (opened : OpenFile) (state : Eventfd.State)
    (buf count : BitVec 64) : Yields (Eventfd.write file opened state buf count) := by
  unfold Eventfd.write
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Eventfd `LinuxUser.Syscalls.Eventfd.writeCounter))))
  repeat' first
    | with_reducible apply Action.read64
    | ((with_reducible apply Action.modifyKernel); intro k; exact RefKept.raiseEventfd k _ _ _)
    | rref_yield

theorem Action.timerfdSetState (file : OpenFileId) (st : Timerfd.State) :
    Action ((privconst% LinuxUser.Syscalls.Timerfd LinuxUser.Syscalls.Timerfd.setState) file st) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.setState))))
  rintro _ _ _ ⟨⟩; ref_frame

theorem Yields.timerfdRead (file : OpenFileId) (opened : OpenFile) (state : Timerfd.State)
    (buf count : BitVec 64) : Yields (Timerfd.read file opened state buf count) := by
  have hfwd (st d) : Action ((privconst% LinuxUser.Syscalls.Timerfd LinuxUser.Syscalls.Timerfd.forward) st d) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Timerfd `LinuxUser.Syscalls.Timerfd.forward))))
    repeat' first | with_reducible apply Action.readAtOrAfter | rref_step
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
    | rref_yield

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
    unfold Pipe.ReadChoice.ofCount; repeat' ref_step
  repeat' first
    | with_reducible apply Yields.block
    | with_reducible apply Yields.ret
    | with_reducible apply Yields.stop
    | with_reducible refine Yields.bind ?_ (fun _ => ?_)
    | with_reducible exact Action.readCount
    | with_reducible apply Action.discardR
    | with_reducible apply hof
    | with_reducible apply Action.scatterWithCount
    | with_reducible apply Action.modifyKernel _ (fun _ => RefKept.of_fields)
    | with_reducible apply Action.modifyKernel _ (fun k => (RefKept.notifyPipe k _ _).1)
    | with_reducible apply Action.modifyKernel _ (fun k => (RefKept.notifyPipe k _ _).2)
    | ref_step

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
    | ref_step

theorem Action.pipeNotifyAfterWrite (id : PipeId) (first : Bool) :
    Action ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyReaders))
    $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyWriters))))
  repeat' first
    | with_reducible apply Action.modifyKernel _ (fun k => (RefKept.notifyPipe k _ _).1)
    | with_reducible apply Action.modifyKernel _ (fun k => (RefKept.notifyPipe k _ _).2)
    | ref_step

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
         | rref_yield)
    | with_reducible apply Action.pipeNotifyAfterWrite
    | with_reducible apply Action.mapConst () Action.answer
    | ((with_reducible apply Action.forIn_list); intro _ _;
       repeat' first | with_reducible apply Action.readBuffers | rref_step)
    | ((with_reducible apply Action.modifyKernel); intro k; exact (RefKept.notifyPipe k _ _).1)
    | with_reducible exact Action.current
    | with_reducible exact Action.task
    | rref_yield

theorem Yields.pipeWrite (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) :
    Yields (Pipe.write file opened id buf count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply Yields.pipeWritePass | rref_yield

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
        | rref_yield

theorem Yields.wait4DoWait (target : WaitTarget) (addr usage : BitVec 64) (nohang : Bool) :
    Yields ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
  have hru : Action LinuxUser.Syscalls.Wait4.UsageChoice.read := by
    unfold LinuxUser.Syscalls.Wait4.UsageChoice.read
    repeat' rref_step
  have hsw (cd st) : Action ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) cd st) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.statusWord))))
    cases st <;> repeat' first | with_reducible exact Action.dumpChoice | rref_step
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
    · have hmp := RefKept.modifyProcess (ctx.kernel.reapProcess p.1) caller.process
        (fun parent => { parent with reapedUsage := parent.reapedUsage.add (p.2.1.reapedUsage.add own) })
        (fun _ => rfl)
      with_reducible apply Ends.seq
      · exact From.set ((saved.trans (RefKept.reapProcess ctx.kernel p.1)).trans hmp)
      · intro _
        refine Ends.of_yields ?_
        repeat' first
          | with_reducible apply hsw
          | with_reducible apply Action.write32
          | with_reducible apply Action.writeBytes
          | rref_yield
    · apply Ends.branch
      · with_reducible apply Ends.seq
        · exact From.of_action (Action.stop _)
        · intro _; use_jp
      · use_jp

theorem Yields.wait4Execute (raw : RawArguments) : Yields (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' first
    | with_reducible apply Yields.wait4DoWait
    | rref_yield

theorem Yields.nanosleepExecute (args : Time.Nanosleep.Arguments) :
    Yields (Time.Nanosleep.execute args) := by
  have htc (id abs) : Action ((privconst% LinuxUser.Syscalls.Time.Nanosleep LinuxUser.Syscalls.Time.Nanosleep.timerClock) id abs) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
    repeat' rref_step
  unfold Time.Nanosleep.execute
  repeat' first
    | with_reducible apply htc
    | with_reducible apply Action.readTimeSpec
    | with_reducible apply Action.modifyCurrentTask
    | with_reducible apply Action.deadlineIn
    | with_reducible exact Action.task
    | rref_yield

/-! ## Socket helpers, transfer and connect (AF_VSOCK, the only family in the model) -/

theorem Action.heldSocket (file : OpenFileId) : Action (Socket.heldSocket file) := by
  unfold Socket.heldSocket; repeat' rref_step

theorem Action.gather (bs : List UserBuffer) (n : Nat) : Action (Socket.Message.gather bs n) := by
  unfold Socket.Message.gather
  repeat' first
    | with_reducible apply Action.discardR
    | with_reducible apply Action.peekAnswers
    | with_reducible apply Action.readBuffers
    | with_reducible apply Action.succeeds
    | rref_step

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
    | rref_yield

private theorem Action.vsockHeld (file : OpenFileId) :
    Action ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  repeat' first | with_reducible apply Action.heldSocket | rref_step

private theorem Action.vsockSetState (id : SocketId) (st : Socket.VsockState) :
    Action ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.setState))))
  repeat' rref_step

private theorem Yields.vsockWaitFor (it : SocketTransfer) (w : VsockWait) :
    Yields ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' first | with_reducible apply Yields.streamStopped | with_reducible exact Action.task | rref_yield

private theorem Yields.vsockAwait (file : OpenFileId) :
    Yields ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.awaitConnection) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' first | with_reducible exact Action.task | rref_yield

theorem Yields.vsockConnect (file : OpenFileId) (id : SocketId) (sock : LinuxUser.Socket)
    (st : Socket.VsockState) (bytes : List UInt8) (nb : Bool) :
    Yields (Socket.Vsock.connect file id sock st bytes nb) := by
  unfold Socket.Vsock.connect
  repeat' first
    | with_reducible apply Yields.vsockAwait
    | with_reducible apply Action.errorsOrGap
    | with_reducible apply Action.vsockSetState
    | with_reducible apply Action.networkEmit
    | rref_yield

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
           | rref_step
       · intro o b hnr
         repeat' peel_jp
         cases o with
         | some v => exact Yields.of_noRestore (hnr v rfl)
         | none =>
           repeat' first
             | with_reducible apply Yields.vsockWaitFor
             | rref_yield)
    | with_reducible apply Yields.streamBrokenPipe
    | with_reducible apply Yields.vsockWaitFor
    | with_reducible apply Action.vsockHeld
    | rref_yield

theorem Yields.vsockReceive (iter : SocketTransfer) (resuming : Bool := false) :
    Yields (Socket.Vsock.receive iter resuming) := by
  unfold Socket.Vsock.receive
  repeat' first
    | with_reducible apply Yields.vsockWaitFor
    | with_reducible apply Action.vsockHeld
    | with_reducible apply Action.vsockSetState
    | with_reducible exact Action.readCount
    | with_reducible apply Action.scatterWithCount
    | rref_yield

theorem Yields.connectExecute (args : Socket.Connect.Arguments) : Yields (Socket.Connect.execute args) := by
  have hsf (f) : Action (Socket.socketFromFile f) := by unfold Socket.socketFromFile; repeat' rref_step
  unfold Socket.Connect.execute
  repeat' first
    | with_reducible apply Yields.vsockConnect
    | with_reducible apply Action.openDescription32
    | with_reducible apply Action.readBytes
    | with_reducible apply Action.errors
    | with_reducible apply hsf
    | rref_yield

theorem Yields.transferSend (iter : SocketTransfer) (addressed : Bool := false) :
    Yields (Socket.Transfer.send iter addressed) := by
  unfold Socket.Transfer.send
  repeat' first
    | with_reducible apply Yields.vsockSend
    | with_reducible apply Action.heldSocket
    | rref_yield

theorem Yields.transferReceive (iter : SocketTransfer) (addressed : Bool := false) :
    Yields (Socket.Transfer.receive iter addressed) := by
  unfold Socket.Transfer.receive
  repeat' first
    | with_reducible apply Yields.vsockReceive
    | with_reducible apply Action.heldSocket
    | rref_yield

theorem Yields.transferVector (file : OpenFileId) (flags : BitVec 32) (addr : BitVec 64)
    (count : BitVec 32) (write : Bool) : Yields (Socket.Transfer.vector file flags addr count write) := by
  unfold Socket.Transfer.vector
  repeat' first
    | with_reducible apply Yields.transferSend
    | with_reducible apply Yields.transferReceive
    | with_reducible apply Action.importUserIovecs
    | rref_yield

/-! ## Master `Syscalls.resume` and `Engine.step (.resume ..)` theorem -/

end RefWalk

end ProvableZdr.Gate.Proof.Files.Ref
