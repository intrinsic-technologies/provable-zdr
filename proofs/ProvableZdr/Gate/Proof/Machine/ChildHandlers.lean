import ProvableZdr.Gate.Proof.Machine.ChildWalk
import ProvableZdr.Gate.Proof.Files.Connect
import ProvableZdr.Gate.LinuxLemmas.Syscall

/-! # Handler leaves of the child reply cases

One theorem per syscall number: a successful `Syscalls.execute` leaves `Handled` and an outcome
that is not a signal-frame restore. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace Walk

/-- An update of the current task's fields other than its phase, process, address space and
descriptor table. -/
theorem modify_fields (f : Task → Task) (space : ∀ t, (f t).space = t.space)
    (table : ∀ t, (f t).fileTable = t.fileTable) (group : ∀ t, (f t).process = t.process)
    (phase : ∀ t, (f t).phase = t.phase)
    (rseq : ∀ t, t.rseq = none → (f t).rseq = none := by exact fun _ none => none)
    (filters : ∀ t, (f t).seccompFilters = t.seccompFilters := by exact fun _ => rfl)
    (fault : ∀ t, (f t).signalFault = t.signalFault := by exact fun _ => rfl) :
    Action (modifyCurrentTask f) :=
  modify_current f space table group (fun t _ pending => phase t ▸ pending)
    (fun t _ waiting => .inl (phase t ▸ waiting)) rseq
    (fun t => by rw [phase t]; exact Coverage.PhaseKept.refl _) filters (fun t h => phase t ▸ h) fault

/-- A process update that keeps the signal actions. -/
theorem _root_.ProvableZdr.Gate.Proof.Handled.modifyProcess (k : KernelData) (pid : ProcessId)
    (f : Process → Process) (actions : ∀ p, (f p).signalActions = p.signalActions) :
    Handled k (k.modifyProcess pid f) := by
  refine ⟨(ChildKept.modifyProcess k pid f).replied, fun ready => ⟨ready.root, ready.init, ?_⟩,
    fun _ => Coverage.Kept.modifyProcess k pid f, .same rfl⟩
  intro id p got sig
  simp only [KernelData.process?, KernelData.modifyProcess, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify] at got
  split at got
  · obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
    have prior := ready.actions pid old
      (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using was) sig
    simpa only [Process.action, actions old] using prior
  · exact ready.actions id p
      (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

theorem access (a : AddressSpace.Access) (addr count : Nat) :
    Action (checkUserAccess a addr count) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible apply succeeds
    | (rintro _ _ _ ⟨⟩; exact .refl _)
    | walk_step

theorem fault (count reachable : Nat) : Action (checkShortCopyFault count reachable) := by
  unfold checkShortCopyFault
  repeat' walk_step

/-- One structural step of a walk carried from an earlier kernel. -/
macro "from_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Walk.From.of_action Walk.space
  | with_reducible exact Walk.From.of_action Walk.process
  | with_reducible exact Walk.From.of_action Walk.task
  | with_reducible exact Walk.From.of_action Walk.current
  | with_reducible exact Walk.From.of_action Walk.answer
  | with_reducible apply Walk.From.of_action (Walk.ret _)
  | with_reducible apply Walk.From.of_action (Walk.stop _)
  | with_reducible apply Walk.From.of_action (Walk.access ..)
  | with_reducible apply Walk.From.of_action (Walk.fault ..)
  | with_reducible apply Walk.From.of_action (Walk.succeeds _)
  | with_reducible apply Walk.From.of_action (Walk.required ..)
  | with_reducible refine Walk.From.getContext _ (fun _ saved => ?_)
  | with_reducible apply Walk.From.branch
  | with_reducible refine Walk.From.seq ?_ (fun _ => ?_)
  | split)

theorem time (clock : Clock) : Action (Time.readTime clock) := by
  have set (ts : TimeState) : Action (setTime ts) :=
    update (fun k => {k with time := ts}) (fun _ => .of_quiet Quiet.same)
  unfold Time.readTime
  repeat' first
    | with_reducible apply set
    | walk_step

/-- The copy primitive of lean-x86: a prefix of `count` bytes, ending in how the copy
stopped. -/
theorem copy_end (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Action (writeUserBytesEnd addr bytes count full) := by
  apply From.action
  intro k
  unfold writeUserBytesEnd
  repeat' first
    | (apply From.set; exact Handled.trans (by assumption) (.of_quiet (Quiet.copy (by assumption))))
    | from_step

theorem copy_count (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Action (writeUserBytesWithCount addr bytes count full) := by
  unfold writeUserBytesWithCount
  repeat' first | with_reducible apply copy_end | walk_step

theorem write (addr : BitVec 64) (bytes : List UInt8) (full : Bool) :
    Action (writeUserBytes addr bytes full) := by
  unfold writeUserBytes
  repeat' first | with_reducible apply copy_count | walk_step

theorem readBytes (addr : BitVec 64) (count : Nat) : Action (readUserBytes addr count) := by
  unfold readUserBytes
  repeat' first
    | with_reducible apply access
    | with_reducible apply succeeds
    | with_reducible exact space
    | walk_step

theorem _root_.ProvableZdr.Gate.Proof.Quiet.failedStore (k : KernelData) (addr n : Nat) :
    Quiet k (k.failedStore addr n) := by
  unfold KernelData.failedStore
  split <;> try exact .refl _
  split <;> try exact .refl _
  dsimp only
  split <;> try exact .refl _
  apply List.foldlRecOn (motive := Quiet k) _ _ (.refl _)
  exact fun state prev page _ => prev.trans (Quiet.cow_page state _ page)

theorem _root_.ProvableZdr.Gate.Proof.Quiet.copy_if {k next : KernelData} {c : Prop} [Decidable c]
    {addr bytes} (ok : (if c then k.copyToUser addr bytes else none) = some next) : Quiet k next := by
  split at ok
  · exact Quiet.copy ok
  · cases ok

theorem failStore (addr : BitVec 64) (count : Nat) : Action (failStore addr count) :=
  update _ (fun k => .of_quiet (Quiet.failedStore k _ _))

theorem writeScalar (count : Nat) (addr : BitVec 64) (value : BitVec (8 * count)) :
    Action ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) count addr value) := by
  apply From.action
  intro k
  rw [ProvableZdr.Gate.LinuxLemmas.writeUserScalar_def]
  repeat' first
    | (apply From.set
       exact Handled.trans (by assumption) (.of_quiet (Quiet.copy_if (by assumption))))
    | with_reducible apply From.of_action (failStore ..)
    | from_step

theorem write32 (addr : BitVec 64) (value : BitVec 32) : Action (writeUser32 addr value) :=
  writeScalar 4 addr value

/-- The first return of a cloned thread stores its TID. -/
theorem cloneStart (address : BitVec 64) : Action (Clone.start address) := by
  unfold Clone.start
  apply growing
  repeat' first
    | with_reducible exact current
    | with_reducible apply write32
    | walk_step

/-- A value-returning body run outside the catalog (`Syscalls.run`). -/
theorem run_action {k : KernelData} {answers cpu result} {body : SysM (BitVec 64)}
    (action : Action body) (done : Syscalls.run k answers body cpu = .ok result) :
    Handled k result.kernel := by
  unfold Syscalls.run runOutcome at done
  cases eq : (Outcome.returns <$> body).run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have kernel : result.kernel = ctx.kernel := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; rfl
    rw [kernel]
    rw [StateT.run_map] at eq
    cases inner : body.run { kernel := k, answers := answers, cpu := cpu } with
    | error stop => rw [inner] at eq; cases eq
    | ok pair =>
      obtain ⟨v, mid⟩ := pair
      rw [inner] at eq
      cases eq
      exact action inner

/-- Reading several answers changes no kernel state (`readAnswers`). -/
private theorem readAnswersKept (count : Nat) : Action (readAnswers count) := by
  intro ctx last value ran
  unfold readAnswers at ran
  obtain ⟨c, mid, left, right⟩ := run_bind_ok ran
  cases left
  dsimp only at right
  split at right
  · first
      | cases right
      | (obtain ⟨_, _, bad, _⟩ := run_bind_ok right; cases bad)
  · first
      | (cases right; exact .refl _)
      | (obtain ⟨_, _, setRun, right⟩ := run_bind_ok right
         obtain ⟨_, _, setRun', right⟩ := run_bind_ok right
         cases setRun; cases setRun'; cases right; exact .refl _)

/-- A `List.mapM` whose every step keeps the relation keeps it. -/
private theorem mapMKept {α β : Type} {f : α → SysM β} (body : ∀ a, Action (f a)) :
    ∀ xs : List α, Action (xs.mapM f)
  | [] => by rw [List.mapM_nil]; exact ret _
  | a :: xs => by
    rw [List.mapM_cons]
    exact bind (body a) fun _ => bind (mapMKept body xs) fun _ => ret _

private theorem discardKept : Action (discard readAnswer) := by
  rintro ⟨k, answers, events, failed, cpu⟩ last v ran
  cases answers <;> cases ran; exact .refl _

private theorem peekKept : Action peekError? := by
  unfold peekError? peekAnswer?; repeat' walk_step

/-- An optional leading error answer, taken or left unread. -/
private theorem leadingKept (takes : Errno → Prop) [DecidablePred takes] (strict : Bool) :
    Action (readLeadingError? takes strict) := by
  unfold readLeadingError? peekError? peekAnswer?
  repeat' first | with_reducible exact discardKept | walk_step

end Walk

namespace Handlers
open Walk

/-- `pause` (34): the caller blocks until a signal. -/
theorem pause {k raw answers cpu r} (ran : Syscalls.execute k 34 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := fun _ => Pause.execute) rfl (Yields.blocking .pause) ran

/-- A credential update keeps every other task field. -/
private theorem credentials (f : Task → Credentials) :
    Action (modifyCurrentTask fun t => {t with credentials := f t}) := by
  exact modify_fields (fun t => {t with credentials := f t})
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private theorem setresid (kind : Setresid.Kind) (raw : RawArguments) :
    Action (Setresid.execute kind raw) := by
  unfold Setresid.execute
  cases kind <;> dsimp only <;> repeat' first
    | with_reducible exact task
    | with_reducible exact process
    | with_reducible exact current
    | with_reducible exact errors _
    | with_reducible exact peekKept
    | with_reducible apply required
    | with_reducible apply credentials
    | walk_step

/-- `setresuid` (117). -/
theorem setresuid {k raw answers cpu r} (ran : Syscalls.execute k 117 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun raw => Setresid.execute .user raw) rfl
    (Yields.returning (setresid _ _)) ran

/-- `setresgid` (119). -/
theorem setresgid {k raw answers cpu r} (ran : Syscalls.execute k 119 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun raw => Setresid.execute .group raw) rfl
    (Yields.returning (setresid _ _)) ran

private theorem setTidAddress (address : BitVec 64) : Action (SetTidAddress.execute address) := by
  unfold SetTidAddress.execute
  repeat' first
    | with_reducible exact current
    | with_reducible exact modify_fields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    | walk_step

/-- `set_tid_address` (218). -/
theorem set_tid_address {k raw answers cpu r}
    (ran : Syscalls.execute k 218 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun raw => SetTidAddress.execute raw.arg1) rfl
    (Yields.returning (setTidAddress _)) ran

/-! ### `getrandom` (318) -/

private theorem randomBytes (count : Nat) : Action
    ((privconst% LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes) count) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Getrandom `LinuxUser.Syscalls.Getrandom.readBytes))))
  repeat' first
    | with_reducible exact readAnswersKept _
    | (with_reducible refine mapMKept (fun _ => ?_) _)
    | walk_step

private theorem randomChoice (ready : Bool) (args : Getrandom.Arguments) :
    Action (Getrandom.Choice.read ready args) := by
  unfold Getrandom.Choice.read
  repeat' walk_step

private theorem randomEffect {k : KernelData} {a : Getrandom.Arguments} {bytes : List UInt8}
    {e : LinuxUser.Syscalls.Effect} (chosen : Getrandom.complete k a bytes = some e) :
    Quiet k e.kernel := by
  unfold Getrandom.complete at chosen
  let next := if !a.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k
  have readyEq : (if !a.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k) =
      next := rfl
  dsimp only at chosen
  rw [readyEq] at chosen
  have ready : Quiet k next := by unfold next; split <;> exact Quiet.same
  by_cases amount : bytes.length ≤ a.count
  · by_cases region : AddressSpace.isUserRange a.address.toNat a.count = true
    · cases stored : next.copyToUser a.address.toNat bytes with
      | none => simp [guard, amount, region, stored] at chosen
      | some u =>
        have same : e.kernel = u := by
          simp [guard, amount, region, stored] at chosen
          cases chosen; rfl
        rw [same]
        exact ready.trans (Quiet.copy stored)
    · have no : AddressSpace.isUserRange a.address.toNat a.count = false := by simpa using region
      cases bytes with
      | nil => simp [guard, no] at chosen; cases chosen; exact ready
      | cons x xs =>
        have size : xs.length + 1 ≤ a.count := amount
        simp [guard, size, no] at chosen
        cases chosen
  · simp [guard, amount] at chosen
    cases chosen

private theorem getrandomBody (args : Getrandom.Arguments) : Action (Getrandom.execute args) := by
  apply From.action
  intro k
  unfold Getrandom.execute
  repeat' first
    | (apply From.effect
       exact Handled.trans (by assumption) (.of_quiet (randomEffect (by assumption))))
    | with_reducible apply From.of_action (randomBytes _)
    | with_reducible apply From.of_action (randomChoice ..)
    | from_step

/-- `getrandom` (318). -/
theorem getrandom {k raw answers cpu r} (ran : Syscalls.execute k 318 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun raw =>
      growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw))) rfl
    (Yields.returning (growing (getrandomBody _))) ran

/-! ### `clock_gettime` (228) and `clock_nanosleep` (230) -/

private theorem readClock (id : Nat) : Action
    ((privconst% LinuxUser.Syscalls.Time.ClockGettime
      LinuxUser.Syscalls.Time.ClockGettime.readClock) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.ClockGettime `LinuxUser.Syscalls.Time.ClockGettime.readClock))))
  repeat' first
    | with_reducible exact task
    | with_reducible exact current
    | with_reducible exact process
    | walk_step

/-- Reading a clock takes an optional leading `EINVAL` answer, then a reading. -/
private theorem clockChoice (clock : Clock) : Action (Time.ClockGettime.Choice.read clock) := by
  unfold Time.ClockGettime.Choice.read
  repeat' first | with_reducible apply leadingKept | with_reducible apply time | walk_step

private theorem clockBody (args : Time.ClockGettime.Arguments) :
    Action (Time.ClockGettime.execute args) := by
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply readClock
    | with_reducible apply clockChoice
    | with_reducible apply time
    | with_reducible apply write
    | with_reducible exact task
    | with_reducible exact process
    | with_reducible exact modify_fields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    | (with_reducible apply update
       intro k
       exact Handled.modifyProcess k _ _ (fun _ => rfl))
    | walk_step

/-- `clock_gettime` (228). -/
theorem clock_gettime {k raw answers cpu r}
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun raw =>
      growingStacks (Time.ClockGettime.execute (Time.ClockGettime.Arguments.decode raw))) rfl
    (Yields.returning (growing (clockBody _))) ran

private theorem timerClock (id : Int) (absolute : Bool) : Action
    ((privconst% LinuxUser.Syscalls.Time.Nanosleep
      LinuxUser.Syscalls.Time.Nanosleep.timerClock) id absolute) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Time.Nanosleep `LinuxUser.Syscalls.Time.Nanosleep.timerClock))))
  repeat' walk_step

private theorem readTimeSpec (addr : BitVec 64) : Action (readUserTimeSpec addr) := by
  unfold readUserTimeSpec
  repeat' first | with_reducible apply readBytes | walk_step

private theorem deadline (clock : Clock) (n : Int) : Action (Time.deadlineIn clock n) := by
  unfold Time.deadlineIn
  repeat' first | with_reducible apply time | walk_step

private theorem sleepBody (args : Time.Nanosleep.Arguments) :
    Yields (Time.Nanosleep.execute args) NoRestore := by
  unfold Time.Nanosleep.execute
  repeat' first
    | with_reducible apply timerClock
    | with_reducible apply readTimeSpec
    | with_reducible apply deadline
    | with_reducible exact task
    | with_reducible exact modify_fields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    | yields_step
    | walk_step

/-- `clock_nanosleep` (230): the caller sleeps on a deadline. -/
theorem clock_nanosleep {k raw answers cpu r}
    (ran : Syscalls.execute k 230 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := fun raw =>
      growingStacks (Time.Nanosleep.execute (Time.Nanosleep.Arguments.decode raw))) rfl
    (Yields.growing (sleepBody _)) ran

/-! ### `prlimit64` (302) -/

private theorem limitChoice (args target newRead) : Action (Prlimit64.Choice.read args target newRead) := by
  unfold Prlimit64.Choice.read
  repeat' first
    | with_reducible exact task
    | with_reducible exact process
    | with_reducible exact space
    | with_reducible apply access
    | with_reducible apply fault
    | with_reducible apply succeeds
    | with_reducible apply required
    | walk_step

private theorem storePair {k u : KernelData} (frame : Handled k u) (address pair count) :
    From k (Prlimit64.storePair u address pair count) := by
  unfold Prlimit64.storePair
  repeat' first
    | (apply From.set; exact frame)
    | with_reducible apply From.of_action (copy_count ..)
    | from_step

private theorem insertLimit (k : KernelData) (pid : ProcessId) (resource : Nat)
    (limit : ResourceLimit) :
    Handled k (k.modifyProcess pid (fun p => {p with limits := p.limits.insert resource limit})) :=
  Handled.modifyProcess k pid _ (fun _ => rfl)

set_option maxHeartbeats 800000 in
private theorem limitBody (args : Prlimit64.Arguments) : Action (Prlimit64.execute args) := by
  apply From.action
  intro k
  unfold Prlimit64.execute
  repeat' first
    | (apply From.effect
       first | assumption | exact Handled.trans (by assumption) (insertLimit ..))
    | (apply storePair
       first | assumption | exact Handled.trans (by assumption) (insertLimit ..))
    | with_reducible apply From.of_action (limitChoice ..)
    | from_step

/-- `prlimit64` (302). -/
theorem prlimit64 {k raw answers cpu r} (ran : Syscalls.execute k 302 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun raw =>
      growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw))) rfl
    (Yields.returning (growing (limitBody _))) ran

/-! ### `mprotect` (10), `munmap` (11), `brk` (12) -/

private theorem rangeChoice (n errors) : Action (Memory.RangeChoice.read n errors) := by
  unfold Memory.RangeChoice.read
  repeat' walk_step

private theorem unmapChoice (space args) : Action (Memory.Munmap.Choice.read space args) := by
  unfold Memory.Munmap.Choice.read
  repeat' walk_step

private theorem protectEffect (k sid space args choice) :
    Quiet k (Memory.Mprotect.effect k sid space args choice).kernel := by
  unfold Memory.Mprotect.effect Memory.Mprotect.protect
  repeat' first
    | exact Quiet.refl _
    | (dsimp only [Effect.returning]
       first
         | exact Quiet.refl _
         | exact Quiet.protectPages ..
         | exact (Quiet.protectPages ..).trans (Quiet.splitRange ..))
    | split

private theorem unmapEffect {space} (k sid args) (choice : Memory.Munmap.Choice space args) :
    Quiet k (Memory.Munmap.effect k sid args choice).kernel := by
  cases choice <;> cases valid : Memory.Munmap.valid args <;>
    simp only [Memory.Munmap.effect, valid, Bool.false_eq_true, ite_false, ite_true,
      Effect.returning] <;>
    first | exact Quiet.refl _ | exact Quiet.splitRange .. | exact Quiet.unmapPages ..

private theorem protectBody (args) : Action (Memory.Mprotect.execute args) := by
  apply From.action
  intro k
  unfold Memory.Mprotect.execute
  repeat' first
    | (apply From.effect; exact Handled.trans (by assumption) (.of_quiet (protectEffect ..)))
    | with_reducible apply From.of_action (rangeChoice ..)
    | from_step

private theorem unmapBody (args) : Action (Memory.Munmap.execute args) := by
  apply From.action
  intro k
  unfold Memory.Munmap.execute
  repeat' first
    | (apply From.effect; exact Handled.trans (by assumption) (.of_quiet (unmapEffect ..)))
    | with_reducible apply From.of_action (unmapChoice ..)
    | from_step

/-- Linux's answer to a break change the state does not decide. -/
private theorem brkChoice (unresolved crosses) : Action (Memory.Brk.Choice.read unresolved crosses) := by
  unfold Memory.Brk.Choice.read
  repeat' walk_step

set_option maxHeartbeats 2000000 in
private theorem brkBody (args) : Action (Memory.Brk.execute args) := by
  unfold Memory.Brk.execute
  repeat' first
    | with_reducible exact task
    | with_reducible exact space
    | with_reducible exact process
    | with_reducible apply brkChoice
    | (apply update
       intro k
       first
         | exact .of_quiet (Quiet.splitRange ..)
         | exact .of_quiet (Quiet.unmapPages ..)
         | exact .of_quiet (Quiet.mapFreshPages ..)
         | exact .of_quiet (Quiet.modifySpace _ _ _ (fun _ => rfl)))
    | walk_step

/-- `mprotect` (10). -/
theorem mprotect {k raw answers cpu r} (ran : Syscalls.execute k 10 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun a =>
      Memory.Mprotect.execute (Memory.Mprotect.Arguments.decode a)) rfl
    (Yields.returning (protectBody _)) ran

/-- `munmap` (11). -/
theorem munmap {k raw answers cpu r} (ran : Syscalls.execute k 11 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun a =>
      Memory.Munmap.execute (Memory.Munmap.Arguments.decode a)) rfl
    (Yields.returning (unmapBody _)) ran

/-- `brk` (12). -/
theorem brk {k raw answers cpu r} (ran : Syscalls.execute k 12 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun a =>
      Memory.Brk.execute (Memory.Brk.Arguments.decode a)) rfl
    (Yields.returning (brkBody _)) ran

/-! ### `lseek` (8) -/

private theorem seekOffset {origin k : KernelData} {table : FileTable}
    (desc : LinuxUser.Syscalls.Files.DescriptorContext k table) (n : Nat)
    (saved : Handled origin k) : From origin (applyEffect
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekResult)
        k desc n)) :=
  From.effect _ (saved.trans (.of_quiet (Quiet.offset desc n)))

private theorem seekBasic {origin k : KernelData} {table : FileTable}
    (desc : LinuxUser.Syscalls.Files.DescriptorContext k table) (bounds base displacement)
    (saved : Handled origin k) : From origin
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekBasic)
        k desc bounds base displacement) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.seekBasic))))
  repeat' first | exact seekOffset desc _ saved | exact From.effect _ saved | from_step

private theorem seekRoute {k : KernelData} {table : FileTable}
    (desc : LinuxUser.Syscalls.Files.DescriptorContext k table) {op}
    (method : LinuxUser.Syscalls.Files.FileOperations.llseekRoute desc = .method op) :
    Action op := by
  unfold LinuxUser.Syscalls.Files.FileOperations.llseekRoute at method
  split at method <;> try contradiction
  · cases method
    unfold DriverFile.llseek
    repeat' walk_step
  · split at method <;> contradiction

theorem descriptor (k : KernelData) (table : FileTable) (n : Nat) :
    Action (LinuxUser.Syscalls.Files.descriptorContext? k table n) := by
  unfold LinuxUser.Syscalls.Files.descriptorContext?
  repeat' walk_step

private theorem seekMetadata (file : FileMetadata) :
    Action (LinuxUser.Syscalls.Files.gapOnDeviceNodeOrDevtmpfsFile "lseek" file) := by
  unfold LinuxUser.Syscalls.Files.gapOnDeviceNodeOrDevtmpfsFile LinuxUser.Syscalls.Files.deviceNodeGap
  repeat' walk_step

private theorem seekChoice {table} (k : KernelData)
    (ctx : LinuxUser.Syscalls.Files.Lseek.SearchContext k table) (w) :
    Action (LinuxUser.Syscalls.Files.Lseek.Choice.read k ctx w) := by
  cases w <;> unfold LinuxUser.Syscalls.Files.Lseek.Choice.read
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readData))))
    repeat' walk_step
  · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.Choice.readHole))))
    repeat' walk_step

private theorem searchEffect {origin k : KernelData} {table}
    (ctx : LinuxUser.Syscalls.Files.Lseek.SearchContext k table) {w}
    (c : LinuxUser.Syscalls.Files.Lseek.Choice k ctx w) (saved : Handled origin k) :
    From origin (applyEffect (LinuxUser.Syscalls.Files.Lseek.effect k ctx c)) := by
  cases c <;> first
    | exact From.effect _ saved
    | exact seekOffset ctx.toFileContext.toDescriptorContext _ saved

private theorem seekSearch {origin k : KernelData} {table}
    (file : LinuxUser.Syscalls.Files.FileContext k table) (args w) (saved : Handled origin k) :
    From origin
      ((privconst% LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.executeSearch)
        k file args w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Lseek `LinuxUser.Syscalls.Files.Lseek.executeSearch))))
  unfold LinuxUser.Syscalls.Files.deviceNodeGap
  repeat' first
    | with_reducible apply From.of_action (seekChoice _ _ _)
    | exact searchEffect _ _ saved
    | from_step

set_option maxHeartbeats 2000000 in
private theorem seekBody (args : LinuxUser.Syscalls.Files.Lseek.Arguments) :
    Action (LinuxUser.Syscalls.Files.Lseek.execute args) := by
  apply From.action
  intro origin
  unfold LinuxUser.Syscalls.Files.Lseek.execute LinuxUser.Syscalls.Files.deviceNodeGap
  repeat' first
    | (rename_i method; exact From.of_action (seekRoute _ method))
    | with_reducible exact From.of_action table
    | with_reducible apply From.of_action (descriptor _ _ _)
    | with_reducible apply From.of_action (seekMetadata _)
    | with_reducible apply seekSearch _ _ _ (by assumption)
    | with_reducible apply seekBasic _ _ _ _ (by assumption)
    | with_reducible apply seekOffset _ _ (by assumption)
    | exact From.effect _ (by assumption)
    | from_step

/-- `lseek` (8). -/
theorem lseek {k raw answers cpu r} (ran : Syscalls.execute k 8 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun raw =>
      LinuxUser.Syscalls.Files.Lseek.execute (LinuxUser.Syscalls.Files.Lseek.Arguments.decode raw))
    rfl (Yields.returning (seekBody _)) ran

/-! ### `mmap` (9) -/

section Mmap
open LinuxUser.Syscalls.Memory.Mmap

private theorem bind_map_executable (f : AddressSpace → AddressSpace)
    (keeps : ∀ space, (f space).executable = space.executable) (x : Option AddressSpace) :
    (x.map f).bind (·.executable) = x.bind (·.executable) := by
  cases x <;> simp [keeps]

theorem fillHoles (k : KernelData) (file : FileId) (indices : List Nat) :
    Quiet k (k.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => Quiet k u) _ _ (.refl _)
  intro u prior index _
  repeat' first | exact prior | exact prior.trans Quiet.same | split

theorem syncFile (k : KernelData) (file : FileId) : Quiet k (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact .refl _
  · split
    · refine (fillHoles k file _).trans ⟨rfl, rfl, rfl, rfl, rfl, ?_, .refl _⟩
      intro id
      simp only [KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
      apply bind_map_executable
      intro space
      rfl
    · exact fillHoles k file _

private theorem fileInstall (k sid args file addr writable populated) :
    Quiet k (installFile k sid args file addr writable populated).kernel := by
  unfold installFile mapFilePages
  exact ((Quiet.modifySpace _ _ _ (fun space => Quiet.mapRegion_executable space _ _ _)).trans
    (syncFile _ _)).trans (Quiet.cow_pages _ _ _ _)

private theorem anonymousEffect (k sid space args)
    (ch : Choice space k.placementFloor args (Form.ofAnonymous args)) :
    Quiet k (effect k sid space args ch).kernel := by
  unfold effect
  split
  · exact .refl _
  · cases ch <;> simp only [Choice.resolve, install, Effect.returning] <;>
      repeat' first
        | exact Quiet.refl _
        | exact Quiet.splitRange ..
        | exact Quiet.unmapPages ..
        | exact Quiet.mapFreshPages ..
        | split

private theorem mmapChoice (sp minAddr args form) : Action (Choice.read sp minAddr args form) := by
  unfold Choice.read
  repeat' walk_step

private theorem failedSelection (k : KernelData) (sid : AddressSpaceId) (sp : AddressSpace)
    (args : Arguments) (src : Source)
    (ch : Choice sp k.placementFloor args (Form.ofFile args src.waits (src.preUnmapRefused sp k.capMmapFloor args))) {failure}
    (bad : selectFile k sid sp args src ch = .error failure) : Quiet k failure.kernel := by
  cases src <;> cases ch <;> simp only [selectFile, Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad
       dsimp only [Effect.returning]
       repeat' first
         | exact Quiet.refl _
         | exact Quiet.splitRange ..
         | exact Quiet.unmapPages ..
         | split)
    | split at bad

private theorem mmapSource (k tab args) : Action (Source.resolve k tab args) := by
  unfold Source.resolve
  repeat' first
    | with_reducible apply descriptor
    | (rintro _ _ _ ⟨⟩ <;> exact .refl _)
    | walk_step

private theorem population (args limit) : Action (PopulatedCount.read args limit) := by
  intro ctx last v ran
  unfold PopulatedCount.read at ran
  cases pop : populatesCopies args <;>
    simp only [pop, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at ran
  · cases ran; exact .refl _
  · obtain ⟨a, mid, got, tail⟩ := run_bind_ok ran
    have kept := answer got
    cases a <;> try (cases tail; done)
    rename_i pages
    simp only [PopulatedCount] at tail
    try dsimp only at tail
    by_cases ok : pages ≤ limit
    · with_unfolding_all rw [dif_pos ok] at tail
      cases tail; exact kept
    · with_unfolding_all rw [dif_neg ok] at tail; cases tail

set_option maxHeartbeats 2000000 in
private theorem fileBody (args) : Action (executeFile args) := by
  apply From.action
  intro origin
  unfold executeFile
  repeat' first
    | (apply From.effect; assumption)
    | (apply From.effect; exact Handled.trans (by assumption) (.of_quiet (fileInstall ..)))
    | (apply From.effect
       exact Handled.trans (by assumption)
         (.of_quiet (failedSelection _ _ _ _ _ _ (by assumption))))
    | with_reducible apply From.of_action (mmapSource ..)
    | with_reducible apply From.of_action (population ..)
    | with_reducible apply From.of_action (mmapChoice ..)
    | with_reducible exact From.of_action table
    | from_step

private theorem failedDriver (k sid sp args) {minimum} (ch : Choice sp minimum args .driver)
    (test : Nat → Option Errno) {e} (bad : ch.resolve k sid test Except.error Except.ok = .error e) :
    Quiet k e.kernel := by
  cases ch <;> simp only [Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad
       dsimp only [Effect.returning]
       repeat' first
         | exact Quiet.refl _
         | exact Quiet.splitRange ..
         | exact Quiet.unmapPages ..
         | split)
    | split at bad

private theorem withoutDriver {origin k : KernelData} {tab} (args)
    (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) (saved : Handled origin k) :
    From origin (executeDriverWithoutMmap args d) := by
  have result (sid sp) {minimum} (ch : Choice sp minimum args .driver) (test : Nat → Option Errno) :
      Quiet k (ch.resolve k sid test id (fun _ => .returning Errno.ENODEV.result k)).kernel := by
    cases ch <;> simp only [Choice.resolve, id_eq, Effect.returning] <;>
      repeat' first
        | exact Quiet.refl _
        | exact Quiet.splitRange ..
        | exact Quiet.unmapPages ..
        | split
  unfold executeDriverWithoutMmap
  repeat' first
    | (apply From.effect; exact saved)
    | (apply From.effect; exact saved.trans (.of_quiet (result ..)))
    | with_reducible apply From.of_action (mmapChoice ..)
    | from_step

private theorem driverMap (args opened noExec mapping) :
    Action (executeDriverMapping args opened noExec mapping) := by
  apply From.action
  intro origin
  have install (k : KernelData) (sid : AddressSpaceId) (addr : Nat) :
      Quiet k (installDriverMapping k sid mapping args addr).kernel := by
    unfold installDriverMapping
    exact Quiet.modifySpace _ _ _ (fun space => Quiet.mapRegion_executable space _ _ _)
  unfold executeDriverMapping
  repeat' first
    | (apply From.effect; assumption)
    | (apply From.effect; exact Handled.trans (by assumption) (.of_quiet (install _ _ _)))
    | (apply From.effect
       exact Handled.trans (by assumption) (.of_quiet (failedDriver _ _ _ _ _ _ (by assumption))))
    | with_reducible apply From.of_action (mmapChoice ..)
    | from_step

private theorem mmapRoute {k tab} (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) {method}
    (routed : LinuxUser.Syscalls.Files.FileOperations.mmapRoute d = .method method) (req) :
    Action (method req) := by
  unfold LinuxUser.Syscalls.Files.FileOperations.mmapRoute at routed
  generalize eq : d.openFile.target = target at routed
  cases target <;> try contradiction
  case driver file =>
    injection routed with same
    subst method
    cases file with
    | null _ | nsm _ => apply ret
    | kvm object =>
      cases object <;> try apply ret
      simp only [DriverFile.mapping]
      rename_i vcpu
      have read : Action (Kvm.vcpuMapping vcpu req) := by
        unfold Kvm.vcpuMapping; repeat' walk_step
      intro ctx last val ran
      rw [StateT.run_map] at ran
      cases seen : (Kvm.vcpuMapping vcpu req).run ctx with
      | error err => rw [seen] at ran; contradiction
      | ok pair => obtain ⟨v, m⟩ := pair; rw [seen] at ran; cases ran; exact read seen

set_option maxHeartbeats 2500000 in
private theorem mmapBody (args) : Action (Memory.Mmap.execute args) := by
  apply From.action
  intro origin
  unfold Memory.Mmap.execute
  repeat' first
    | (apply From.effect; exact Handled.trans (by assumption) (.of_quiet (anonymousEffect ..)))
    | with_reducible apply withoutDriver _ _ (by assumption)
    | with_reducible apply From.of_action (driverMap ..)
    | with_reducible apply From.of_action (fileBody _)
    | with_reducible apply From.of_action (mmapRoute _ (by assumption) _)
    | with_reducible apply From.of_action (descriptor ..)
    | with_reducible exact From.of_action table
    | with_reducible apply From.of_action (mmapChoice ..)
    | from_step

/-- `mmap` (9). -/
theorem mmap {k raw answers cpu r} (ran : Syscalls.execute k 9 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch (handler := Handler.returning fun raw =>
      Memory.Mmap.execute (Arguments.decode raw)) rfl
    (Yields.returning (mmapBody _)) ran

end Mmap

/-! ### `wait4` (61) -/

/-- Reaping keeps the remaining processes' actions and init's group. -/
theorem _root_.ProvableZdr.Gate.Proof.Handled.reap (k : KernelData) (pid : ProcessId) :
    Handled k (k.reapProcess pid) := by
  refine ⟨(ChildKept.reap k pid).replied, fun ready => ⟨ready.root, ?_, ?_⟩, fun _ => ⟨?_, id⟩, .reap k pid⟩
  rotate_left 2
  · intro new found
    simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map] at found
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    refine ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was, ?_⟩
    split
    · rename_i entry wanted address usage blocked
      split
      · rw [blocked]
        exact Or.inl ⟨_, rfl⟩
      · exact Coverage.PhaseKept.refl _
    · exact Coverage.PhaseKept.refl _
  · have old := ready.init
    simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map] at old ⊢
    generalize k.tasks[pid1]? = looked at old ⊢
    cases looked with
    | none => exact old
    | some task =>
      simp only [Option.map_some] at old ⊢
      rw [← old]
      congr 1
      split
      · split <;> rfl
      · rfl
  · intro id p got sig
    simp only [KernelData.reapProcess, KernelData.process?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_erase] at got
    split at got
    · contradiction
    · exact ready.actions id p
        (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

private theorem selectChild {α : Type} (pidOf : α → ProcessId) (first : α) (others : List α) :
    Action (Syscalls.selectChild pidOf first others) := by
  unfold Syscalls.selectChild
  repeat' walk_step

/-- wait4 reads the core-dump flag of a dumping exit through `Wait4.DumpChoice.read` (lean-x86). -/
private theorem dumpChoice : Action LinuxUser.Syscalls.Wait4.DumpChoice.read := by
  unfold LinuxUser.Syscalls.Wait4.DumpChoice.read
  repeat' walk_step

private theorem statusWord (dumped : Option Bool) (status : ExitStatus) : Action
    ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord) dumped status) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.statusWord))))
  repeat' first
    | with_reducible exact From.of_action dumpChoice
    | exact dumpChoice
    | walk_step

private theorem readUsage : Action
    LinuxUser.Syscalls.Wait4.UsageChoice.read := by
  unfold LinuxUser.Syscalls.Wait4.UsageChoice.read
  repeat' walk_step

set_option maxHeartbeats 1600000 in
theorem doWait (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) :
    Yields ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target address usage nohang) NoRestore := by
  apply Ends.yields
  intro origin
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.doWait))))
  repeat' first
    | (apply From.set
       exact Handled.trans (by assumption)
         ((Handled.reap _ _).trans (Handled.modifyProcess _ _ _ (fun _ => rfl))))
    | with_reducible apply From.of_action (selectChild ..)
    | with_reducible exact From.of_action readUsage
    | with_reducible apply From.of_action (statusWord ..)
    | with_reducible apply From.of_action (write32 ..)
    | with_reducible apply From.of_action (write ..)
    | ends_step
    | from_step

/-- `wait4` (61): the caller reaps a zombie child or blocks on its children. -/
theorem wait4 {k raw answers cpu r} (ran : Syscalls.execute k 61 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome := by
  refine Yields.dispatch (handler := fun raw => growingStacks (Wait4.execute raw)) rfl
    (Yields.growing ?_) ran
  unfold Wait4.execute
  repeat' first
    | with_reducible exact doWait ..
    | yields_step
    | walk_step

end Handlers

/-! ### The fatal exit queue keeps the kernel ready -/

/-- Default signal delivery stays possible: the root namespace, init's group and the default
dispositions survive. -/
def ReadyKept (k u : KernelData) : Prop := Files.DeliveryReady k → Files.DeliveryReady u

namespace ReadyKept

theorem refl (k : KernelData) : ReadyKept k k := id

theorem trans {a b c : KernelData} (ab : ReadyKept a b) (bc : ReadyKept b c) : ReadyKept a c :=
  fun ready => bc (ab ready)

theorem same {k u : KernelData} (tasks : u.tasks = k.tasks := by rfl)
    (processes : u.processes = k.processes := by rfl) (host : u.hostFacts = k.hostFacts := by rfl) :
    ReadyKept k u := by
  intro ready
  refine ⟨host ▸ ready.root, ?_, ?_⟩
  · simpa only [KernelData.task?, tasks] using ready.init
  · intro pid p got
    exact ready.actions pid p (by simpa only [KernelData.process?, processes] using got)

theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (group : ∀ t, (f t).process = t.process) : ReadyKept k (k.modifyTask tid f) := by
  intro ready
  refine ⟨ready.root, ?_, ready.actions⟩
  rw [task?_modifyTask]
  split
  · rename_i eq
    subst eq
    have old := ready.init
    generalize k.task? pid1 = looked at old ⊢
    cases looked with
    | none => exact old
    | some task => simpa only [Option.map_some, group] using old
  · exact ready.init

theorem modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (actions : ∀ p, (f p).signalActions = p.signalActions) : ReadyKept k (k.modifyProcess pid f) :=
  (Handled.modifyProcess k pid f actions).ready

private theorem loop {initial : KernelData} {α : Type}
    (items : List α) (start : BitVec 64 × KernelData)
    (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
    (init : ReadyKept initial start.2)
    (each : ∀ x p, ReadyKept initial p.2 →
      match body x p with
      | .done k | .yield k => ReadyKept initial k.2) :
    ReadyKept initial (forIn items start body).2 := by
  induction items generalizing start with
  | nil => exact init
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := each x start init
    cases tag : body x start with
    | done v => rw [tag] at next; exact next
    | yield v => rw [tag] at next; exact ih _ next

theorem retarget (k : KernelData) (tid t mask) : ReadyKept k (k.retargetSignals tid t mask) := by
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact refl _
  · apply loop
    · exact refl _
    · intro x p kept
      obtain ⟨id, other⟩ := x
      obtain ⟨bits, kernel⟩ := p
      dsimp only
      by_cases noBits : (bits == 0) = true <;>
        simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
        (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
          simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
          first | exact kept | exact kept.trans (modifyTask _ _ _ (fun _ => rfl)))

theorem begin_thread (k : KernelData) (tid t status pf) :
    ReadyKept k (Syscalls.Exit.beginThread k tid t status pf) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact refl _
  · have first := retarget k tid t (~~~t.blockedSignals)
    repeat' first
      | exact ReadyKept.trans first (ReadyKept.modifyTask _ _ _ (fun _ => rfl))
      | (refine ReadyKept.trans ?_ (ReadyKept.modifyProcess _ _ _ (fun _ => rfl))
         exact ReadyKept.trans first (ReadyKept.modifyTask _ _ _ (fun _ => rfl)))
      | split

private theorem group_threads (k : KernelData) (threads : List (Tid × Task)) (status : ExitStatus) :
    ReadyKept k (threads.foldl (fun k (id, task) => Exit.beginThread k id task status false) k) := by
  induction threads generalizing k with
  | nil => exact refl _
  | cons p tail ih => exact (begin_thread k p.1 p.2 status false).trans (ih _)

theorem commit_group {ctx last : Context} {pid status members}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) :
    members = ctx.kernel.threadsInOrder pid ∧ ReadyKept ctx.kernel last.kernel := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    refine ⟨rfl, ?_⟩
    refine ReadyKept.trans ?_ (group_threads _ _ _)
    exact (same : ReadyKept ctx.kernel {ctx.kernel with
        pendingExecs := ctx.kernel.pendingExecs.filter fun t _ =>
          !(ctx.kernel.task? t).any (·.process == pid)}).trans
      (modifyProcess _ _ _ (fun _ => rfl))

/-- With a task of another process present, a fatal signal only queues the group's exit, and the
caller's outcome is to exit. -/
theorem fatal_with_peer {ctx last : Context} {pid peer t status value}
    (found : ctx.kernel.task? peer = some t) (other : t.process ≠ pid)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    ReadyKept ctx.kernel last.kernel ∧ value = .exits := by
  unfold Exit.fatal at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  rw [Files.check_init_exit_eq] at ran
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at ran; contradiction
  | ok x =>
    cases x
    simp only [allowed, liftRequire, StateT.run_pure, pure_bind] at ran
    cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
    | error err => rw [commit] at ran; contradiction
    | ok pair =>
      obtain ⟨members, mid⟩ := pair
      have ⟨listed, frame⟩ := commit_group commit
      have less := ChildKept.fewer_threads found other
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [listed, ChildKept.commit_count commit]
        exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      rw [commit] at ran
      dsimp only [bind, Except.bind] at ran
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
      cases ran
      exact ⟨frame.trans same, rfl⟩

end ReadyKept

/-- After its start handler a cloned thread explicitly enters user mode.
The combined transition preserves the child fields and signal delivery readiness. -/
theorem Handled.started {k g : KernelData} (h : Handled k g) (tid : Tid) :
    ChildReplied k (g.modifyTask tid fun t => {t with phase := .user}) ∧
      ReadyKept k (g.modifyTask tid fun t => {t with phase := .user}) := by
  refine ⟨h.replied.trans (ChildKept.modifyTask _ _ _ (fun _ => ?_)).replied,
    fun ready => ReadyKept.modifyTask _ _ _ (fun _ => rfl) (h.ready ready)⟩
  exact ⟨rfl, rfl, fun _ pending => Task.Phase.noConfusion pending, fun _ waiting => by
    rcases waiting with ⟨_, bad⟩ | ⟨_, bad⟩ <;> exact Task.Phase.noConfusion bad, id⟩

/-- A fatal signal in a kernel whose init is alive: the group's exit is queued, the kernel stays
ready, and the caller exits. -/
theorem Handled.fatal {ctx last : Context} {pid status value}
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    Handled ctx.kernel last.kernel ∧ value = .exits := by
  have init := Option.map_eq_some_iff.mp ready.init
  have kept := ChildKept.fatal_with_init ready.root init ran
  by_cases same : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rw [Files.check_init_exit_eq] at ran
    simp only [ready.root] at ran
    contradiction
  · obtain ⟨task, found, process⟩ := init
    obtain ⟨still, exits⟩ :=
      ReadyKept.fatal_with_peer found (fun eq => same (eq.symm.trans process)) ran
    exact ⟨⟨kept.replied, still, fun _ => Coverage.Kept.fatal_with_init ready.root
      ⟨task, found, process⟩ ran, .fatal ready ran⟩, exits⟩

theorem Handled.modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (keeps : ∀ t, TaskKeeps t (f t)) (group : ∀ t, (f t).process = t.process)
    (saved : ∀ t, Coverage.PhaseKept t.phase (f t).phase := by
      exact fun _ => Coverage.PhaseKept.refl _)
    (filters : ∀ t, (f t).seccompFilters = t.seccompFilters := by exact fun _ => rfl)
    (user : ∀ t, (f t).phase = .user → t.phase = .user := by exact fun _ h => h)
    (fault : ∀ t, (f t).signalFault = t.signalFault := by exact fun _ => rfl) :
    Handled k (k.modifyTask tid f) :=
  ⟨(ChildKept.modifyTask k tid f keeps).replied, ReadyKept.modifyTask k tid f group,
    fun _ => Coverage.Kept.modifyTask k tid f saved,
    .modifyTask k tid f (fun t => Prod.ext (filters t) (fault t)) user⟩

/-- An update of every task that changes no phase, process, address space or descriptor table. -/
theorem Handled.mapTasks (k : KernelData) (f : Tid → Task → Task)
    (space : ∀ i t, (f i t).space = t.space) (table : ∀ i t, (f i t).fileTable = t.fileTable)
    (group : ∀ i t, (f i t).process = t.process) (phase : ∀ i t, (f i t).phase = t.phase)
    (rseq : ∀ i t, (f i t).rseq = t.rseq)
    (filters : ∀ i t, (f i t).seccompFilters = t.seccompFilters := by
      exact fun _ _ => by first | rfl | split <;> rfl)
    (fault : ∀ i t, (f i t).signalFault = t.signalFault := by
      exact fun _ _ => by first | rfl | split <;> rfl) :
    Handled k {k with tasks := k.tasks.map f} := by
  refine ⟨⟨fun _ => rfl, .refl _, .refl _, ?_⟩, fun ready => ⟨ready.root, ?_, ready.actions⟩,
    fun _ => ⟨?_, id⟩,
    .mapTasks _ _ (fun i t => Prod.ext (filters i t) (fault i t)) (fun i t h => phase i t ▸ h)⟩
  rotate_left 2
  · intro new found
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    refine ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was, ?_⟩
    rw [phase]
    exact Coverage.PhaseKept.refl _
  · intro tid new found
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was,
      space tid old, table tid old,
      fun entry pending => ⟨phase tid old ▸ pending, fun c => c⟩,
      fun entry waiting => .inl (phase tid old ▸ waiting), fun none => (rseq tid old).trans none⟩
  · have old := ready.init
    simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at old ⊢
    generalize k.tasks[pid1]? = looked at old ⊢
    cases looked with
    | none => exact old
    | some task => simpa only [Option.map_some, group] using old

/-- Waking a thread for a signal sets its wake flag and may retarget the group. -/
theorem Handled.wake (k : KernelData) (pid : ProcessId) (t : Tid) (signal : Nat) :
    Handled k (k.wakeForSignal pid t signal).1 := by
  have flag (base : KernelData) (tid : Tid) :
      Handled base (base.modifyTask tid fun task => {task with sharedSignalWake := true}) :=
    Handled.modifyTask _ _ _ (fun _ => ⟨rfl, rfl, fun _ p => p, fun _ w => w, fun none => none⟩)
      (fun _ => rfl)
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' first
    | exact Handled.refl _
    | exact flag _ _
    | (refine Handled.trans ?_ (flag _ _)
       exact Handled.modifyProcess _ _ _ (fun _ => rfl))
    | split

theorem Handled.wake_eq {k woken : KernelData} {pid : ProcessId} {t : Tid} {signal : Nat}
    {recipient : Option Tid} (eq : k.wakeForSignal pid t signal = (woken, recipient)) :
    Handled k woken := by
  have woke := Handled.wake k pid t signal
  rw [eq] at woke
  exact woke

namespace Walk

/-- A fatal signal as a handler tail, from a ready kernel. -/
theorem Ends.fatal {origin : KernelData} (ready : Files.DeliveryReady origin) (pid : ProcessId)
    (status : ExitStatus) : Ends origin (Exit.fatal pid status) := by
  intro ctx last out prior ran
  obtain ⟨handled, exits⟩ := Handled.fatal (prior.ready ready) ran
  exact ⟨prior.trans handled, exits ▸ ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩

end Walk

namespace Handlers
open Walk

/-! ### `kill` (62) -/

theorem discardStop (pid : ProcessId) (signal : Nat) :
    Action (SendSignal.discardInitStop pid signal) := by
  apply From.action
  intro origin
  unfold SendSignal.discardInitStop
  repeat' first
    | (apply From.set
       refine Handled.trans (by assumption) ?_
       refine Handled.trans ?_ (Handled.mapTasks _ _ (fun _ _ => by split <;> rfl)
         (fun _ _ => by split <;> rfl) (fun _ _ => by split <;> rfl) (fun _ _ => by split <;> rfl)
         (fun _ _ => by split <;> rfl))
       exact Handled.modifyProcess _ _ _ (fun _ => rfl))
    | from_step

theorem sendAction (group : Process) (signal : Nat) :
    Action (SendSignal.action group signal) := by
  unfold SendSignal.action
  repeat' walk_step

theorem sendIgnored (k pid blocked action signal) :
    Action (SendSignal.ignored k pid blocked action signal) := by
  unfold SendSignal.ignored
  repeat' first | with_reducible apply required | walk_step

theorem queueAllocation : Action SendSignal.QueueAllocation.read := by
  unfold SendSignal.QueueAllocation.read
  repeat' first | with_reducible apply succeeds | walk_step

theorem queueEntry (sender senderTgid target receiver signal code) :
    Action (SendSignal.queueEntry sender senderTgid target receiver signal code) := by
  unfold SendSignal.queueEntry
  repeat' first | with_reducible apply queueAllocation | walk_step

/-- An external `kill` choice peeks the leading answer and consumes it only when admitted. -/
private theorem externalChoice (signal : Nat) (known capableKill : Bool) :
    Action (Kill.ExternalChoice.read? signal known capableKill) := by
  unfold Kill.ExternalChoice.read? peekAnswer?
  repeat' first | with_reducible exact discardKept | walk_step

set_option maxHeartbeats 3000000 in
private theorem killBody {origin : KernelData} (ready : Files.DeliveryReady origin)
    (raw : RawArguments) : Ends origin (Kill.execute raw) := by
  unfold Kill.execute
  repeat' first
    | (apply From.set
       refine Handled.trans (by assumption) ?_
       refine Handled.trans ?_ (Handled.modifyProcess _ _ _ (fun _ => rfl))
       first
         | exact Handled.wake ..
         | exact Handled.wake_eq (by assumption))
    | (with_reducible apply From.of_action
       apply update
       intro k
       exact Handled.modifyProcess k _ _ (fun _ => rfl))
    | exact Ends.fatal ready _ _
    | with_reducible apply From.of_action (discardStop ..)
    | with_reducible apply From.of_action (sendAction ..)
    | with_reducible apply From.of_action (sendIgnored ..)
    | with_reducible apply From.of_action (queueEntry ..)
    | with_reducible apply From.of_action (externalChoice ..)
    | ends_step
    | from_step

/-- `kill` (62), from a kernel that is ready for default signal delivery. -/
theorem kill {k raw answers cpu r} (ready : Files.DeliveryReady k)
    (ran : Syscalls.execute k 62 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch_at (handler := Kill.execute) rfl
    (fun body => killBody ready raw (.refl _) body) ran

/-! ### `connect` (42) -/

section Connect
open LinuxUser.Syscalls.Socket

theorem vsockSetState (id st) : Action ((privconst% LinuxUser.Syscalls.Socket.Vsock
    LinuxUser.Syscalls.Socket.Vsock.setState) id st) :=
  update (fun k => k.modifySocket id ({· with protocolState := .vsock st}))
    (fun _ => .of_quiet Quiet.same)

theorem inetEmit (id out) : Action (Network.emit id out) := by
  rintro _ _ _ ⟨⟩; exact .refl _

/-- A connection request's reply: no error, an errno result, or an uncovered failure's gap. -/
private theorem orGap (es us : List Errno) (gap : String) : Action (readErrorAnswerOrGap? es us gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft; repeat' walk_step

local macro "vsock_step" : tactic => `(tactic|
  (try simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind]) <;> first
  | with_reducible apply vsockSetState
  | with_reducible apply inetEmit
  | with_reducible apply errors
  | with_reducible apply orGap
  | with_reducible exact task
  | yields_step
  | walk_step)

set_option maxHeartbeats 1800000 in
private theorem vsockConnect (fd id sock st bytes nonblocking) :
    Yields (Vsock.connect fd id sock st bytes nonblocking) NoRestore := by
  unfold Vsock.connect
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' vsock_step

/-- A handler tail in a kernel whose sockets are all AF_VSOCK. -/
private def OnVsock (body : SysM Outcome) : Prop :=
  ∀ {ctx last out}, OnlyVsockSockets ctx.kernel → body.run ctx = .ok (out, last) →
    Handled ctx.kernel last.kernel ∧ NoRestore out

private theorem OnVsock.always {op : SysM Outcome} (yields : Yields op NoRestore) : OnVsock op :=
  fun _ ran => yields ran

private theorem OnVsock.tail {op : SysM Outcome} (on : OnVsock op) :
    OnVsock (op >>= fun out => pure out) := by
  intro ctx last out prior ran
  obtain ⟨v, mid, first, rest⟩ := run_bind_ok ran
  cases rest
  exact on prior first

private theorem OnVsock.before {α : Type} {op : SysM α} {f : α → SysM Outcome} (frame : Action op)
    (protocol : Files.PreservesProtocols op) (rest : ∀ x, OnVsock (f x)) : OnVsock (op >>= f) := by
  intro ctx last out old ran
  obtain ⟨x, mid, read, ending⟩ := run_bind_ok ran
  obtain ⟨handled, good⟩ := rest x (protocol old read) ending
  exact ⟨(frame read).trans handled, good⟩

private theorem OnVsock.socket_case (file : OpenFile)
    {f : Except Errno (SocketId × LinuxUser.Socket) → SysM Outcome}
    (bad : ∀ err, OnVsock (f (.error err)))
    (good : ∀ id sock st, sock.protocolState = .vsock st → OnVsock (f (.ok (id, sock)))) :
    OnVsock (socketFromFile file >>= f) := by
  intro ctx last value prior ran
  obtain ⟨x, mid, read, rest⟩ := run_bind_ok ran
  unfold socketFromFile at read
  generalize file.target.testSocket = test at read
  cases test with
  | isNot => cases read; exact bad _ prior rest
  | unknown => cases read
  | is id =>
    obtain ⟨c, m1, got, tail⟩ := run_bind_ok read
    cases got
    split at tail
    · rename_i sock lookup
      cases tail
      obtain ⟨st, kind⟩ := prior _ sock lookup
      exact good _ sock st kind prior rest
    · cases tail

theorem openDescription (fd) : Action (LinuxUser.Syscalls.Files.openDescription? fd) := by
  unfold LinuxUser.Syscalls.Files.openDescription?
  repeat' first | with_reducible exact table | with_reducible apply descriptor | walk_step

private theorem descriptionProtocol (fd) :
    Files.PreservesProtocols (LinuxUser.Syscalls.Files.openDescription? fd) :=
  (privconst% ProvableZdr.Gate.Proof.Files.Connect ProvableZdr.Gate.Proof.Files.open_description) fd

private theorem optionalBytes (c : Prop) [Decidable c] (addr n) :
    Action (if c then pure (some []) else readUserBytes addr n) ∧
    Files.PreservesProtocols (if c then pure (some []) else readUserBytes addr n) := by
  split <;> first
    | exact ⟨ret _, Files.PreservesProtocols.pure _⟩
    | exact ⟨readBytes _ _, Files.read_bytes _ _⟩

set_option maxHeartbeats 1900000 in
private theorem connectBody (args : Connect.Arguments) : OnVsock (Connect.execute args) := by
  unfold Connect.execute
  repeat' (try dsimp only) <;>
    (try simp only [pure_bind, Bool.false_eq_true, ite_false, ite_true]) <;> first
    | with_reducible exact OnVsock.always (vsockConnect ..)
    | with_reducible refine OnVsock.tail (OnVsock.always (vsockConnect ..))
    | with_reducible apply OnVsock.always (Yields.returns _)
    | with_reducible apply OnVsock.always (Yields.stop _)
    | (rw [‹LinuxUser.Socket.protocolState _ = .vsock _›])
    | with_reducible refine OnVsock.socket_case _ (fun _ => ?_) (fun _ _ _ kind => ?_)
    | with_reducible refine OnVsock.before (openDescription _) (descriptionProtocol _) (fun _ => ?_)
    | with_reducible refine OnVsock.before (readBytes _ _) (Files.read_bytes _ _) (fun _ => ?_)
    | with_reducible refine OnVsock.before (optionalBytes _ _ _).1 (optionalBytes _ _ _).2 (fun _ => ?_)
    | with_reducible refine OnVsock.before (errors _) (Files.PreservesProtocols.readError _) (fun _ => ?_)
    | split

private theorem OnVsock.retry {body : SysM Outcome} (keep : OnVsock body) :
    OnVsock (growingStacks body) := by
  intro ctx next v old ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran old ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · have grown (id start count permissions kind) :
            OnlyVsockSockets (StackGrowth.grow state id start count permissions kind) := by
          unfold StackGrowth.grow
          split <;> exact old
        obtain ⟨handled, good⟩ := ih _ (grown _ _ _ _ _) _ ran
        exact ⟨(Handled.of_quiet (Quiet.grow ..)).trans handled, good⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keep old accepted
    · contradiction

/-- `connect` (42), in a kernel whose sockets are all AF_VSOCK. -/
theorem connect {k raw answers cpu r} (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch_at (handler := fun raw =>
      growingStacks (Connect.execute (Connect.Arguments.decode raw))) rfl
    (fun body => OnVsock.retry (connectBody _) sockets body) ran

end Connect

end Handlers

end ProvableZdr.Gate.Proof
