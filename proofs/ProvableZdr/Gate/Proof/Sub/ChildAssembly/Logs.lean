import ProvableZdr.Gate.Proof.Sub.ChildFit.Release
import ProvableZdr.Gate.Proof.Machine.ChildExecve
import ProvableZdr.Gate.Proof.Machine.Quiet.ExitCleanupFrame
import ProvableZdr.Gate.LinuxLemmas.UserMemory
import ProvableZdr.Gate.LinuxLemmas.Futex

/-!
# Calm steps from a kernel frame and the events

`Calm T op` asks three things of a run: `Fit`, `Keeps` and silent events. The first two are
facts about the kernel, which the existing frames (`Walk.Reads`, `KernelFrame.StoreEdits`, the
cleanup frame `Quiet.ExitCleanup.cleanup`) give. The third is a walk of its own: `Logs op` says a run
leaves the events as they were, and every step but an emitting one does.

* `Calm.of_reads`: a step that only reads and leaves the events is calm.
* `Calm.cleanup_keeps`: the robust-list and clear-child-TID cleanup of an exit or an exec is calm,
  and keeps any kernel property closed under stores and futex wakes.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Sub.ChildFit
open scoped LinuxUserProofs.VM.FileTableOrder

/-! ## Steps that leave the events -/

/-- No successful run of `op` changes the events. -/
def Logs {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx v last}, op.run ctx = .ok (v, last) → last.events = ctx.events

namespace Logs

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : Logs a)
    (rest : ∀ x, Logs (f x)) : Logs (a >>= f) := by
  intro ctx v last ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact (rest x right).trans (first left)

theorem ret {α : Type} (x : α) : Logs (pure x : SysM α) := by rintro _ _ _ ⟨⟩; rfl

theorem stop {α : Type} (err : Stop) : Logs (throw err : SysM α) := by rintro _ _ _ ⟨⟩

theorem getState : Logs (get : SysM Context) := by rintro _ _ _ ⟨⟩; rfl

theorem answer : Logs readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran; rfl

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α) (left : Logs yes)
    (right : Logs no) : Logs (if c then yes else no) := by
  split <;> assumption

theorem set (u : KernelData) : Logs (setKernel u) := by rintro _ _ _ ⟨⟩; rfl

theorem update (f : KernelData → KernelData) : Logs (modifyKernel f) := by
  unfold modifyKernel
  exact bind getState (fun _ => set _)

theorem context (f : Context → Context) (events : ∀ c, (f c).events = c.events) :
    Logs (modify f : SysM Unit) := by
  rintro ctx _ _ ⟨⟩
  exact events ctx

theorem lift {α : Type} (x : Except Stop α) : Logs (liftM x : SysM α) := by
  intro ctx v last ran
  cases x with
  | error e => cases ran
  | ok a => cases ran; rfl

theorem loop {α β : Type} (items : List α) (init : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x b, Logs (f x b)) : Logs (forIn items init f) := by
  induction items generalizing init with
  | nil => exact ret init
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (each x init) (fun step => ?_)
    cases step with
    | done b => exact ret b
    | yield b => exact ih b

end Logs

/-- One structural step of an events walk. -/
macro "logs_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Logs.getState
  | with_reducible exact Logs.answer
  | with_reducible apply Logs.ret
  | with_reducible apply Logs.stop
  | with_reducible apply Logs.set
  | with_reducible apply Logs.update
  | with_reducible apply Logs.lift
  | (with_reducible apply Logs.context; intro; rfl)
  | with_reducible refine Logs.bind ?_ (fun _ => ?_)
  | with_reducible apply Logs.branch
  | with_reducible refine Logs.loop _ _ _ (fun _ _ => ?_)
  | split)

namespace Logs

theorem task : Logs getCurrentTask := by unfold getCurrentTask; repeat' logs_step
theorem space : Logs getAddressSpace := by unfold getAddressSpace; repeat' logs_step
theorem process : Logs getProcess := by unfold getProcess; repeat' logs_step
theorem succeeds (err : Errno) : Logs (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' logs_step

theorem stackGrowth (task : Task) (access : AddressSpace.Access) (address length : Nat) :
    Logs ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor)
      task access address length) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first | with_reducible exact succeeds _ | logs_step

theorem accessFor (task : Task) (access : AddressSpace.Access) (address length : Nat) :
    Logs (checkUserAccessFor task access address length) := by
  unfold checkUserAccessFor
  repeat' first | with_reducible exact stackGrowth .. | logs_step

theorem access (a : AddressSpace.Access) (address length : Nat) :
    Logs (checkUserAccess a address length) := by
  unfold checkUserAccess
  repeat' first | with_reducible exact accessFor .. | logs_step

theorem readBytes (address : BitVec 64) (count : Nat) : Logs (readUserBytes address count) := by
  unfold readUserBytes
  repeat' first
    | with_reducible exact access ..
    | with_reducible exact succeeds _
    | with_reducible exact space
    | logs_step

theorem read32 (address : BitVec 64) : Logs (readUser32 address) := by
  unfold readUser32
  repeat' first | with_reducible exact readBytes .. | logs_step

theorem read64 (address : BitVec 64) : Logs (readUser64 address) := by
  unfold readUser64
  repeat' first | with_reducible exact readBytes .. | logs_step

theorem scalar (n : Nat) (address : BitVec 64) (value : BitVec (8 * n)) :
    Logs ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n address value) := by
  unfold_writeUserScalar; unfold LinuxUser.Syscalls.failStore
  repeat' first
    | with_reducible exact access ..
    | with_reducible exact succeeds _
    | logs_step

theorem write32 (address : BitVec 64) (value : BitVec 32) : Logs (writeUser32 address value) :=
  scalar 4 address value

/-! ### The kernel's futex wake and the exit cleanup -/

/-- The waiters a wake selects are read from the answers only (`LinuxLemmas.Futex`, lean-x86). -/
theorem waiterChoice (eligible : List Tid) (count : Nat) : Logs (Futex.WaiterChoice.read eligible count) :=
  fun ran => LinuxLemmas.Futex.waiterChoice_events ran

theorem kernelWakeChoice : Logs Futex.KernelWakeChoice.read :=
  fun ran => LinuxLemmas.Futex.kernelWakeChoice_events ran

theorem wake (key : FutexKey) (count : Nat) (bitset : BitVec 32) :
    Logs (Futex.wake key count bitset) := by
  unfold Futex.wake
  repeat' first
    | with_reducible exact waiterChoice _ _
    | logs_step

theorem wakeAt (address : BitVec 64) : Logs (Futex.wakeAt address) := by
  unfold Futex.wakeAt
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.checkBacking))))
  repeat' first
    | with_reducible exact kernelWakeChoice
    | with_reducible exact wake ..
    | with_reducible exact task
    | logs_step

theorem handleDeath (caller : Tid) (address : BitVec 64) (pi pending : Bool) :
    Logs ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath)
      caller address pi pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.handleDeath))))
  repeat' first
    | with_reducible exact wakeAt _
    | with_reducible exact read32 _
    | with_reducible exact write32 ..
    | logs_step

theorem robustWalk (caller : Tid) (head offset pending : BitVec 64) (fuel : Nat)
    (tagged : BitVec 64) :
    Logs ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk)
      caller head offset pending fuel tagged) := by
  induction fuel generalizing tagged with
  | zero =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    exact ret _
  | succ fuel ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    repeat' first
      | with_reducible exact ih _
      | with_reducible exact handleDeath ..
      | with_reducible exact read64 _
      | logs_step

theorem cleanup (tid : Tid) (task : Task) (shared : Bool) : Logs (Exit.cleanup tid task shared) := by
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible exact robustWalk ..
    | with_reducible exact handleDeath ..
    | with_reducible exact wakeAt _
    | with_reducible exact read64 _
    | with_reducible exact write32 ..
    | logs_step

end Logs

/-! ## Calm steps from a kernel frame -/

variable {T : FileTableId}

/-- A step that only reads and leaves the events is calm. -/
theorem Calm.of_reads {α : Type} {op : SysM α} (reads : Reads op) (logs : Logs op) : Calm T op := by
  intro ctx v last fit ran
  rw [reads ran]
  exact ⟨fit, .refl _, .of_eq (logs ran)⟩

/-- A store's edits (copy-on-write pages and the backing store) keep the fields `Keeps` and the
selection read. -/
theorem store_fields {k u : KernelData} (edits : KernelFrame.StoreEdits k u) :
    u.drivers.nsmRequests = k.drivers.nsmRequests ∧ u.fileTables = k.fileTables ∧ u.openFiles = k.openFiles ∧
      u.drivers.kvm = k.drivers.kvm ∧ u.tasks = k.tasks ∧ u.current = k.current := by
  induction edits with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | page copied =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at copied
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copied
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | backing => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | trans _ _ ab bc =>
    exact ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, bc.2.2.1.trans ab.2.2.1,
      bc.2.2.2.1.trans ab.2.2.2.1, bc.2.2.2.2.1.trans ab.2.2.2.2.1,
      bc.2.2.2.2.2.trans ab.2.2.2.2.2⟩

theorem Keeps.store {k u : KernelData} (edits : KernelFrame.StoreEdits k u) :
    Keeps T k u ∧ u.current = k.current := by
  obtain ⟨nsm, tables, files, kvm, tasks, current⟩ := store_fields edits
  exact ⟨.of_eq nsm tables files (by rw [kvm]) tasks, current⟩

/-! ## The cleanup stage -/

/-- A futex wake changes one waiter's phase. -/
theorem wakeWaiter_fields (k : KernelData) (tid : Tid) :
    ∃ f : Task → Task, (∀ t, (f t).fileTable = t.fileTable ∧ (f t).process = t.process) ∧
      (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid =
        k.modifyTask tid f := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine ⟨_, fun t => ?_, rfl⟩
  try dsimp only
  split <;> exact ⟨rfl, rfl⟩

/-- What the cleanup keeps from the kernel `k` it starts in, with any property `Q` closed under
stores and wakes. -/
def CleanKept (T : FileTableId) (k : KernelData) (Q : KernelData → Prop) (g : KernelData) : Prop :=
  Fit T g ∧ Keeps T k g ∧ g.current = k.current ∧ Q g

/-- The robust-list and clear-child-TID cleanup is calm, and keeps a property `Q` that stores and
futex wakes keep. -/
theorem Calm.cleanup_keeps (Q : KernelData → Prop)
    (stores : ∀ {k u}, Q k → KernelFrame.StoreEdits k u → Q u)
    (wakes : ∀ {k : KernelData} (tid : Tid), Q k →
      Q ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid))
    (tid : Tid) (task : Task) (shared : Bool) {ctx : Context} {v : Unit} {last : Context}
    (fit : Fit T ctx.kernel) (held : Q ctx.kernel)
    (ran : (Exit.cleanup tid task shared).run ctx = .ok (v, last)) :
    Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last ∧
      last.kernel.current = ctx.kernel.current ∧ Q last.kernel := by
  have ops : Quiet.ExitCleanup.Operations (CleanKept T ctx.kernel Q) := by
    refine ⟨fun ⟨fit, keeps, current, q⟩ edits => ?_, fun {g} tid' ⟨fit, keeps, current, q⟩ => ?_⟩
    · obtain ⟨step, same⟩ := Keeps.store (T := T) edits
      exact ⟨fit.same step same, keeps.trans step, same.trans current, stores q edits⟩
    · obtain ⟨f, kept, eq⟩ := wakeWaiter_fields g tid'
      have step : Keeps T g (g.modifyTask tid' f) := Keeps.modifyTask g tid' f (fun t => (kept t).1)
      have same : (g.modifyTask tid' f).current = g.current := rfl
      refine ⟨?_, ?_, ?_, wakes tid' q⟩ <;> rw [eq]
      · exact fit.same step same
      · exact keeps.trans step
      · exact same.trans current
  obtain ⟨fit', keeps, current, q⟩ :=
    @Quiet.ExitCleanup.cleanup _ ops tid task shared ctx last v
      ⟨fit, .refl _, rfl, held⟩ ran
  exact ⟨fit', keeps, .of_eq (Logs.cleanup tid task shared ran), current, q⟩

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
