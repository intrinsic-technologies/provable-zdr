import ProvableZdr.Gate.Proof.Sub.ChildFit.Exit
import ProvableZdr.Gate.LinuxLemmas.UserMemory
import ProvableZdr.Gate.LinuxLemmas.Futex

/-!
# The exit stages under `Fit`

`Machine.ChildExit` walks the exit code for its kernel frame (`Departs`). This file walks the same
code for the rest of `Keeps` and for the events.

* `Still op`: no successful run of `op` changes the NSM log, the descriptor tables, the KVM state
  (`Rest`) or the events. The cleanup stage (robust list, clear-child-TID store, futex wakes) is
  `Still`.
* `Side T k u`: the NSM log, table `T` and the VMs stay. With `Departs` it gives `Keeps`.
* `stage_side`: one exit stage (`Exit.advance`) from a `Fit` kernel whose selected task is outside
  init's group and parents no group keeps `Side`, appends only silent events and leaves no task
  selected.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildFit
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

variable {T : FileTableId}

/-! ## Memory and futex updates keep `Rest` -/

namespace Rest

theorem cow_page (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    Rest k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact .refl k
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨sp, _, ⟨mapping, b⟩, _, eq⟩ := h
    cases eq
    exact ⟨rfl, rfl, rfl⟩

theorem cow_pages (k : KernelData) (sid : AddressSpaceId) (address count : Nat) :
    Rest k (k.copyFilePages sid address count) := by
  have go (page pages : Nat) (base : KernelData) :
      Rest base (KernelData.copyFilePages.go sid base page pages) := by
    induction pages generalizing page base with
    | zero => exact .refl _
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact Rest.refl _ | exact (cow_page _ _ _).trans (ih _ _) | split
  unfold KernelData.copyFilePages
  split <;> first | exact Rest.refl _ | apply go

theorem copy {k next : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some next) :
    Rest k next := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task, _, space, _, b, _, rfl⟩ := ok
  exact (cow_pages k task.space addr bytes.length).trans ⟨rfl, rfl, rfl⟩

theorem copy_if {k next : KernelData} {c : Prop} [Decidable c] {addr bytes}
    (ok : (if c then k.copyToUser addr bytes else none) = some next) : Rest k next := by
  split at ok
  · exact copy ok
  · cases ok

theorem failedStore (k : KernelData) (addr n : Nat) : Rest k (k.failedStore addr n) := by
  unfold KernelData.failedStore
  split <;> try exact .refl _
  split <;> try exact .refl _
  dsimp only
  split <;> try exact .refl _
  apply List.foldlRecOn (motive := Rest k) _ _ (.refl _)
  exact fun state prev page _ => prev.trans (cow_page state _ page)

theorem futexLookup {k next : KernelData} {task : Task} {address : BitVec 64} {shared : Bool}
    {key : FutexKey} (found : Futex.lookup? k task address shared = some (key, next)) :
    Rest k next := by
  unfold Futex.lookup? at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
  obtain ⟨_, _, h⟩ := found
  cases shared with
  | true => cases h; exact .refl _
  | false =>
    simp only [Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h
    obtain ⟨sp, _, mapping, _, _, _, _, _, h⟩ := h
    cases kind : mapping.kind <;> simp only [kind, Option.bind_eq_some_iff, Option.some.injEq] at h
    all_goals first
      | contradiction
      | (obtain ⟨_, _, eq⟩ := h; cases eq; exact .refl _)
      | skip
    split at h
    · split at h
      · rw [Option.bind_eq_some_iff] at h
        obtain ⟨u, copy, eq⟩ := h
        cases eq
        simpa [copy] using cow_page k task.space (address.toNat / BackingStore.pageSize)
      · cases h; exact .refl _
    · rw [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, eq⟩ := h; cases eq; exact .refl _

theorem wakeWaiter (k : KernelData) (tid : Tid) :
    Rest k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  exact ⟨rfl, rfl, rfl⟩

end Rest

/-! ## The walker -/

/-- No successful run changes the NSM log, the descriptor tables, the KVM state or the events. -/
def Still {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last : Context} {v : α}, op.run ctx = .ok (v, last) →
    Rest ctx.kernel last.kernel ∧ last.events = ctx.events

namespace Still

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : Still a)
    (rest : ∀ x, Still (f x)) : Still (a >>= f) := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  obtain ⟨r1, e1⟩ := first left
  obtain ⟨r2, e2⟩ := rest x right
  exact ⟨r1.trans r2, e2.trans e1⟩

theorem ret {α : Type} (x : α) : Still (pure x : SysM α) := by
  rintro _ _ _ ⟨⟩; exact ⟨.refl _, rfl⟩

theorem stop {α : Type} (err : Stop) : Still (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem getState : Still (get : SysM Context) := by
  rintro _ _ _ ⟨⟩; exact ⟨.refl _, rfl⟩

theorem answer : Still readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran
  exact ⟨.refl _, rfl⟩

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α) (left : Still yes)
    (right : Still no) : Still (if c then yes else no) := by
  split <;> assumption

theorem update (f : KernelData → KernelData) (frame : ∀ k, Rest k (f k)) :
    Still (modifyKernel f) := by
  rintro ctx _ _ ⟨⟩
  exact ⟨frame ctx.kernel, rfl⟩

end Still

/-- One structural step of a `Still` walk. -/
macro "still_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Still.getState
  | with_reducible exact Still.answer
  | with_reducible apply Still.ret
  | with_reducible apply Still.stop
  | with_reducible refine Still.bind ?_ (fun _ => ?_)
  | with_reducible apply Still.branch
  | split)

/-- Carried from an earlier kernel: `op` keeps `Rest origin` and the events. -/
def StillFrom (origin : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last : Context} {v : α}, Rest origin ctx.kernel → op.run ctx = .ok (v, last) →
    Rest origin last.kernel ∧ last.events = ctx.events

namespace StillFrom

theorem of_still {k : KernelData} {α : Type} {op : SysM α} (still : Still op) : StillFrom k op :=
  fun prior ran => let ⟨r, e⟩ := still ran; ⟨prior.trans r, e⟩

theorem seq {k : KernelData} {α β : Type} {op : SysM α} {f : α → SysM β}
    (first : StillFrom k op) (next : ∀ v, StillFrom k (f v)) : StillFrom k (op >>= f) := by
  intro ctx last value prior ran
  obtain ⟨v, mid, read, rest⟩ := run_bind_ok ran
  obtain ⟨r1, e1⟩ := first prior read
  obtain ⟨r2, e2⟩ := next v r1 rest
  exact ⟨r2, e2.trans e1⟩

theorem getContext {k : KernelData} {α : Type} (f : Context → SysM α)
    (next : ∀ ctx, Rest k ctx.kernel → StillFrom k (f ctx)) : StillFrom k (get >>= f) :=
  fun {ctx _ _} prior ran =>
    next ctx prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem set {k u : KernelData} (frame : Rest k u) : StillFrom k (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact ⟨frame, rfl⟩

theorem update {k : KernelData} (f : KernelData → KernelData) (frame : ∀ g, Rest g (f g)) :
    StillFrom k (modifyKernel f) := of_still (Still.update f frame)

theorem branch {k : KernelData} {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : StillFrom k yes) (right : StillFrom k no) : StillFrom k (if c then yes else no) := by
  split <;> assumption

theorem still {α : Type} {op : SysM α} (carried : ∀ k, StillFrom k op) : Still op :=
  fun {ctx _ _} ran => carried ctx.kernel (.refl _) ran

end StillFrom

namespace Still

theorem task : Still getCurrentTask := by unfold getCurrentTask; repeat' still_step
theorem space : Still getAddressSpace := by unfold getAddressSpace; repeat' still_step
theorem succeeds (err : Errno) : Still (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' still_step

theorem access (a : AddressSpace.Access) (addr count : Nat) :
    Still (checkUserAccess a addr count) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible apply succeeds
    | (rintro _ _ _ ⟨⟩; exact ⟨.refl _, rfl⟩)
    | still_step

theorem readBytes (addr : BitVec 64) (count : Nat) : Still (readUserBytes addr count) := by
  unfold readUserBytes
  repeat' first
    | with_reducible apply access
    | with_reducible apply succeeds
    | with_reducible exact space
    | still_step

theorem read32 (address : BitVec 64) : Still (readUser32 address) := by
  unfold readUser32
  repeat' first | with_reducible apply readBytes | still_step

theorem read64 (address : BitVec 64) : Still (readUser64 address) := by
  unfold readUser64
  repeat' first | with_reducible apply readBytes | still_step

end Still

/-- One structural step of a `Still` walk carried from an earlier kernel. -/
macro "still_from_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact StillFrom.of_still Still.answer
  | with_reducible exact StillFrom.of_still Still.task
  | with_reducible exact StillFrom.of_still Still.space
  | with_reducible apply StillFrom.of_still (Still.ret _)
  | with_reducible apply StillFrom.of_still (Still.stop _)
  | with_reducible apply StillFrom.of_still (Still.access ..)
  | with_reducible apply StillFrom.of_still (Still.succeeds _)
  | with_reducible refine StillFrom.getContext _ (fun _ saved => ?_)
  | with_reducible apply StillFrom.branch
  | with_reducible refine StillFrom.seq ?_ (fun _ => ?_)
  | split)

namespace Still

theorem write32 (address : BitVec 64) (value : BitVec 32) : Still (writeUser32 address value) := by
  apply StillFrom.still
  intro k
  unfold writeUser32; unfold_writeUserScalar; unfold LinuxUser.Syscalls.failStore
  repeat' first
    | (apply StillFrom.set; exact Rest.trans (by assumption) (Rest.copy_if (by assumption)))
    | with_reducible exact StillFrom.update _ (fun g => Rest.failedStore g _ _)
    | still_from_step

/-- The waiters a wake selects are read from the answers only (`LinuxLemmas.Futex`, lean-x86). -/
theorem waiterChoice (eligible : List Tid) (count : Nat) : Still (Futex.WaiterChoice.read eligible count) := by
  intro ctx last v ran
  rw [LinuxLemmas.Futex.waiterChoice_kernel ran, LinuxLemmas.Futex.waiterChoice_events ran]
  exact ⟨.refl _, rfl⟩

theorem kernelWakeChoice : Still Futex.KernelWakeChoice.read := by
  intro ctx last v ran
  rw [LinuxLemmas.Futex.kernelWakeChoice_kernel ran, LinuxLemmas.Futex.kernelWakeChoice_events ran]
  exact ⟨.refl _, rfl⟩

theorem futexWake (key : FutexKey) (count : Nat) (bitset : BitVec 32) :
    Still (Futex.wake key count bitset) := by
  have woken (selected : List Tid) : Still (modifyKernel fun kernel =>
      selected.foldl (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) kernel) := by
    refine update _ (fun k => ?_)
    apply List.foldlRecOn (motive := Rest k) _ _ (.refl _)
    exact fun state prev tid _ => prev.trans (Rest.wakeWaiter state tid)
  unfold Futex.wake
  repeat' first
    | with_reducible exact waiterChoice _ _
    | with_reducible exact woken _
    | still_step

theorem futexBacking (space : AddressSpace) (address : BitVec 64) :
    Still ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.checkBacking)
      space address) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.checkBacking))))
  repeat' still_step

theorem futexWakeAt (address : BitVec 64) : Still (Futex.wakeAt address) := by
  apply StillFrom.still
  intro k
  unfold Futex.wakeAt
  repeat' first
    | (apply StillFrom.set; exact Rest.trans (by assumption) (Rest.futexLookup (by assumption)))
    | with_reducible exact StillFrom.of_still (futexWake ..)
    | with_reducible exact StillFrom.of_still kernelWakeChoice
    | with_reducible exact StillFrom.of_still (futexBacking ..)
    | still_from_step

theorem handleDeath (caller : Tid) (address : BitVec 64) (pi pending : Bool) :
    Still ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath)
      caller address pi pending) := by
  apply StillFrom.still
  intro k
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.handleDeath))))
  repeat' first
    | with_reducible exact StillFrom.of_still (futexWakeAt _)
    | with_reducible exact StillFrom.of_still (read32 _)
    | with_reducible exact StillFrom.of_still (write32 ..)
    | still_from_step

theorem robustWalk (caller : Tid) (head offset pending : BitVec 64) (fuel : Nat)
    (tagged : BitVec 64) :
    Still ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk)
      caller head offset pending fuel tagged) := by
  apply StillFrom.still
  intro k
  induction fuel generalizing tagged with
  | zero =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    exact StillFrom.of_still (ret _)
  | succ fuel ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    repeat' first
      | with_reducible exact ih _
      | with_reducible exact StillFrom.of_still (handleDeath ..)
      | with_reducible exact StillFrom.of_still (read64 _)
      | still_from_step

theorem cleanup (tid : Tid) (task : Task) (shared : Bool) : Still (Exit.cleanup tid task shared) := by
  apply StillFrom.still
  intro k
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible exact StillFrom.of_still (robustWalk ..)
    | with_reducible exact StillFrom.of_still (handleDeath ..)
    | with_reducible exact StillFrom.of_still (futexWakeAt _)
    | with_reducible exact StillFrom.of_still (read64 _)
    | with_reducible exact StillFrom.of_still (write32 ..)
    | still_from_step

theorem checkInitExit (k : KernelData) (pid : ProcessId) :
    Still ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit) k pid) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.checkInitExit))))
  unfold liftRequire
  repeat' still_step

end Still

/-! ## The notification stage keeps `Rest` -/

namespace Rest

open LinuxUserProofs.VM in
theorem retire (k : KernelData) (tid : Tid) (pid : ProcessId) :
    Rest k (retireExitTask k tid pid) := by
  have signal : Rest k (k.retireSignalTarget pid tid) := by
    unfold KernelData.retireSignalTarget
    split
    · exact .refl _
    · exact ⟨rfl, rfl, rfl⟩
  have leader (v : KernelData) : Rest v (v.rememberLeader pid) := by
    unfold KernelData.rememberLeader
    simp only [Id.run]
    split <;> first | exact .refl _ | exact ⟨rfl, rfl, rfl⟩
  unfold retireExitTask
  split
  · exact (signal.trans (leader _)).trans ⟨rfl, rfl, rfl⟩
  · exact signal.trans ⟨rfl, rfl, rfl⟩

theorem prepared {k u : KernelData} {pid : ProcessId} {queue : Bool}
    (ran : k.prepareParentNotification pid = .ok (u, queue)) : Rest k u := by
  unfold KernelData.prepareParentNotification at ran
  dsimp only [pure, bind, Except.bind] at ran
  repeat' first
    | contradiction
    | (cases ran
       first
        | exact .refl _
        | exact ⟨rfl, rfl, rfl⟩
        | (split <;> first | exact .refl _ | exact ⟨rfl, rfl, rfl⟩))
    | split at ran

/-- A group's exit publication: the kernel keeps `Rest`, and its one event (if any) is the
group's exit status. -/
theorem finished {k u : KernelData} {pid : ProcessId} {status notify : ExitStatus}
    {events : List Event} (ran : k.finishProcess pid status notify = .ok (u, events)) :
    Rest k u ∧ Silent events := by
  unfold KernelData.finishProcess at ran
  dsimp only [pure, bind, Except.bind] at ran
  split at ran <;> try contradiction
  rename_i result run
  obtain ⟨v, queue⟩ := result
  have first : Rest k (k.modifyProcess pid fun p =>
      { p with groupExit := some status, leaderExitStatus := some notify }) := ⟨rfl, rfl, rfl⟩
  have second := prepared run
  cases queue <;> cases ran
  · exact ⟨first.trans second, .single (fun _ _ => nofun)⟩
  · exact ⟨(first.trans second).trans ⟨rfl, rfl, rfl⟩, .nil⟩

end Rest

/-! ## One stage -/

/-- The NSM log, table `T` and the VMs stay. -/
structure Side (T : FileTableId) (k u : KernelData) : Prop where
  nsm : u.drivers.nsmRequests = k.drivers.nsmRequests
  table : u.fileTable? T = k.fileTable? T
  vms : u.drivers.kvm.vms = k.drivers.kvm.vms

namespace Side

theorem refl (k : KernelData) : Side T k k := ⟨rfl, rfl, rfl⟩

theorem trans {a b c : KernelData} (ab : Side T a b) (bc : Side T b c) : Side T a c :=
  ⟨bc.nsm.trans ab.nsm, bc.table.trans ab.table, bc.vms.trans ab.vms⟩

theorem of_rest {k u : KernelData} (rest : Rest k u) : Side T k u :=
  ⟨rest.nsm, by simp only [KernelData.fileTable?, rest.tables], by rw [rest.kvm]⟩

theorem of_keeps {k u : KernelData} (keeps : Keeps T k u) : Side T k u :=
  ⟨keeps.nsm, keeps.table, keeps.vms⟩

/-- With the exit code's frame, `Keeps`. -/
theorem keeps {k u : KernelData} (side : Side T k u) (departs : Departs k u) : Keeps T k u :=
  .of_departs departs side.nsm side.table side.vms

end Side

theorem StillFrom.side {α : Type} {op : SysM α} {ctx last : Context} {v : α}
    (walk : StillFrom ctx.kernel op) (ran : op.run ctx = .ok (v, last)) :
    Side T ctx.kernel last.kernel ∧ Emits ctx last :=
  let ⟨rest, events⟩ := walk (.refl _) ran
  ⟨.of_rest rest, .of_eq events⟩

/-- The selected task is outside init's group and no group names it as its parent. -/
def Ready (k : KernelData) : Prop :=
  ∀ tid t, k.current = some tid → k.task? tid = some t →
    t.process ≠ .namespaceInit ∧ ∀ pid g, k.process? pid = some g → g.parentThread ≠ some tid

theorem Ready.of_lone {k : KernelData} {tid : Tid} {task : Task} (lone : Walk.Lone k tid task)
    (current : k.current = some tid) : Ready k := by
  intro other t selected found
  obtain rfl : other = tid := Option.some.inj (selected.symm.trans current)
  obtain rfl : t = task := Option.some.inj (found.symm.trans lone.found)
  exact ⟨lone.group, lone.parents⟩

theorem Ready.grow {k : KernelData} (ready : Ready k) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    Ready (StackGrowth.grow k id start count permissions kind) := by
  have quiet := Quiet.grow k id start count permissions kind
  intro tid t selected found
  obtain ⟨group, parents⟩ := ready tid t (quiet.current ▸ selected)
    (by simpa only [KernelData.task?, quiet.tasks] using found)
  exact ⟨group, fun pid g got =>
    parents pid g (by simpa only [KernelData.process?, quiet.processes] using got)⟩

set_option maxHeartbeats 800000 in
/-- One exit stage of the selected task from a `Fit` kernel: `Side`, and only silent events. The
cleanup stage is `Still`, the release stage is `release_departed`, and the notification stage
publishes at most the group's exit status. -/
theorem stage_side {ctx last : Context} {work : Task.ExitWork} {clear : Option Bool}
    {out : Outcome} (fit : Fit T ctx.kernel) (ready : Ready ctx.kernel)
    (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    Side T ctx.kernel last.kernel ∧ Emits ctx last := by
  unfold Exit.advance at ran
  obtain ⟨tid, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  obtain ⟨task, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  have found : ctx.kernel.task? tid = some task := by
    simpa [KernelData.currentTask?, selected] using cur
  have child : tid ≠ pid1 := fit.cur tid selected
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  cases stage : work.stage with
  | cleanup =>
    rw [stage] at ran
    dsimp only at ran
    refine StillFrom.side ?_ ran
    repeat' first
      | with_reducible exact StillFrom.of_still (Still.write32 ..)
      | with_reducible exact StillFrom.of_still (Still.cleanup ..)
      | (refine StillFrom.update _ (fun g => ?_); exact ⟨rfl, rfl, rfl⟩)
      | still_from_step
  | release =>
    rw [stage] at ran
    dsimp only at ran
    -- lean-x86 installs the release with `setReleased`: the old `setKernelAndEmit` of
    -- `releaseDepartedE` from a kernel with the state's sockets (`LinuxLemmas.Close`).
    rw [← bind_assoc] at ran
    obtain ⟨_, mid, emitted, rest⟩ := run_bind_ok ran
    rw [releasedDeparted_run] at emitted
    all_goals try rfl
    cases rest
    suffices both : Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last from
      ⟨.of_keeps both.2.1, both.2.2⟩
    refine CalmFrom.emit _ (fun _ u es released => ?_) fit fit (.refl _) emitted
    have keeps : Keeps T ctx.kernel
        ({ ctx.kernel.modifyTask tid (fun t =>
          { t with phase := .exiting { work with stage := .notify } }) with current := none }) :=
      (Keeps.modifyTask ctx.kernel tid
        (fun t => { t with phase := .exiting { work with stage := .notify } }) (fun _ => rfl)).trans
        (Keeps.of_eq rfl rfl rfl rfl rfl)
    obtain ⟨g, k, _, s⟩ := release_departed (fit.uncurrent keeps rfl) (fit.table selected found)
      released
    exact ⟨g, keeps.trans k, s⟩
  | notify =>
    rw [stage] at ran
    dsimp only at ran
    obtain ⟨group, parents⟩ := ready tid task selected found
    have childless : (VM.retireExitTask ctx.kernel tid task.process).childrenOf tid = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      rintro ⟨pid, g⟩ member
      letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
      have hit : (VM.retireExitTask ctx.kernel tid task.process).process? pid = some g :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
      obtain ⟨g0, was, same⟩ := (Departs.retired ctx.kernel tid task.process child).2 pid g hit
      have outside := parents pid g0 was
      rw [← same] at outside
      simp [outside]
    obtain ⟨kernel, c3, reparented, rest⟩ := run_bind_ok ran
    have plain := Walk.reparent_run (VM.retireExitTask ctx.kernel tid task.process) tid task ctx
      group childless
    obtain ⟨eq3, eq4⟩ : kernel = VM.retireExitTask ctx.kernel tid task.process ∧ c3 = ctx := by
      have both := reparented.symm.trans plain
      injection both with both
      injection both with first second
      exact ⟨first, second⟩
    rw [eq3, eq4] at rest
    clear eq3 eq4 reparented plain
    have retired := Rest.retire ctx.kernel tid task.process
    split at rest
    · obtain ⟨_, c4, set, tail⟩ := run_bind_ok rest
      cases set
      cases tail
      exact ⟨.of_rest retired, .of_eq rfl⟩
    · obtain ⟨_, c4, checked, more⟩ := run_bind_ok rest
      obtain ⟨_, e4⟩ := Still.checkInitExit _ _ checked
      split at more
      · obtain ⟨pair, c5, finished, more⟩ := run_bind_ok more
        obtain ⟨_, c6, set, tail⟩ := run_bind_ok more
        cases set
        cases tail
        obtain ⟨final, events⟩ := pair
        have done := Walk.run_liftM_gap finished
        rw [done] at finished
        cases finished
        obtain ⟨r5, quiet⟩ := Rest.finished done
        exact ⟨.of_rest (retired.trans r5), events, by rw [← e4], quiet⟩
      · first
          | cases more
          | (obtain ⟨_, _, bad, _⟩ := run_bind_ok more; cases bad)

/-- A body run under stack growth, from a kernel with a fact that growth keeps. -/
theorem growing_side {α : Type} {P : KernelData → Prop} {body : SysM α}
    (grows : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keep : ∀ {ctx last : Context} {v : α}, P ctx.kernel → body.run ctx = .ok (v, last) →
      Side T ctx.kernel last.kernel ∧ Emits ctx last)
    {ctx last : Context} {v : α} (holds : P ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (v, last)) :
    Side T ctx.kernel last.kernel ∧ Emits ctx last := by
  obtain ⟨origin, hOrigin⟩ : ∃ origin, origin = ctx.kernel := ⟨_, rfl⟩
  rw [← hOrigin]
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  have start : P ctx.kernel ∧ Side T origin ctx.kernel := by
    subst hOrigin; exact ⟨holds, .refl _⟩
  clear hOrigin
  generalize ctx.kernel = state at ran start
  generalize ctx.answers = answers at ran
  clear fuelEq holds
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ ⟨grows _ _ _ _ _ _ start.1,
          start.2.trans (.of_keeps (Calm.grow_frame (T := T) ..).1)⟩ _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      obtain ⟨s, e⟩ := keep start.1 accepted
      exact ⟨start.2.trans s, e⟩
    · contradiction

/-- One exit stage under stack growth (`Syscalls.advanceExit`). -/
theorem exit_side {ctx last : Context} {work : Task.ExitWork} {out : Outcome}
    (fit : Fit T ctx.kernel) (ready : Ready ctx.kernel)
    (ran : (advanceExit work).run ctx = .ok (out, last)) :
    Side T ctx.kernel last.kernel ∧ Emits ctx last := by
  unfold advanceExit at ran
  exact growing_side (P := fun k => Fit T k ∧ Ready k)
    (fun k id start count permissions kind held =>
      ⟨held.1.same (Calm.grow_frame (T := T) k id start count permissions kind).1
        (Calm.grow_frame (T := T) k id start count permissions kind).2,
        held.2.grow id start count permissions kind⟩)
    (fun held step => stage_side held.1 held.2 step) ⟨fit, ready⟩ ran

/-- A body whose successful run keeps the NSM log and appends only silent events gives a result
with no socket output and the NSM log kept. -/
theorem quiet_of {k : KernelData} {answers : List Answer} {cpu : CpuInfo} {body : SysM Outcome}
    {r : Result}
    (frame : ∀ {v : Outcome} {last : Context},
      body.run { kernel := k, answers := answers, cpu := cpu } = .ok (v, last) →
      last.kernel.drivers.nsmRequests = k.drivers.nsmRequests ∧ Emits { kernel := k, answers := answers, cpu := cpu } last)
    (done : runOutcome k answers body cpu = .ok r) :
    r.events.filterMap installed.vsock.output = [] ∧ r.kernel.drivers.nsmRequests = k.drivers.nsmRequests := by
  unfold runOutcome at done
  cases eq : body.run { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    obtain ⟨nsm, more, events, quiet⟩ := frame eq
    have result : r = { outcome := out, kernel := ctx.kernel, events := ctx.events } := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at done
      · cases done; rfl
    subst result
    refine ⟨?_, nsm⟩
    dsimp only
    rw [events]
    exact quiet.output

/-- The exit-stage conjunct of `GateChildHandlers` for a task selected in a `Fit`, `Ready` kernel. -/
theorem exit_quiet {k : KernelData} {answers : List Answer} {cpu : CpuInfo} {work : Task.ExitWork}
    {r : Result} (fit : Fit T k) (ready : Ready k)
    (done : runOutcome k answers (advanceExit work) cpu = .ok r) :
    r.events.filterMap installed.vsock.output = [] ∧ r.kernel.drivers.nsmRequests = k.drivers.nsmRequests :=
  quiet_of (fun ran => let ⟨side, emits⟩ := exit_side fit ready ran; ⟨side.nsm, emits⟩) done

end ProvableZdr.Gate.Proof.Sub.ChildFit
