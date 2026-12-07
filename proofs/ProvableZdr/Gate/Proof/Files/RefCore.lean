import ProvableZdr.Gate.Proof.Files.RefWalk
import ProvableZdr.Gate.LinuxLemmas.UserMemory
import ProvableZdr.Gate.LinuxLemmas.Futex

/-! # Core `RefKept` relation and `RefWalk` monad combinators

Defines `RefKept k u` (identical `fileSystem.metadata` and preserved `defaultActions`),
its `RefWalk.{Action, From, Yields, Ends}` combinators + tactic macros, and reusable
lemmas for `KernelData` pure updates and shared `SysM` user-memory / time / futex operations. -/

namespace ProvableZdr.Gate.Proof.Files.Ref
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem RefKept.modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (keep : ∀ p, (f p).signalActions = p.signalActions) : RefKept k (k.modifyProcess pid f) := by
  unfold KernelData.modifyProcess; exact RefKept.of_fields


theorem RefKept.eraseProcess (k : KernelData) (pid : ProcessId) :
    RefKept k { k with processes := k.processes.erase pid } := by
  exact RefKept.of_fields


theorem RefKept.reapProcess (k : KernelData) (pid : ProcessId) : RefKept k (k.reapProcess pid) := by
  unfold KernelData.reapProcess; exact RefKept.of_fields


theorem RefKept.clearUnkillable (k : KernelData) (pid : ProcessId) :
    RefKept k (k.clearUnkillable pid) := by
  unfold KernelData.clearUnkillable
  split
  · exact RefKept.modifyProcess k pid _ (fun _ => rfl)
  · exact RefKept.refl k

theorem RefKept.wakeForSignal (k : KernelData) (pid : ProcessId) (t : Tid) (sig : Nat) :
    RefKept k (k.wakeForSignal pid t sig).1 := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' (try dsimp only); first
    | exact RefKept.refl _
    | exact RefKept.of_fields
    | exact RefKept.modifyProcess _ _ _ (fun _ => rfl)
    | split

theorem RefKept.rememberLeader (k : KernelData) (pid : ProcessId) :
    RefKept k (k.rememberLeader pid) := by
  unfold KernelData.rememberLeader
  dsimp only [Id.run, pure, bind]
  split
  · exact RefKept.modifyProcess k pid _ (fun _ => rfl)
  · exact RefKept.refl k

theorem RefKept.reparentChildren (k : KernelData) (cs : List ProcessId) (adopter : Option Tid)
    (ext : ExternalParent := .unknown) :
    RefKept k (k.reparentChildren cs adopter ext) := by
  unfold KernelData.reparentChildren
  apply List.foldlRecOn (motive := RefKept k) cs _ (b := k) (RefKept.refl k)
  intro u ih pid _
  exact ih.trans (RefKept.modifyProcess u pid _ (fun _ => rfl))

theorem RefKept.retireSignalTarget (k : KernelData) (pid : ProcessId) (tid : Tid) :
    RefKept k (k.retireSignalTarget pid tid) := by
  unfold KernelData.retireSignalTarget
  dsimp only [Id.run, pure, bind]
  split
  · exact RefKept.refl k
  · exact RefKept.modifyProcess k pid _ (fun _ => rfl)

theorem RefKept.retargetSignals (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    RefKept k (k.retargetSignals tid task mask) := by
  have loop {α : Type} (xs : List α) (p : BitVec 64 × KernelData)
      (f : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
      (each : ∀ x v, match f x v with | .done w | .yield w => RefKept v.2 w.2) :
      RefKept p.2 (forIn xs p f).2 := by
    induction xs generalizing p with
    | nil => exact RefKept.refl _
    | cons x xs ih =>
      rw [List.forIn_cons]
      have h := each x p
      cases eq : f x p with
      | done v => rw [eq] at h; exact h
      | yield v => rw [eq] at h; exact h.trans (ih v)
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact RefKept.refl _
  · exact loop _ (_, k) _ fun ⟨id, other⟩ ⟨bits, kernel⟩ => by
      dsimp only
      by_cases h0 : (bits == 0) = true
      · simp only [h0, ite_true]; exact RefKept.refl _
      · simp only [h0, Bool.false_eq_true, ite_false]
        by_cases h1 : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true
        · simp only [h1, ite_true]; exact RefKept.of_fields
        · simp only [h1, Bool.false_eq_true, ite_false]; exact RefKept.refl _

theorem RefKept.beginThread (k : KernelData) (tid : Tid) (task : Task) (status : ExitStatus)
    (pf : Bool := true) : RefKept k (Exit.beginThread k tid task status pf) := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact RefKept.refl _
  · refine (RefKept.retargetSignals k tid task (~~~task.blockedSignals)).trans ?_
    let k1 := (k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid fun t =>
      Rseq.clear { t with
        phase := .exiting ⟨status, .cleanup,
          match task.phase with | .starting _ addr => some addr | _ => none,
          task.heldWait, pf⟩,
        pendingSignals := [] }
    have h1 : RefKept (k.retargetSignals tid task (~~~task.blockedSignals)) k1 := RefKept.of_fields
    change RefKept _ (if (!k1.onlyLiveThread tid task.process) = true then k1 else
      k1.modifyProcess task.process fun group => { group with groupExit := group.groupExit <|> some status })
    split
    · exact h1
    · exact h1.trans (RefKept.modifyProcess k1 task.process _ (fun _ => rfl))

theorem RefKept.fillHoles (k : KernelData) (file indices) :
    RefKept k (k.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := RefKept k) indices _ (b := k) (RefKept.refl k)
  intro u ih _ _
  dsimp only
  split
  · rename_i size pages found
    split
    · exact ih
    · refine ih.trans (RefKept.of_both rfl (fun ⟨old, vs⟩ => ⟨?_, vsock_of_sockets rfl vs⟩))
      have present : file ∈ u.fileSystem.contents :=
        Std.TreeMap.mem_iff_isSome_getElem?.mpr (by
          rw [← Std.TreeMap.get?_eq_getElem?, found]; rfl)
      exact ⟨tree_contents_insert old.tree present _, old.cwd, old.opened, old.spaces, old.execs⟩
  · exact ih


theorem RefKept.syncFile (k : KernelData) (file) : RefKept k (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  generalize hfill : KernelData.fillHoles k file = g
  have hk : ∀ l, RefKept k (g l) := fun l => hfill ▸ RefKept.fillHoles k file l
  split
  · exact RefKept.refl _
  · split
    · exact (hk _).trans (RefKept.spacesMap _ _ (fun _ _ => rfl) (fun _ _ => rfl))
    · exact hk _

theorem RefKept.writeFile (k : KernelData) (file pos data) : RefKept k (k.writeFile file pos data) := by
  unfold KernelData.writeFile
  split
  · exact RefKept.refl _
  · split
    · rename_i found
      exact (RefKept.setContents k found _ _).trans (RefKept.syncFile _ _)
    · rename_i found
      exact RefKept.setContents' k found _
    · exact RefKept.refl _

/-! ## `RefWalk` monad combinators and tactics -/

namespace RefWalk

def Action {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, op.run ctx = .ok (v, last) → RefKept ctx.kernel last.kernel

def From (origin : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, RefKept origin ctx.kernel → op.run ctx = .ok (v, last) →
    RefKept origin last.kernel

def NoRestore (out : Outcome) : Prop :=
  ∀ ctx fp, out ≠ .restores ctx fp

def Yields (op : SysM Outcome) : Prop :=
  ∀ {ctx last out}, op.run ctx = .ok (out, last) → RefKept ctx.kernel last.kernel ∧ NoRestore out

def Ends (origin : KernelData) (op : SysM Outcome) : Prop :=
  ∀ {ctx last out}, RefKept origin ctx.kernel → op.run ctx = .ok (out, last) →
    RefKept origin last.kernel ∧ NoRestore out

theorem Action.ret {α : Type} (v : α) : Action (pure v : SysM α) := by
  rintro _ _ _ ⟨⟩; exact RefKept.refl _

theorem Action.stop {α : Type} (err : Stop) : Action (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem Action.getContext : Action (get : SysM Context) := by
  rintro _ _ _ ⟨⟩; exact RefKept.refl _

theorem Action.answer : Action readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran; exact RefKept.refl _

theorem Action.bind {α β : Type} {a : SysM α} {f : α → SysM β}
    (ha : Action a) (hf : ∀ x, Action (f x)) : Action (a >>= f) := by
  intro ctx last v ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact (ha r1).trans (hf x r2)

theorem Action.map {α β : Type} (g : α → β) {a : SysM α} (ha : Action a) : Action (g <$> a) := by
  intro ctx last v ran
  rw [show (g <$> a) = (a >>= fun x => pure (g x)) from rfl] at ran
  exact Action.bind ha (fun _ => Action.ret _) ran

theorem Action.branch {α : Type} (c : Prop) [Decidable c] (y n : SysM α)
    (hy : Action y) (hn : Action n) : Action (if c then y else n) := by
  split <;> assumption

theorem Action.modifyKernel (f : KernelData → KernelData) (h : ∀ k, RefKept k (f k)) :
    Action (Syscalls.modifyKernel f) := by
  rintro ctx _ _ ⟨⟩; exact h ctx.kernel

theorem Action.setTime (ts : TimeState) : Action (Syscalls.setTime ts) :=
  Action.modifyKernel _ (fun _ => RefKept.of_fields)

theorem Action.liftM_except {α : Type} (e : Except Stop α) : Action (liftM e : SysM α) := by
  cases e with
  | error err => rintro _ _ _ ⟨⟩
  | ok a => rintro _ _ _ ⟨⟩; exact RefKept.refl _

macro "ref_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact RefWalk.Action.getContext
  | with_reducible exact RefWalk.Action.answer
  | with_reducible apply RefWalk.Action.ret
  | with_reducible apply RefWalk.Action.stop
  | with_reducible refine RefWalk.Action.bind ?_ (fun _ => ?_)
  | with_reducible apply RefWalk.Action.branch
  | split)

theorem Action.current : Action getCurrent := by unfold getCurrent; repeat' ref_step
theorem Action.task : Action getCurrentTask := by unfold getCurrentTask; repeat' ref_step
theorem Action.space : Action getAddressSpace := by unfold getAddressSpace; repeat' ref_step
theorem Action.process : Action getProcess := by unfold getProcess; repeat' ref_step
theorem Action.table : Action getFileTable := by unfold getFileTable; repeat' ref_step
theorem Action.entry : Action getSyscallEntry := by
  unfold getSyscallEntry; repeat' first | with_reducible exact Action.task | ref_step
theorem Action.succeeds (err : Errno) : Action (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' ref_step
theorem Action.errors (es : List Errno) : Action (readErrorAnswer? es) := by
  unfold readErrorAnswer?; repeat' ref_step
theorem Action.liftRequire {α : Type} (e : Except MissingFact α) : Action (Syscalls.liftRequire e) := by
  unfold Syscalls.liftRequire; repeat' ref_step
theorem Action.require {α : Type} (r : Recorded α) (f : MissingFact) : Action (r.require f) :=
  Action.liftRequire _

theorem Action.modifyCurrentTask (f : Task → Task) : Action (Syscalls.modifyCurrentTask f) := by
  unfold Syscalls.modifyCurrentTask
  exact Action.bind Action.current fun _ => Action.bind Action.task fun _ =>
    Action.modifyKernel _ (fun _ => RefKept.of_fields)

theorem Action.driverRelease (space : AddressSpaceId) : Action (Driver.releaseUnheld space) := by
  intro ctx last v ran
  cases v
  obtain ⟨sockets, fs, _⟩ := driver_frame ran
  exact RefKept.of_both (congrArg FileSystem.nextFile fs)
    (fun old => ⟨driver_references old.1 ran, vsock_of_sockets sockets old.2⟩)

theorem Action.growing {α : Type} {body : SysM α} (ha : Action body) : Action (growingStacks body) := by
  intro ctx last v ran
  unfold growingStacks at ran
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
      · rename_i stack mapping
        exact (RefKept.grow state _ _ _ _ _ (fun _ old => mapping_file_bound old mapping)).trans (ih _ _ ran)
      · contradiction
    · rename_i val mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact ha ok
    · contradiction

theorem Action.forIn_list {α β : Type} (xs : List α) (init : β)
    (f : α → β → SysM (ForInStep β)) (hf : ∀ x b, Action (f x b)) :
    Action (forIn xs init f) := by
  induction xs generalizing init with
  | nil => simp only [List.forIn_nil]; exact Action.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine Action.bind (hf x init) fun step => ?_
    cases step with
    | done b => exact Action.ret b
    | yield b => exact ih b

theorem From.of_action {k : KernelData} {α : Type} {op : SysM α} (ha : Action op) : From k op :=
  fun prior ran => prior.trans (ha ran)

theorem From.action {α : Type} {op : SysM α} (h : ∀ k, From k op) : Action op :=
  fun ran => h _ (RefKept.refl _) ran

theorem From.seq {k : KernelData} {α β : Type} {a : SysM α} {f : α → SysM β}
    (ha : From k a) (hf : ∀ x, From k (f x)) : From k (a >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact hf x (ha prior r1) r2

theorem From.getContext {k : KernelData} {α : Type} (f : Context → SysM α)
    (hf : ∀ ctx, RefKept k ctx.kernel → From k (f ctx)) : From k (get >>= f) :=
  fun prior ran => hf _ prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem From.set {k u : KernelData} (hm : RefKept k u) : From k (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact hm

theorem From.branch {k : KernelData} {α : Type} (c : Prop) [Decidable c] (y n : SysM α)
    (hy : From k y) (hn : From k n) : From k (if c then y else n) := by
  split <;> assumption

theorem Yields.ret (v : BitVec 64) : Yields (pure (Outcome.returns v)) := by
  rintro _ _ _ ⟨⟩; exact ⟨RefKept.refl _, fun _ _ h => by cases h⟩

theorem Yields.blocked : Yields (pure Outcome.blocked) := by
  rintro _ _ _ ⟨⟩; exact ⟨RefKept.refl _, fun _ _ h => by cases h⟩

theorem Yields.exits : Yields (pure Outcome.exits) := by
  rintro _ _ _ ⟨⟩; exact ⟨RefKept.refl _, fun _ _ h => by cases h⟩

theorem Yields.executes (ip sp : Nat) : Yields (pure (Outcome.executes ip sp)) := by
  rintro _ _ _ ⟨⟩; exact ⟨RefKept.refl _, fun _ _ h => by cases h⟩

theorem Yields.stop (err : Stop) : Yields (throw err : SysM Outcome) := by
  rintro _ _ _ ⟨⟩

theorem Yields.bind {α : Type} {a : SysM α} {f : α → SysM Outcome}
    (ha : Action a) (hf : ∀ x, Yields (f x)) : Yields (a >>= f) := by
  intro ctx last out ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  have ⟨hm, hnr⟩ := hf x r2
  exact ⟨(ha r1).trans hm, hnr⟩

theorem Yields.block (w : Wait) : Yields (Syscalls.block w) := by
  unfold Syscalls.block
  refine Yields.bind Action.entry fun _ => ?_
  refine Yields.bind (Action.modifyCurrentTask _) fun _ => Yields.blocked

theorem Yields.of_returning {body : SysM (BitVec 64)} (ha : Action body) :
    Yields (Outcome.returns <$> body) := by
  intro ctx last out ran
  rw [show (Outcome.returns <$> body) = (body >>= fun v => pure (Outcome.returns v)) from rfl] at ran
  obtain ⟨v, mid, r1, r2⟩ := run_bind_ok ran
  cases r2
  exact ⟨ha r1, fun _ _ h => by cases h⟩

theorem Yields.growing {body : SysM Outcome} (hy : Yields body) : Yields (growingStacks body) := by
  intro ctx last out ran
  unfold growingStacks at ran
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
      · rename_i stack mapping
        have ⟨hm, hnr⟩ := ih _ _ ran
        exact ⟨(RefKept.grow state _ _ _ _ _ (fun _ old => mapping_file_bound old mapping)).trans hm, hnr⟩
      · contradiction
    · rename_i val mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact hy ok
    · contradiction

theorem Yields.branch (c : Prop) [Decidable c] (y n : SysM Outcome)
    (hy : Yields y) (hn : Yields n) : Yields (if c then y else n) := by
  split <;> assumption

theorem Ends.of_yields {k : KernelData} {op : SysM Outcome} (hy : Yields op) : Ends k op :=
  fun prior ran => let ⟨hm, hnr⟩ := hy ran; ⟨prior.trans hm, hnr⟩

theorem Ends.yields {op : SysM Outcome} (h : ∀ k, Ends k op) : Yields op :=
  fun ran => h _ (RefKept.refl _) ran

theorem Ends.seq {k : KernelData} {α : Type} {a : SysM α} {f : α → SysM Outcome}
    (ha : From k a) (hf : ∀ x, Ends k (f x)) : Ends k (a >>= f) := by
  intro ctx last out prior ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact hf x (ha prior r1) r2

theorem Ends.getContext {k : KernelData} (f : Context → SysM Outcome)
    (hf : ∀ ctx, RefKept k ctx.kernel → Ends k (f ctx)) : Ends k (get >>= f) :=
  fun prior ran => hf _ prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem Ends.branch {k : KernelData} (c : Prop) [Decidable c] (y n : SysM Outcome)
    (hy : Ends k y) (hn : Ends k n) : Ends k (if c then y else n) := by
  split <;> assumption

theorem Yields.dispatch {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler) (hy : Yields (handler raw))
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    RefKept k result.kernel ∧ NoRestore result.outcome := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run { kernel := k, answers, cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨inner, mid, bodyRan, rest⟩ := run_bind_ok eq
    have ⟨hm, hnr⟩ := hy bodyRan
    dsimp only at rest
    split at rest
    · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
      have h1 := Action.task got
      obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
      cases tail
      exact ⟨(hm.trans h1).trans (Action.driverRelease _ sweep), hnr⟩
    · cases rest
      exact ⟨hm, hnr⟩

/-! ## Shared `SysM` user-memory and utility actions -/

theorem Action.access (a : AddressSpace.Access) (addr count : Nat) :
    Action (Syscalls.checkUserAccess a addr count) := by
  unfold Syscalls.checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | with_reducible exact Action.space
    | with_reducible exact Action.task
    | with_reducible exact Action.current
    | with_reducible apply Action.succeeds
    | (rintro _ _ _ ⟨⟩; exact RefKept.refl _)
    | ref_step

theorem Action.fault (count reachable : Nat) :
    Action (Syscalls.checkShortCopyFault count reachable) := by
  unfold Syscalls.checkShortCopyFault; repeat' ref_step

theorem Action.readBytes (addr : BitVec 64) (count : Nat) :
    Action (Syscalls.readUserBytes addr count) := by
  unfold Syscalls.readUserBytes
  repeat' first
    | with_reducible apply Action.access
    | with_reducible apply Action.succeeds
    | with_reducible exact Action.space
    | ref_step

theorem Action.read32 (addr : BitVec 64) : Action (Syscalls.readUser32 addr) := by
  unfold Syscalls.readUser32
  exact Action.bind (Action.readBytes _ _) (fun _ => Action.ret _)

theorem Action.read64 (addr : BitVec 64) : Action (Syscalls.readUser64 addr) := by
  unfold Syscalls.readUser64
  exact Action.bind (Action.readBytes _ _) (fun _ => Action.ret _)

macro "ref_from_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact RefWalk.From.of_action RefWalk.Action.space
  | with_reducible exact RefWalk.From.of_action RefWalk.Action.process
  | with_reducible exact RefWalk.From.of_action RefWalk.Action.task
  | with_reducible exact RefWalk.From.of_action RefWalk.Action.current
  | with_reducible exact RefWalk.From.of_action RefWalk.Action.table
  | with_reducible exact RefWalk.From.of_action RefWalk.Action.answer
  | with_reducible apply RefWalk.From.of_action (RefWalk.Action.ret _)
  | with_reducible apply RefWalk.From.of_action (RefWalk.Action.stop _)
  | with_reducible apply RefWalk.From.of_action (RefWalk.Action.access ..)
  | with_reducible apply RefWalk.From.of_action (RefWalk.Action.fault ..)
  | with_reducible apply RefWalk.From.of_action (RefWalk.Action.succeeds _)
  | with_reducible apply RefWalk.From.of_action (RefWalk.Action.errors _)
  | with_reducible apply RefWalk.From.of_action (RefWalk.Action.require ..)
  | with_reducible refine RefWalk.From.getContext _ (fun _ saved => ?_)
  | with_reducible apply RefWalk.From.branch
  | with_reducible refine RefWalk.From.seq ?_ (fun _ => ?_)
  | split)

theorem Action.writeEnd (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Action (Syscalls.writeUserBytesEnd addr bytes count full) := by
  apply From.action; intro k
  unfold Syscalls.writeUserBytesEnd
  repeat' first
    | (apply From.set; exact RefKept.trans (by assumption) (RefKept.copyToUser (by assumption)))
    | ref_from_step

/-- `writeUserBytesWithCount` is `writeUserBytesEnd` compared with `.completed` (lean-x86). -/
theorem Action.writeCount (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Action (Syscalls.writeUserBytesWithCount addr bytes count full) := by
  unfold Syscalls.writeUserBytesWithCount
  exact Action.bind (Action.writeEnd addr bytes count full) fun _ => Action.ret _

theorem Action.writeBytes (addr : BitVec 64) (bytes : List UInt8) (full : Bool) :
    Action (Syscalls.writeUserBytes addr bytes full) := by
  unfold Syscalls.writeUserBytes
  repeat' first | with_reducible apply Action.writeCount | ref_step

theorem Action.failStore (addr : BitVec 64) (count : Nat) :
    Action (Syscalls.failStore addr count) :=
  Action.modifyKernel _ (fun k => RefKept.failedStore k _ _)

private theorem copy_if_meta {k next : KernelData} {c : Prop} [Decidable c] {addr bytes}
    (ok : (if c then k.copyToUser addr bytes else none) = some next) : RefKept k next := by
  split at ok
  · exact RefKept.copyToUser ok
  · cases ok

theorem Action.writeScalar (count : Nat) (addr : BitVec 64) (val : BitVec (8 * count)) :
    Action ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) count addr val) := by
  apply From.action; intro k
  unfold_writeUserScalar
  repeat' first
    | (apply From.set; exact RefKept.trans (by assumption) (copy_if_meta (by assumption)))
    | with_reducible apply From.of_action (Action.failStore ..)
    | ref_from_step

theorem Action.write32 (addr : BitVec 64) (val : BitVec 32) :
    Action (Syscalls.writeUser32 addr val) :=
  Action.writeScalar 4 addr val

theorem Action.readTime (clock : Clock) : Action (Time.readTime clock) := by
  unfold Time.readTime
  repeat' first | with_reducible apply Action.setTime | ref_step

private theorem futex_lookup_meta {k next : KernelData} {task addr shared key}
    (ok : Futex.lookup? k task addr shared = some (key, next)) : RefKept k next := by
  unfold Futex.lookup? at ok
  repeat' (try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at ok); first
    | contradiction
    | exact RefKept.refl _
    | (obtain ⟨_, _, ok⟩ := ok)
    | (have h := RefKept.cow_page k task.space (addr.toNat / BackingStore.pageSize)
       rw [‹k.copyFilePage task.space (addr.toNat / BackingStore.pageSize) = some next›] at h
       exact h)
    | (subst ‹k = next›; exact RefKept.refl _)
    | split at ok

/-- The waiters a wake selects are read from the answers only (`LinuxLemmas.Futex`, lean-x86). -/
theorem Action.waiterChoice (eligible : List Tid) (count : Nat) :
    Action (Futex.WaiterChoice.read eligible count) := by
  intro ctx last v ran
  rw [LinuxLemmas.Futex.waiterChoice_kernel ran]
  exact RefKept.refl _

theorem Action.kernelWakeChoice : Action Futex.KernelWakeChoice.read := by
  intro ctx last v ran
  rw [LinuxLemmas.Futex.kernelWakeChoice_kernel ran]
  exact RefKept.refl _

theorem Action.futexWake (key : FutexKey) (n : Nat) (bits : BitVec 32) :
    Action (Futex.wake key n bits) := by
  have hwake (ids : List Tid) :
      Action (Syscalls.modifyKernel fun k => ids.foldl (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k) := by
    rintro ctx _ _ ⟨⟩
    apply List.foldlRecOn (motive := RefKept ctx.kernel) _ _ (RefKept.refl _)
    intro u prev id _
    exact prev.trans RefKept.of_fields
  unfold Futex.wake
  repeat' first | with_reducible exact Action.waiterChoice _ _ | apply hwake | ref_step

theorem Action.futexCheckBacking (sp : AddressSpace) (addr : BitVec 64) :
    Action ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.checkBacking) sp addr) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.checkBacking))))
  repeat' ref_step

theorem Action.futexWakeAt (addr : BitVec 64) : Action (Futex.wakeAt addr) := by
  apply From.action; intro k
  unfold Futex.wakeAt
  repeat' first
    | with_reducible apply From.of_action (Action.futexCheckBacking _ _)
    | with_reducible apply From.of_action (Action.futexWake _ _ _)
    | with_reducible apply From.of_action Action.kernelWakeChoice
    | (apply From.set; exact RefKept.trans (by assumption) (futex_lookup_meta (by assumption)))
    | ref_from_step

end RefWalk
end ProvableZdr.Gate.Proof.Files.Ref
