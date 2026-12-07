import ProvableZdr.Gate.Proof.Files.Dispatch
import ProvableZdr.Gate.Proof.Files.SignalDequeue
import ProvableZdr.Gate.Proof.Machine.ChildWalk
import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.LinuxLemmas.Syscall
import ProvableZdr.Gate.LinuxLemmas.Futex

/-! # Core `MetaKept` relation and `MetaWalk` monad combinators

Defines `MetaKept k u` (identical `fileSystem.metadata` and preserved `defaultActions`),
its `MetaWalk.{Action, From, Yields, Ends}` combinators + tactic macros, and reusable
lemmas for `KernelData` pure updates and shared `SysM` user-memory / time / futex operations. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Preservation of `fileSystem.metadata` and default/ignored signal dispositions. -/
structure MetaKept (k u : KernelData) : Prop where
  metadata : u.fileSystem.metadata = k.fileSystem.metadata
  actions : defaultActions k → defaultActions u

theorem MetaKept.refl (k : KernelData) : MetaKept k k := ⟨rfl, id⟩

theorem MetaKept.trans {a b c : KernelData} (ab : MetaKept a b) (bc : MetaKept b c) :
    MetaKept a c :=
  ⟨bc.metadata.trans ab.metadata, fun d => bc.actions (ab.actions d)⟩

theorem MetaKept.of_fields {k u : KernelData}
    (metadata : u.fileSystem.metadata = k.fileSystem.metadata := by rfl)
    (procs : u.processes = k.processes := by rfl) : MetaKept k u :=
  ⟨metadata, fun d pid p got sig => d pid p (by simpa only [KernelData.process?, procs] using got) sig⟩

theorem MetaKept.of_fs_procs {k u : KernelData}
    (fs : u.fileSystem = k.fileSystem) (procs : u.processes = k.processes) : MetaKept k u :=
  MetaKept.of_fields (congrArg FileSystem.metadata fs) procs

theorem MetaKept.modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (keep : ∀ p, (f p).signalActions = p.signalActions) : MetaKept k (k.modifyProcess pid f) := by
  refine ⟨rfl, fun d id p got sig => ?_⟩
  simp only [KernelData.process?, KernelData.modifyProcess, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify] at got
  split at got
  · obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
    have h := d pid old (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using was) sig
    simpa only [Process.action, keep old] using h
  · exact d id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

theorem MetaKept.eraseProcess (k : KernelData) (pid : ProcessId) :
    MetaKept k { k with processes := k.processes.erase pid } := by
  refine ⟨rfl, fun d id p got sig => ?_⟩
  simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at got
  split at got
  · cases got
  · exact d id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

theorem MetaKept.reapProcess (k : KernelData) (pid : ProcessId) : MetaKept k (k.reapProcess pid) := by
  unfold KernelData.reapProcess
  refine ⟨rfl, fun d id p got sig => ?_⟩
  simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at got
  split at got
  · cases got
  · exact d id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got) sig

theorem MetaKept.clearUnkillable (k : KernelData) (pid : ProcessId) :
    MetaKept k (k.clearUnkillable pid) := by
  unfold KernelData.clearUnkillable
  split
  · exact MetaKept.modifyProcess k pid _ (fun _ => rfl)
  · exact MetaKept.refl k

theorem MetaKept.afterExec_action (ignored : BitVec 64) (sig : Nat) :
    ((Process.afterExec {} ignored).action sig).handler = Signal.SIG_DFL ∨
    ((Process.afterExec {} ignored).action sig).handler = Signal.SIG_IGN := by
  unfold Process.action Process.afterExec
  suffices ∀ (xs : List Nat) (m : Std.TreeMap Nat Signal.Action compare),
      (∀ s, (m.getD s {}).handler = Signal.SIG_DFL ∨ (m.getD s {}).handler = Signal.SIG_IGN) →
      ∀ s, ((xs.foldl (fun actions signal =>
        if !Signal.unblockable signal && Signal.member ignored signal
        then actions.insert signal { handler := Signal.SIG_IGN } else actions) m).getD s {}).handler = Signal.SIG_DFL ∨
        ((xs.foldl (fun actions signal =>
        if !Signal.unblockable signal && Signal.member ignored signal
        then actions.insert signal { handler := Signal.SIG_IGN } else actions) m).getD s {}).handler = Signal.SIG_IGN by
    exact this (List.range' 1 Signal.NSIG) {} (fun _ => .inl rfl) sig
  intro xs
  induction xs with
  | nil => intro m hm s; exact hm s
  | cons x xs ih =>
    intro m hm s
    dsimp only [List.foldl]
    apply ih
    intro t
    split
    · simp only [Std.TreeMap.getD_insert]
      split
      · exact .inr rfl
      · exact hm t
    · exact hm t

theorem MetaKept.wakeForSignal (k : KernelData) (pid : ProcessId) (t : Tid) (sig : Nat) :
    MetaKept k (k.wakeForSignal pid t sig).1 := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' (try dsimp only); first
    | exact MetaKept.refl _
    | exact MetaKept.of_fields
    | exact MetaKept.modifyProcess _ _ _ (fun _ => rfl)
    | split
  exact (MetaKept.modifyProcess k pid (fun p => { p with signalTarget := some _ }) (fun _ => rfl)).trans
    MetaKept.of_fields

theorem MetaKept.rememberLeader (k : KernelData) (pid : ProcessId) :
    MetaKept k (k.rememberLeader pid) := by
  unfold KernelData.rememberLeader
  dsimp only [Id.run, pure, bind]
  split
  · exact MetaKept.modifyProcess k pid _ (fun _ => rfl)
  · exact MetaKept.refl k

theorem MetaKept.reparentChildren (k : KernelData) (cs : List ProcessId) (adopter : Option Tid)
    (ext : ExternalParent := .unknown) :
    MetaKept k (k.reparentChildren cs adopter ext) := by
  unfold KernelData.reparentChildren
  apply List.foldlRecOn (motive := MetaKept k) cs _ (b := k) (MetaKept.refl k)
  intro u ih pid _
  exact ih.trans (MetaKept.modifyProcess u pid _ (fun _ => rfl))

theorem MetaKept.retireSignalTarget (k : KernelData) (pid : ProcessId) (tid : Tid) :
    MetaKept k (k.retireSignalTarget pid tid) := by
  unfold KernelData.retireSignalTarget
  dsimp only [Id.run, pure, bind]
  split
  · exact MetaKept.refl k
  · exact MetaKept.modifyProcess k pid _ (fun _ => rfl)

theorem MetaKept.retargetSignals (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    MetaKept k (k.retargetSignals tid task mask) := by
  have loop {α : Type} (xs : List α) (p : BitVec 64 × KernelData)
      (f : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
      (each : ∀ x v, match f x v with | .done w | .yield w => MetaKept v.2 w.2) :
      MetaKept p.2 (forIn xs p f).2 := by
    induction xs generalizing p with
    | nil => exact MetaKept.refl _
    | cons x xs ih =>
      rw [List.forIn_cons]
      have h := each x p
      cases eq : f x p with
      | done v => rw [eq] at h; exact h
      | yield v => rw [eq] at h; exact h.trans (ih v)
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact MetaKept.refl _
  · exact loop _ (_, k) _ fun ⟨id, other⟩ ⟨bits, kernel⟩ => by
      dsimp only
      by_cases h0 : (bits == 0) = true
      · simp only [h0, ite_true]; exact MetaKept.refl _
      · simp only [h0, Bool.false_eq_true, ite_false]
        by_cases h1 : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true
        · simp only [h1, ite_true]; exact MetaKept.of_fields
        · simp only [h1, Bool.false_eq_true, ite_false]; exact MetaKept.refl _

theorem MetaKept.beginThread (k : KernelData) (tid : Tid) (task : Task) (status : ExitStatus)
    (pf : Bool := true) : MetaKept k (Exit.beginThread k tid task status pf) := by
  unfold Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact MetaKept.refl _
  · refine (MetaKept.retargetSignals k tid task (~~~task.blockedSignals)).trans ?_
    let k1 := (k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid fun t =>
      Rseq.clear { t with
        phase := .exiting ⟨status, .cleanup,
          match task.phase with | .starting _ addr => some addr | _ => none,
          task.heldWait, pf⟩,
        pendingSignals := [] }
    have h1 : MetaKept (k.retargetSignals tid task (~~~task.blockedSignals)) k1 := MetaKept.of_fields
    change MetaKept _ (if (!k1.onlyLiveThread tid task.process) = true then k1 else
      k1.modifyProcess task.process fun group => { group with groupExit := group.groupExit <|> some status })
    split
    · exact h1
    · exact h1.trans (MetaKept.modifyProcess k1 task.process _ (fun _ => rfl))

theorem MetaKept.cow_page (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    MetaKept k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact MetaKept.refl k
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨_, _⟩, _, eq⟩ := h
    cases eq
    exact MetaKept.of_fields

theorem MetaKept.cow_pages (k : KernelData) (sid : AddressSpaceId) (address count : Nat) :
    MetaKept k (k.copyFilePages sid address count) := by
  have go (page pages : Nat) (base : KernelData) :
      MetaKept base (KernelData.copyFilePages.go sid base page pages) := by
    induction pages generalizing page base with
    | zero => exact MetaKept.refl _
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact MetaKept.refl _ | exact (MetaKept.cow_page _ _ _).trans (ih _ _) | split
  unfold KernelData.copyFilePages
  split <;> first | exact MetaKept.refl _ | apply go

theorem MetaKept.copyToUser {k next : KernelData} {addr bytes}
    (ok : k.copyToUser addr bytes = some next) : MetaKept k next := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task, _, _, _, _, _, rfl⟩ := ok
  exact (MetaKept.cow_pages k task.space addr bytes.length).trans MetaKept.of_fields

theorem MetaKept.failedStore (k : KernelData) (addr n : Nat) :
    MetaKept k (k.failedStore addr n) := by
  unfold KernelData.failedStore
  repeat' (try dsimp only); first
    | exact MetaKept.refl _
    | (apply List.foldlRecOn (motive := MetaKept k) _ _ (MetaKept.refl _);
       exact fun s prev page _ => prev.trans (MetaKept.cow_page s _ page))
    | split

theorem MetaKept.grow (k : KernelData) (id start count perms kind) :
    MetaKept k (StackGrowth.grow k id start count perms kind) := by
  unfold StackGrowth.grow
  split <;> exact MetaKept.of_fields

theorem MetaKept.fillHoles (k : KernelData) (file indices) :
    MetaKept k (k.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := MetaKept k) indices _ (b := k) (MetaKept.refl k)
  intro u ih _ _
  repeat' first | exact ih | exact ih.trans MetaKept.of_fields | split

theorem MetaKept.syncFile (k : KernelData) (file) : MetaKept k (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact MetaKept.refl _
  · split
    · exact (MetaKept.fillHoles _ _ _).trans MetaKept.of_fields
    · exact MetaKept.fillHoles _ _ _

theorem MetaKept.writeFile (k : KernelData) (file pos data) : MetaKept k (k.writeFile file pos data) := by
  unfold KernelData.writeFile
  dsimp only
  repeat' first
    | exact MetaKept.refl _
    | exact MetaKept.of_fields
    | exact (MetaKept.of_fields).trans (MetaKept.syncFile _ _)
    | split

/-! ## `MetaWalk` monad combinators and tactics -/

namespace MetaWalk

def Action {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, op.run ctx = .ok (v, last) → MetaKept ctx.kernel last.kernel

def From (origin : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, MetaKept origin ctx.kernel → op.run ctx = .ok (v, last) →
    MetaKept origin last.kernel

def NoRestore (out : Outcome) : Prop :=
  ∀ ctx fp, out ≠ .restores ctx fp

def Yields (op : SysM Outcome) : Prop :=
  ∀ {ctx last out}, op.run ctx = .ok (out, last) → MetaKept ctx.kernel last.kernel ∧ NoRestore out

def Ends (origin : KernelData) (op : SysM Outcome) : Prop :=
  ∀ {ctx last out}, MetaKept origin ctx.kernel → op.run ctx = .ok (out, last) →
    MetaKept origin last.kernel ∧ NoRestore out

theorem Action.ret {α : Type} (v : α) : Action (pure v : SysM α) := by
  rintro _ _ _ ⟨⟩; exact MetaKept.refl _

theorem Action.stop {α : Type} (err : Stop) : Action (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem Action.getContext : Action (get : SysM Context) := by
  rintro _ _ _ ⟨⟩; exact MetaKept.refl _

theorem Action.answer : Action readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran; exact MetaKept.refl _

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

theorem Action.modifyKernel (f : KernelData → KernelData) (h : ∀ k, MetaKept k (f k)) :
    Action (Syscalls.modifyKernel f) := by
  rintro ctx _ _ ⟨⟩; exact h ctx.kernel

theorem Action.setTime (ts : TimeState) : Action (Syscalls.setTime ts) :=
  Action.modifyKernel _ (fun _ => MetaKept.of_fields)

theorem Action.liftM_except {α : Type} (e : Except Stop α) : Action (liftM e : SysM α) := by
  cases e with
  | error err => rintro _ _ _ ⟨⟩
  | ok a => rintro _ _ _ ⟨⟩; exact MetaKept.refl _

macro "meta_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact MetaWalk.Action.getContext
  | with_reducible exact MetaWalk.Action.answer
  | with_reducible apply MetaWalk.Action.ret
  | with_reducible apply MetaWalk.Action.stop
  | with_reducible refine MetaWalk.Action.bind ?_ (fun _ => ?_)
  | with_reducible apply MetaWalk.Action.branch
  | split)

theorem Action.current : Action getCurrent := by unfold getCurrent; repeat' meta_step
theorem Action.task : Action getCurrentTask := by unfold getCurrentTask; repeat' meta_step
theorem Action.space : Action getAddressSpace := by unfold getAddressSpace; repeat' meta_step
theorem Action.process : Action getProcess := by unfold getProcess; repeat' meta_step
theorem Action.table : Action getFileTable := by unfold getFileTable; repeat' meta_step
theorem Action.entry : Action getSyscallEntry := by
  unfold getSyscallEntry; repeat' first | with_reducible exact Action.task | meta_step
theorem Action.succeeds (err : Errno) : Action (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' meta_step
theorem Action.errors (es : List Errno) : Action (readErrorAnswer? es) := by
  unfold readErrorAnswer?; repeat' meta_step
theorem Action.liftRequire {α : Type} (e : Except MissingFact α) : Action (Syscalls.liftRequire e) := by
  unfold Syscalls.liftRequire; repeat' meta_step
theorem Action.require {α : Type} (r : Recorded α) (f : MissingFact) : Action (r.require f) :=
  Action.liftRequire _

theorem Action.modifyCurrentTask (f : Task → Task) : Action (Syscalls.modifyCurrentTask f) := by
  unfold Syscalls.modifyCurrentTask
  exact Action.bind Action.current fun _ => Action.bind Action.task fun _ =>
    Action.modifyKernel _ (fun _ => MetaKept.of_fields)

theorem Action.driverRelease (space : AddressSpaceId) : Action (Driver.releaseUnheld space) := by
  intro ctx last v ran
  cases v
  exact MetaKept.of_fs_procs (driver_frame ran).2.1 (driver_processes ran)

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
      · exact (MetaKept.grow state _ _ _ _ _).trans (ih _ _ ran)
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
  fun ran => h _ (MetaKept.refl _) ran

theorem From.seq {k : KernelData} {α β : Type} {a : SysM α} {f : α → SysM β}
    (ha : From k a) (hf : ∀ x, From k (f x)) : From k (a >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact hf x (ha prior r1) r2

theorem From.getContext {k : KernelData} {α : Type} (f : Context → SysM α)
    (hf : ∀ ctx, MetaKept k ctx.kernel → From k (f ctx)) : From k (get >>= f) :=
  fun prior ran => hf _ prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem From.set {k u : KernelData} (hm : MetaKept k u) : From k (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact hm

theorem From.setReleased {k u : KernelData} (hm : MetaKept k u) : From k (setReleased u) := by
  intro ctx last v _ ran
  rw [setReleased_run] at ran
  cases ran
  exact hm

theorem From.branch {k : KernelData} {α : Type} (c : Prop) [Decidable c] (y n : SysM α)
    (hy : From k y) (hn : From k n) : From k (if c then y else n) := by
  split <;> assumption

theorem Yields.ret (v : BitVec 64) : Yields (pure (Outcome.returns v)) := by
  rintro _ _ _ ⟨⟩; exact ⟨MetaKept.refl _, fun _ _ h => by cases h⟩

theorem Yields.blocked : Yields (pure Outcome.blocked) := by
  rintro _ _ _ ⟨⟩; exact ⟨MetaKept.refl _, fun _ _ h => by cases h⟩

theorem Yields.exits : Yields (pure Outcome.exits) := by
  rintro _ _ _ ⟨⟩; exact ⟨MetaKept.refl _, fun _ _ h => by cases h⟩

theorem Yields.executes (ip sp : Nat) : Yields (pure (Outcome.executes ip sp)) := by
  rintro _ _ _ ⟨⟩; exact ⟨MetaKept.refl _, fun _ _ h => by cases h⟩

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
      · have ⟨hm, hnr⟩ := ih _ _ ran
        exact ⟨(MetaKept.grow state _ _ _ _ _).trans hm, hnr⟩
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
  fun ran => h _ (MetaKept.refl _) ran

theorem Ends.seq {k : KernelData} {α : Type} {a : SysM α} {f : α → SysM Outcome}
    (ha : From k a) (hf : ∀ x, Ends k (f x)) : Ends k (a >>= f) := by
  intro ctx last out prior ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  exact hf x (ha prior r1) r2

theorem Ends.getContext {k : KernelData} (f : Context → SysM Outcome)
    (hf : ∀ ctx, MetaKept k ctx.kernel → Ends k (f ctx)) : Ends k (get >>= f) :=
  fun prior ran => hf _ prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem Ends.branch {k : KernelData} (c : Prop) [Decidable c] (y n : SysM Outcome)
    (hy : Ends k y) (hn : Ends k n) : Ends k (if c then y else n) := by
  split <;> assumption

theorem Yields.dispatch {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler) (hy : Yields (handler raw))
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    MetaKept k result.kernel ∧ NoRestore result.outcome := by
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

theorem Yields.runOutcome {k : KernelData} {answers cpu result} {body : SysM Outcome}
    (hy : Yields body) (done : Syscalls.runOutcome k answers body cpu = .ok result) :
    MetaKept k result.kernel ∧ NoRestore result.outcome := by
  unfold Syscalls.runOutcome at done
  dsimp only at done
  cases eq : body.run { kernel := k, answers, cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
      (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
    dsimp only at done
    split at done
    · first
        | cases done
        | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
    · cases done; exact hy eq

theorem Action.run {k : KernelData} {answers cpu result} {body : SysM (BitVec 64)}
    (ha : Action body) (done : Syscalls.run k answers body cpu = .ok result) :
    MetaKept k result.kernel :=
  (Yields.runOutcome (Yields.of_returning ha) done).1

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
    | (rintro _ _ _ ⟨⟩; exact MetaKept.refl _)
    | meta_step

theorem Action.fault (count reachable : Nat) :
    Action (Syscalls.checkShortCopyFault count reachable) := by
  unfold Syscalls.checkShortCopyFault; repeat' meta_step

theorem Action.readBytes (addr : BitVec 64) (count : Nat) :
    Action (Syscalls.readUserBytes addr count) := by
  unfold Syscalls.readUserBytes
  repeat' first
    | with_reducible apply Action.access
    | with_reducible apply Action.succeeds
    | with_reducible exact Action.space
    | meta_step

theorem Action.read32 (addr : BitVec 64) : Action (Syscalls.readUser32 addr) := by
  unfold Syscalls.readUser32
  exact Action.bind (Action.readBytes _ _) (fun _ => Action.ret _)

theorem Action.read64 (addr : BitVec 64) : Action (Syscalls.readUser64 addr) := by
  unfold Syscalls.readUser64
  exact Action.bind (Action.readBytes _ _) (fun _ => Action.ret _)

macro "meta_from_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact MetaWalk.From.of_action MetaWalk.Action.space
  | with_reducible exact MetaWalk.From.of_action MetaWalk.Action.process
  | with_reducible exact MetaWalk.From.of_action MetaWalk.Action.task
  | with_reducible exact MetaWalk.From.of_action MetaWalk.Action.current
  | with_reducible exact MetaWalk.From.of_action MetaWalk.Action.table
  | with_reducible exact MetaWalk.From.of_action MetaWalk.Action.answer
  | with_reducible apply MetaWalk.From.of_action (MetaWalk.Action.ret _)
  | with_reducible apply MetaWalk.From.of_action (MetaWalk.Action.stop _)
  | with_reducible apply MetaWalk.From.of_action (MetaWalk.Action.access ..)
  | with_reducible apply MetaWalk.From.of_action (MetaWalk.Action.fault ..)
  | with_reducible apply MetaWalk.From.of_action (MetaWalk.Action.succeeds _)
  | with_reducible apply MetaWalk.From.of_action (MetaWalk.Action.errors _)
  | with_reducible apply MetaWalk.From.of_action (MetaWalk.Action.require ..)
  | with_reducible refine MetaWalk.From.getContext _ (fun _ saved => ?_)
  | with_reducible apply MetaWalk.From.branch
  | with_reducible refine MetaWalk.From.seq ?_ (fun _ => ?_)
  | split)

theorem Action.writeEnd (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Action (Syscalls.writeUserBytesEnd addr bytes count full) := by
  apply From.action; intro k
  unfold Syscalls.writeUserBytesEnd
  repeat' first
    | (apply From.set; exact MetaKept.trans (by assumption) (MetaKept.copyToUser (by assumption)))
    | meta_from_step

theorem Action.writeCount (addr : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Action (Syscalls.writeUserBytesWithCount addr bytes count full) := by
  unfold Syscalls.writeUserBytesWithCount
  exact Action.bind (Action.writeEnd addr bytes count full) fun _ => Action.ret _

theorem Action.writeBytes (addr : BitVec 64) (bytes : List UInt8) (full : Bool) :
    Action (Syscalls.writeUserBytes addr bytes full) := by
  unfold Syscalls.writeUserBytes
  repeat' first | with_reducible apply Action.writeCount | meta_step

theorem Action.failStore (addr : BitVec 64) (count : Nat) :
    Action (Syscalls.failStore addr count) :=
  Action.modifyKernel _ (fun k => MetaKept.failedStore k _ _)

private theorem copy_if_meta {k next : KernelData} {c : Prop} [Decidable c] {addr bytes}
    (ok : (if c then k.copyToUser addr bytes else none) = some next) : MetaKept k next := by
  split at ok
  · exact MetaKept.copyToUser ok
  · cases ok

theorem Action.writeScalar (count : Nat) (addr : BitVec 64) (val : BitVec (8 * count)) :
    Action ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) count addr val) := by
  apply From.action; intro k
  rw [ProvableZdr.Gate.LinuxLemmas.writeUserScalar_def]
  repeat' first
    | (apply From.set; exact MetaKept.trans (by assumption) (copy_if_meta (by assumption)))
    | with_reducible apply From.of_action (Action.failStore ..)
    | meta_from_step

theorem Action.write32 (addr : BitVec 64) (val : BitVec 32) :
    Action (Syscalls.writeUser32 addr val) :=
  Action.writeScalar 4 addr val

theorem Action.write64 (addr : BitVec 64) (val : BitVec 64) :
    Action (Syscalls.writeUser64 addr val) :=
  Action.writeScalar 8 addr val

theorem Action.readTime (clock : Clock) : Action (Time.readTime clock) := by
  unfold Time.readTime
  repeat' first | with_reducible apply Action.setTime | meta_step

private theorem futex_lookup_meta {k next : KernelData} {task addr shared key}
    (ok : Futex.lookup? k task addr shared = some (key, next)) : MetaKept k next := by
  unfold Futex.lookup? at ok
  repeat' (try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at ok); first
    | contradiction
    | exact MetaKept.refl _
    | (obtain ⟨_, _, ok⟩ := ok)
    | (have h := MetaKept.cow_page k task.space (addr.toNat / BackingStore.pageSize)
       rw [‹k.copyFilePage task.space (addr.toNat / BackingStore.pageSize) = some next›] at h
       exact h)
    | (subst ‹k = next›; exact MetaKept.refl _)
    | split at ok

theorem Action.futexWake (key : FutexKey) (n : Nat) (bits : BitVec 32) :
    Action (Futex.wake key n bits) := by
  have hsel (elig : List Tid) (m : Nat) : Action (Futex.WaiterChoice.read elig m) := fun ran => by
    rw [LinuxLemmas.Futex.waiterChoice_kernel ran]; exact MetaKept.refl _
  have hwake (ids : List Tid) :
      Action (Syscalls.modifyKernel fun k => ids.foldl (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k) := by
    rintro ctx _ _ ⟨⟩
    apply List.foldlRecOn (motive := MetaKept ctx.kernel) _ _ (MetaKept.refl _)
    intro u prev id _
    exact prev.trans MetaKept.of_fields
  unfold Futex.wake
  repeat' first | apply hsel | apply hwake | meta_step

theorem Action.futexCheckBacking (sp : AddressSpace) (addr : BitVec 64) :
    Action ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.checkBacking) sp addr) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.checkBacking))))
  repeat' meta_step

theorem Action.kernelWakeChoice : Action Futex.KernelWakeChoice.read := fun ran => by
  rw [LinuxLemmas.Futex.kernelWakeChoice_kernel ran]; exact MetaKept.refl _

theorem Action.futexWakeAt (addr : BitVec 64) : Action (Futex.wakeAt addr) := by
  apply From.action; intro k
  unfold Futex.wakeAt
  repeat' first
    | with_reducible apply From.of_action Action.kernelWakeChoice
    | with_reducible apply From.of_action (Action.futexCheckBacking _ _)
    | with_reducible apply From.of_action (Action.futexWake _ _ _)
    | (apply From.set; exact MetaKept.trans (by assumption) (futex_lookup_meta (by assumption)))
    | meta_from_step

theorem Action.cloneStart (addr : BitVec 64) : Action (Clone.start addr) := by
  unfold Clone.start
  apply Action.growing
  repeat' first
    | with_reducible exact Action.current
    | with_reducible apply Action.write32
    | meta_step

end MetaWalk
end ProvableZdr.Gate.Proof.Files
