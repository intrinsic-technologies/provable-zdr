import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCases
import ProvableZdr.Gate.Proof.Machine.ChildExecve
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryBuffers

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecErrno
open LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Walk

variable {α β γ : Type}

private abbrev Ordinary (e : Errno) := Errno.restartCode? e.result = none
private def Copy (op : ExceptT Errno SysM α) :=
  ∀ {c last : Context} {e}, op.run.run c = .ok (.error e,last) → Ordinary e

private theorem ret (a : α) : Copy (pure a : ExceptT Errno SysM α) := by rintro _ _ _ ⟨⟩
private theorem fail {e : Errno} (normal : Ordinary e) : Copy (throw e : ExceptT Errno SysM α) := by
  rintro _ _ _ ⟨⟩; exact normal

private theorem lift' (body : SysM α) : Copy (liftM body : ExceptT Errno SysM α) := by
  intro c last e ran
  change (Except.ok <$> body).run c = _ at ran
  rw [StateT.run_map] at ran
  cases h : body.run c with
  | error err => rw [h] at ran; cases ran
  | ok pair => obtain ⟨v,u⟩ := pair; rw [h] at ran; cases ran

private theorem bind' {op : ExceptT Errno SysM α} {next : α → ExceptT Errno SysM β}
    (before : Copy op) (after : ∀ x, Copy (next x)) : Copy (op >>= next) := by
  intro c last e ran
  rw [ExceptT.run_bind] at ran
  obtain ⟨r,mid,first,tail⟩ := run_bind_ok ran
  cases r with
  | error err => cases tail; exact before first
  | ok x => exact after x tail

private theorem branch (q : Prop) [Decidable q] (left right : ExceptT Errno SysM α)
    (a : Copy left) (b : Copy right) : Copy (if q then left else right) := by split <;> assumption

private theorem loop {α β : Type} (items : List α) (init : β) (f : α → β → ExceptT Errno SysM (ForInStep β))
    (each : ∀ x b, Copy (f x b)) : Copy (forIn items init f) := by
  induction items generalizing init with
  | nil => simp only [List.forIn_nil]; exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]; refine bind' (each x init) (fun s => ?_)
    cases s with | done b => exact ret b | yield b => exact ih b

private theorem pathErr (e : Syscalls.Files.CopyPathError) : Ordinary e.toErrno := by cases e <;> decide

private theorem lookup (k : KernelData) (cwd : FsContext) (cred : Credentials) (path : List UInt8) :
    Copy (ExceptT.mk (Files.StatResult.lookup k cwd cred path .follow).reply) := by
  have failed {e} (h : Files.StatResult.lookup k cwd cred path .follow = .failed e) : Ordinary e := by
    unfold Files.StatResult.lookup Files.StatResult.lookupFrom at h
    split at h <;> try contradiction
    split at h <;> cases h
    · decide
    · rename_i err _; cases err <;> decide
  intro c last err ran
  change (Files.StatResult.lookup k cwd cred path .follow).reply.run c = _ at ran
  cases result : Files.StatResult.lookup k cwd cred path .follow with
  | gap msg => rw [result] at ran; cases ran
  | found f =>
    rw [result,Files.StatResult.LookupResult.reply] at ran
    obtain ⟨o,mid,_,tail⟩ := run_bind_ok ran
    cases o with
    | none => cases tail
    | some e => cases tail; cases e <;> decide
  | failed e =>
    rw [result,Files.StatResult.LookupResult.reply] at ran
    obtain ⟨o,mid,_,tail⟩ := run_bind_ok ran
    cases o with
    | none => cases tail; exact failed result
    | some v => cases tail; cases v <;> decide

/-- A failed lookup's errno (the `failed` case of `lookup`). -/
private theorem lookupFailed {k : KernelData} {cwd : FsContext} {cred : Credentials} {path : List UInt8}
    {e : Errno} (h : Files.StatResult.lookup k cwd cred path .follow = .failed e) : Ordinary e := by
  unfold Files.StatResult.lookup Files.StatResult.lookupFrom at h
  split at h <;> try contradiction
  split at h <;> cases h
  · decide
  · rename_i err _; cases err <;> decide

local macro "error_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply ret
  | (with_reducible apply fail; first | decide | apply pathErr)
  | with_reducible apply lift'
  | with_reducible apply lookup
  | (with_reducible refine bind' ?_ (fun _ => ?_))
  | with_reducible apply branch
  | split)

theorem copy_pointersLoop (fuel address : Nat) (reversed : List Nat) :
    Copy ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers.loop)
      fuel address reversed) := by
  induction fuel generalizing address reversed with
  | zero =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
        `LinuxUser.Syscalls.Execve.pointers.loop))))
    exact fail (by decide)
  | succ fuel ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
        `LinuxUser.Syscalls.Execve.pointers.loop))))
    repeat' first
      | with_reducible exact ih _ _
      | error_step

set_option maxHeartbeats 900000 in
theorem copy_pointers (address : Nat) :
    Copy ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers)
      address) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers))))
  repeat' first
    | with_reducible exact copy_pointersLoop ..
    | error_step

/-- The stack-growth gap of the argument copy stops the call. -/
theorem copy_growthGap :
    Copy (privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.growthGap) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.growthGap))))
  exact lift' _

theorem copy_strings (pointers : List Nat) (budget used : Nat) (mayFail : Nat → Bool) :
    Copy ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.strings)
      pointers budget used mayFail) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.strings))))
  repeat' first
    | (refine loop _ _ _ (fun address state => ?_))
    | with_reducible exact copy_growthGap
    | error_step

set_option maxHeartbeats 1600000 in
theorem copy_input (path : List UInt8) (argv envp stackLimit : Nat) (mayFail : Nat → Bool) :
    Copy ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.input)
      path argv envp stackLimit mayFail) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.input))))
  repeat' first
    | with_reducible exact copy_pointers _
    | with_reducible exact copy_strings ..
    | with_reducible exact copy_growthGap
    | error_step

/-! ## Loader failures -/

private def SafeFailure : Loader.Failure → Prop
  | .refused n _ => Errno.restartCode? (BitVec.ofInt 64 (-(n : Int))) = none
  | _ => True

private theorem refusedConcrete {n : Nat} {msg : String}
    (h : Errno.restartCode? (BitVec.ofInt 64 (-(n : Int))) = none) : SafeFailure (.refused n msg) := h

private theorem refusedOf {e : Errno} {msg : String} (h : Ordinary e) : SafeFailure (.refused e.val msg) := h

private def SafeOption (opt : Option Loader.Failure) := ∀ f, opt = some f → SafeFailure f

private theorem check (q : Bool) (f : Loader.Failure) (safe : SafeFailure f) : SafeOption (Loader.failsIf q f) := by
  cases q <;> intro x eq <;> cases eq
  exact safe

private theorem fromList (xs : List α) (f : α → Option Loader.Failure) (safe : ∀ x ∈ xs, SafeOption (f x)) :
    SafeOption (xs.findSome? f) := by
  intro err hit
  obtain ⟨l,x,r,rfl,ok,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact safe x (by simp) err ok

private theorem fromChecks (opts : List (Option Loader.Failure)) (safe : ∀ x ∈ opts, SafeOption x) :
    SafeOption (opts.findSome? id) := fromList opts id safe

private theorem optNone : SafeOption none := by intro f h; cases h

private theorem optSome {f : Loader.Failure} (safe : SafeFailure f) : SafeOption (some f) := by
  intro g h; cases h; exact safe

private theorem optPure {f : Loader.Failure} (safe : SafeFailure f) : SafeOption (pure f) := by
  intro g h; cases h; exact safe

private theorem optIte (c : Prop) [Decidable c] {a b : Option Loader.Failure} (left : SafeOption a)
    (right : SafeOption b) : SafeOption (if c then a else b) := by
  split <;> assumption

private theorem optBind {o : Option γ} {g : γ → Option Loader.Failure} (each : ∀ x, SafeOption (g x)) :
    SafeOption (o.bind g) := by
  intro f h
  cases o with
  | none => cases h
  | some x => exact each x f h

local macro "loader_checks" : tactic => `(tactic|
  (apply fromChecks; intro x listed; simp only [List.mem_cons,List.not_mem_nil,or_false] at listed;
   repeat' first
     | (apply check; first | exact True.intro | exact refusedConcrete (by decide) | trivial | decide)
     | (rcases listed with rfl | listed)
     | (subst x)))

private theorem host (h : Loader.Host) : SafeOption (Loader.hostFailure h) := by
  unfold Loader.hostFailure
  loader_checks

private theorem externalPipe (i : Loader.Inherited) : SafeOption (Loader.externalPipeFailure i) := by
  unfold Loader.externalPipeFailure
  split
  · exact optNone
  · (try dsimp only)
    loader_checks

private theorem inherited (i : Loader.Inherited) : SafeOption (Loader.inheritedFailure i) := by
  unfold Loader.inheritedFailure
  loader_checks
  all_goals exact externalPipe i

private theorem limit (e : Loader.Executable) (launch : Loader.Launch) (l : Loader.Layout)
    (interp : Option Loader.Interpreter) : SafeOption (Loader.limitFailure e launch l interp) := by
  unfold Loader.limitFailure
  (try dsimp only)
  loader_checks

private theorem segment (e : Loader.Executable) (launch : Loader.Launch) (bias s) :
    SafeOption (Loader.segmentFailure e launch bias s) := by unfold Loader.segmentFailure; loader_checks

private theorem headerOpt (e : Loader.Executable) : SafeOption e.headerFailure := by
  unfold Loader.Executable.headerFailure
  loader_checks

private theorem headerFailed {e : Loader.Executable} {f} (h : e.headerFailure = some f) : SafeFailure f :=
  headerOpt e f h

/-- One structural step of a proof that an `Option Loader.Failure` names only safe failures. -/
local macro "opt_step" : tactic => `(tactic| first
  | with_reducible exact optNone
  | ((with_reducible apply optSome); first | exact True.intro | exact refusedConcrete (by decide))
  | ((with_reducible apply optPure); first | exact True.intro | exact refusedConcrete (by decide))
  | ((with_reducible apply check); first | exact True.intro | exact refusedConcrete (by decide))
  | with_reducible exact host _
  | with_reducible exact inherited _
  | with_reducible exact limit ..
  | with_reducible exact headerOpt _
  | with_reducible exact segment ..
  | ((with_reducible apply fromChecks); intro x listed;
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed;
      repeat' first | (rcases listed with rfl | listed) | (subst x))
  | (with_reducible refine fromList _ _ (fun _ _ => ?_))
  | with_reducible apply optIte
  | (with_reducible refine optBind (fun _ => ?_))
  | (dsimp +zetaHave only)
  | split)

private theorem mappingOpt (e : Loader.Executable) (launch : Loader.Launch) (mainBias offset : Nat)
    (overlaps : Nat → Nat → Bool) (interp : Loader.Interpreter) :
    SafeOption (Loader.interpreterMappingFailure e launch mainBias offset overlaps interp) := by
  unfold Loader.interpreterMappingFailure
  repeat' opt_step

private theorem mainPieOpt (l : Loader.Layout) (e : Loader.Executable) (launch : Loader.Launch)
    (ch : Loader.Choice) :
    SafeOption ((privconst% LinuxUser.Loader.Failure LinuxUser.Loader.Layout.mainPieFailure) l e launch ch) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Loader.Failure `LinuxUser.Loader.Layout.mainPieFailure))))
  repeat' opt_step

private theorem interpOpt (l : Loader.Layout) (e : Loader.Executable) (launch : Loader.Launch)
    (ch : Loader.Choice) (interp : Loader.Interpreter) :
    SafeOption ((privconst% LinuxUser.Loader.Failure LinuxUser.Loader.Layout.interpreterFailure)
      l e launch ch interp) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Loader.Failure `LinuxUser.Loader.Layout.interpreterFailure))))
  repeat' opt_step
  all_goals exact mappingOpt _ _ _ _ _ _

private theorem launchOpt (l : Loader.Layout) (e : Loader.Executable) (arg : Loader.Input)
    (launch : Loader.Launch) : SafeOption (l.launchFailure e arg launch) := by
  unfold Loader.Layout.launchFailure
  repeat' opt_step

set_option maxHeartbeats 1600000 in
private theorem imageOpt (l : Loader.Layout) (e : Loader.Executable) (launch : Loader.Launch)
    (ch : Loader.Choice) (interp : Option Loader.Interpreter) :
    SafeOption (l.imageFailure e launch ch interp) := by
  unfold Loader.Layout.imageFailure
  repeat' opt_step
  all_goals first | exact mainPieOpt _ _ _ _ | exact interpOpt _ _ _ _ _ | exact mappingOpt _ _ _ _ _ _

private theorem layout (l : Loader.Layout) (e arg launch ch interp) :
    SafeOption (l.failure e arg launch ch interp) := by
  unfold Loader.Layout.failure
  split
  · intro f eq
    cases eq
    exact launchOpt _ _ _ _ _ (by assumption)
  · exact imageOpt _ _ _ _ _

private theorem layoutFailure {l : Loader.Layout} {e arg launch ch interp f}
    (ran : l.failure e arg launch ch interp = some f) : SafeFailure f :=
  layout l e arg launch ch interp f ran

private theorem exceptOkBind {ε α β : Type} (x : α) (k : α → Except ε β) :
    (Except.ok x >>= k) = k x := rfl
private theorem exceptErrorBind {ε α β : Type} (e : ε) (k : α → Except ε β) :
    (Except.error e >>= k) = Except.error e := rfl
private theorem exceptThrowBind {ε α β : Type} (e : ε) (k : α → Except ε β) :
    ((throw e : Except ε α) >>= k) = Except.error e := rfl
private theorem exceptThrow {ε α : Type} (e : ε) : (throw e : Except ε α) = Except.error e := rfl
private theorem exceptPure {ε α : Type} (x : α) : (pure x : Except ε α) = Except.ok x := rfl

set_option linter.unusedSimpArgs false

private theorem fileFailure {contents backing f} (err : Loader.readExecutableFile contents backing = .error f) :
    SafeFailure f := by
  unfold Loader.readExecutableFile at err
  revert err
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Loader.Read `LinuxUser.Loader.regularFile))))
  intro err
  repeat' first
    | (cases err <;> first | exact True.intro | exact refusedConcrete (by decide))
    | (simp only [exceptOkBind, exceptErrorBind, exceptThrowBind, exceptThrow, exceptPure] at err)
    | (dsimp +zetaHave only at err)
    | split at err

private theorem interpFileFailure {file fs backing f}
    (err : Loader.readInterpreterFile file fs backing = .error f) : SafeFailure f := by
  unfold Loader.readInterpreterFile at err
  revert err
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Loader.Read `LinuxUser.Loader.regularFile))))
  intro err
  repeat' first
    | (cases err <;> first | exact True.intro | exact refusedConcrete (by decide))
    | (simp only [exceptOkBind, exceptErrorBind, exceptThrowBind, exceptThrow, exceptPure] at err)
    | (dsimp +zetaHave only at err)
    | split at err

private theorem pathFailure {e : Loader.Executable} {f} (err : e.interpreterPath = .error f) : SafeFailure f := by
  unfold Loader.Executable.interpreterPath at err
  repeat' first
    | (cases err <;> first | exact True.intro | exact refusedConcrete (by decide))
    | (simp only [exceptOkBind, exceptErrorBind, exceptThrowBind, exceptThrow, exceptPure] at err)
    | (dsimp +zetaHave only at err)
    | split at err

/-! ## The open of the executable or the interpreter -/

private abbrev OptSafe (o : Option Errno) : Prop := ∀ e, o = some e → Ordinary e
private abbrev ImplSafe (impl : FileSystemImplementation) : Prop :=
  ∀ e, impl.openCallbackErrors.contains e = true → Ordinary e

private theorem optHit {e : Errno} (h : OptSafe (some e)) : Ordinary e := h e rfl

private theorem listSafe : ∀ (l : List Errno),
    (l.all fun e => decide (Errno.restartCode? e.result = none)) = true →
    ∀ e, l.contains e = true → Ordinary e := by
  intro l all e mem
  exact of_decide_eq_true (List.all_eq_true.mp all e (List.contains_iff_mem.mp mem))

private theorem filterSafe {o : Option Errno} {p : Errno → Bool} (safe : ∀ e, p e = true → Ordinary e) :
    OptSafe (o.filter p) :=
  fun e h => safe e (Option.filter_eq_some_iff.mp h).2

private theorem errnoOfBeq {e e' : Errno} (v : (e == e') = true) : e = e' := by
  first | exact eq_of_beq v | exact Subtype.ext (eq_of_beq v) | simpa using v

private theorem storageSafe {e : Errno} (h : (Files.LookupStorageError.ofErrno? e).isSome = true) :
    Ordinary e := by
  unfold Files.LookupStorageError.ofErrno? at h
  split at h
  · rename_i v
    obtain rfl := errnoOfBeq v
    decide
  · split at h
    · rename_i v
      obtain rfl := errnoOfBeq v
      decide
    · split at h
      · rename_i v
        obtain rfl := errnoOfBeq v
        decide
      · exact absurd h (by decide)

private theorem storageFilter {o : Option Errno} {e : Errno}
    (h : o.filter (fun error => (Files.LookupStorageError.ofErrno? error).isSome) = some e) : Ordinary e :=
  storageSafe (Option.filter_eq_some_iff.mp h).2

private theorem implOfType {type : FileSystemType} {impl : FileSystemImplementation}
    (h : type.properties.implementation = some impl) : ImplSafe impl := by
  cases type <;> simp only [FileSystemType.properties] at h <;> (try cases h) <;>
    exact listSafe _ (by decide)

private theorem checkedSafe {md : FileMetadata} {impl : FileSystemImplementation}
    (h : Files.checkedOpenImplementation md = .ok impl) : ImplSafe impl := by
  unfold Files.checkedOpenImplementation at h
  repeat' first
    | (cases h; first | exact implOfType (by assumption) | done)
    | (dsimp +zetaHave only at h)
    | split at h

private theorem checkSafe {fs cred file md f}
    (err : Loader.checkExecAccess fs cred file md = .error f) : SafeFailure f := by
  unfold Loader.checkExecAccess at err
  repeat' first
    | (cases err <;> first | exact True.intro | exact refusedConcrete (by decide))
    | (simp only [exceptOkBind, exceptErrorBind, exceptThrowBind, exceptThrow, exceptPure] at err)
    | (dsimp +zetaHave only at err)
    | split at err

private theorem implSafe {fs cred file md impl}
    (h : Loader.checkExecAccess fs cred file md = .ok impl) : ImplSafe impl := by
  unfold Loader.checkExecAccess at h
  repeat' first
    | (cases h; first | exact checkedSafe (by assumption) | done)
    | (simp only [exceptOkBind, exceptErrorBind, exceptThrowBind, exceptThrow, exceptPure] at h)
    | (dsimp +zetaHave only at h)
    | split at h

private theorem leadingValue {p : Errno → Bool} {ctx last : Context} {o : Option Errno}
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readLeadingErrno?) p).run ctx =
      .ok (o, last)) : ∀ e, o = some e → p e = true := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.readLeadingErrno?))))
  intro ran
  obtain ⟨x, mid, _, tail⟩ := run_bind_ok ran
  cases tail
  intro e hit
  cases x with
  | none => cases hit
  | some y => cases hit; exact y.property

/-- Every failure a run of `x` returns is safe, and every value it returns is in `P`. -/
def Guards {α : Type} (P : α → Prop) (x : ExceptT Loader.Failure SysM α) : Prop :=
  ∀ {c last : Context} {r : Except Loader.Failure α}, x.run.run c = .ok (r,last) →
    (∀ f, r = .error f → SafeFailure f) ∧ (∀ v, r = .ok v → P v)

namespace Guards

theorem bind {P : β → Prop} (Q : α → Prop) {x : ExceptT Loader.Failure SysM α}
    {f : α → ExceptT Loader.Failure SysM β} (first : Guards Q x) (rest : ∀ a, Q a → Guards P (f a)) :
    Guards P (x >>= f) := by
  intro c last r ran
  rw [ExceptT.run_bind] at ran
  obtain ⟨r0,mid,run1,tail⟩ := run_bind_ok ran
  cases r0 with
  | ok a => exact rest a ((first run1).2 a rfl) tail
  | error e =>
    cases tail
    exact ⟨fun g eq => (by cases eq; exact (first run1).1 _ rfl), fun v eq => (by cases eq)⟩

theorem ret {P : α → Prop} {a : α} (holds : P a) : Guards P (pure a : ExceptT Loader.Failure SysM α) := by
  intro c last r ran
  cases ran
  exact ⟨fun g eq => (by cases eq), fun v eq => (by cases eq; exact holds)⟩

theorem fail {P : α → Prop} {e : Loader.Failure} (safe : SafeFailure e) :
    Guards P (throw e : ExceptT Loader.Failure SysM α) := by
  intro c last r ran
  cases ran
  exact ⟨fun g eq => (by cases eq; exact safe), fun v eq => (by cases eq)⟩

theorem stop {P : α → Prop} (e : Stop) :
    Guards P (liftM (throw e : SysM α) : ExceptT Loader.Failure SysM α) := by
  intro c last r ran
  cases ran

theorem lift {op : SysM α} : Guards (fun _ => True) (liftM op : ExceptT Loader.Failure SysM α) := by
  intro c last r ran
  change (Except.ok <$> op).run c = _ at ran
  rw [StateT.run_map] at ran
  cases h : op.run c with
  | error err => rw [h] at ran; cases ran
  | ok pair =>
    obtain ⟨v,u⟩ := pair
    rw [h] at ran
    cases ran
    exact ⟨fun g eq => (by cases eq), fun _ _ => trivial⟩

theorem leading {p : Errno → Bool} (safe : ∀ e, p e = true → Ordinary e) :
    Guards OptSafe (liftM ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readLeadingErrno?) p) :
      ExceptT Loader.Failure SysM (Option Errno)) := by
  intro c last r ran
  change (Except.ok <$> (privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readLeadingErrno?) p).run c
    = _ at ran
  rw [StateT.run_map] at ran
  cases h : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readLeadingErrno?) p).run c with
  | error err => rw [h] at ran; cases ran
  | ok pair =>
    obtain ⟨v,u⟩ := pair
    rw [h] at ran
    cases ran
    exact ⟨fun g eq => (by cases eq), fun o eq e hit => (by cases eq; exact safe e (leadingValue h e hit))⟩

theorem branch {P : α → Prop} (c : Prop) [Decidable c] (yes no : ExceptT Loader.Failure SysM α)
    (left : Guards P yes) (right : Guards P no) : Guards P (if c then yes else no) := by
  split <;> assumption

theorem share {P : α → Prop} {v : β → ExceptT Loader.Failure SysM α}
    {b : (β → ExceptT Loader.Failure SysM α) → ExceptT Loader.Failure SysM α} (each : ∀ y, Guards P (v y))
    (body : ∀ j, (∀ y, Guards P (j y)) → Guards P (b j)) : Guards P (b v) :=
  body v each

/-- A join point whose callers each establish `Q` of its argument: the open's allocation and
callback failures (`OptSafe`), its checked implementation (`ImplSafe`). -/
theorem shareWith {P : α → Prop} (Q : β → Prop) {v : β → ExceptT Loader.Failure SysM α}
    {b : (β → ExceptT Loader.Failure SysM α) → ExceptT Loader.Failure SysM α}
    (each : ∀ y, Q y → Guards P (v y))
    (body : ∀ j, (∀ y, Q y → Guards P (j y)) → Guards P (b j)) : Guards P (b v) :=
  body v each

/-- `refuseBefore` (private) fails with `failure`, or stops. -/
theorem refuseBefore {P : α → Prop} {failure : Loader.Failure} (pending : Option Errno)
    (safe : SafeFailure failure) :
    Guards P ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuseBefore)
      (α := α) failure pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.refuseBefore))))
  repeat' first
    | execve_jp
    | execve_let
    | with_reducible exact Guards.fail safe
    | ((with_reducible refine Guards.bind (fun _ => False) ?_ (fun _ h => h.elim));
        with_reducible exact Guards.stop _)
    | with_reducible apply Guards.branch
    | (try dsimp (config := { zeta := false }) only) <;> split

/-- The executable's lookup: a failed lookup's errno. -/
theorem replySafe {k : KernelData} {cwd : FsContext} {cred : Credentials} {path : List UInt8} {msg : String} :
    Guards (fun _ => True)
      (ExceptT.mk (do return (← (Files.StatResult.lookup k cwd cred path .follow).reply).mapError (fun error =>
        Loader.Failure.refused error.val msg)) :
        ExceptT Loader.Failure SysM Files.StatResult.FoundFile) := by
  intro c last r ran
  obtain ⟨x, mid, got, tail⟩ := run_bind_ok ran
  cases tail
  cases x with
  | ok a => exact ⟨fun g eq => (by cases eq), fun _ _ => trivial⟩
  | error e =>
    exact ⟨fun g eq => (by cases eq; exact refusedOf (lookup k cwd cred path got)), fun v eq => (by cases eq)⟩

end Guards

open Lean Elab Tactic Meta in
/-- Close `Guards P (j a)` by a join point's proof `∀ y, Q y → Guards P (j y)` and `Q a` from the
context. -/
elab "errno_guard_jp" : tactic => withMainContext do
  let goal ← getMainGoal
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    unless ty.isForall do continue
    let isJp ← forallTelescope ty fun _ body =>
      pure (body.isApp && body.appArg!.getAppFn.isFVar)
    unless isJp do continue
    let saved ← saveState
    try
      let gs ← withReducible (goal.apply h.toExpr)
      for g in gs do
        g.assumption
      replaceMainGoal []
      return
    catch _ => saved.restore
  throwError "errno_guard_jp: no join point proof applies"

open Lean Elab Tactic Meta in
/-- Share a join point of `openExecutable` that takes the open's allocation or callback failure
(`OptSafe`) or its checked implementation (`ImplSafe`), with the fact each caller establishes. -/
elab "errno_guard_let" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isApp do throwError "errno_guard_let: no step"
  let op := target.appArg!.headBeta
  let .letE name type value body _ := op | throwError "errno_guard_let: no let"
  let .forallE _ dom _ _ := type | throwError "errno_guard_let: no join point"
  let b ← Term.exprToSyntax (.lam name type body .default)
  let v ← Term.exprToSyntax value
  if dom.isAppOfArity ``Option 1 then
    evalTactic (← `(tactic|
      refine Guards.shareWith OptSafe (v := $v) (b := $b) (fun _ _ => ?_) (fun _ _ => ?_)))
  else if dom.isConstOf ``FileSystemImplementation then
    evalTactic (← `(tactic|
      refine Guards.shareWith ImplSafe (v := $v) (b := $b) (fun _ _ => ?_) (fun _ _ => ?_)))
  else throwError "errno_guard_let: no fact for this join point"

/-- A refusal whose errno is known: a concrete one, or one that a lookup, a reply-chosen failure
filtered by its errnos, or `checkExecAccess` gives. -/
local macro "safe_close" : tactic => `(tactic| first
  | exact True.intro
  | exact refusedConcrete (by decide)
  | (unfold Loader.emptyPathExecFailure; exact refusedConcrete (by decide))
  | exact refusedOf (lookupFailed (by assumption))
  | exact refusedOf (storageFilter (by assumption))
  | exact refusedOf (optHit (by assumption))
  | exact checkSafe (by assumption)
  | (apply refusedOf; solve_by_elim))

/-- One structural step of the walk of `openExecutable`. -/
local macro "guard_step" : tactic => `(tactic| first
  | execve_jp
  | errno_guard_jp
  | errno_guard_let
  | execve_let
  | with_reducible exact Guards.stop _
  | with_reducible exact Guards.ret trivial
  | with_reducible exact Guards.ret (implSafe (by assumption))
  | with_reducible exact Guards.fail (by safe_close)
  | with_reducible exact Guards.refuseBefore _ (by safe_close)
  | with_reducible exact Guards.lift
  | with_reducible exact Guards.replySafe
  | ((with_reducible refine Guards.bind OptSafe (Guards.ret (filterSafe ?_)) (fun _ _ => ?_));
      first | exact listSafe _ (by decide) | assumption)
  | ((with_reducible refine Guards.bind OptSafe (Guards.leading ?_) (fun _ _ => ?_));
      first | exact listSafe _ (by decide) | assumption)
  | with_reducible refine Guards.bind ImplSafe ?_ (fun _ _ => ?_)
  | ((with_reducible refine Guards.bind (fun _ => False) ?_ (fun _ h => h.elim));
      first
        | with_reducible exact Guards.fail (by safe_close)
        | with_reducible exact Guards.stop _
        | with_reducible exact Guards.refuseBefore _ (by safe_close))
  | with_reducible refine Guards.bind (fun _ => True) ?_ (fun _ _ => ?_)
  | with_reducible apply Guards.branch
  | (try dsimp (config := { zeta := false }) only) <;> split)

set_option maxHeartbeats 6400000 in
/-- `openExecutable` (the executable, or an interpreter) refuses only with an ordinary
errno: a concrete one, a lookup's, or a reply-chosen allocation, storage or open-callback failure,
which it admits only from its filesystem's list. -/
theorem openSafe (path : List UInt8) (interpreter : Option (Option Errno)) :
    Guards (fun _ => True) (LinuxLemmas.Execve.openExecutable path interpreter) := by
  unfold LinuxLemmas.Execve.openExecutable
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
      `LinuxUser.Syscalls.Execve.openExecutable))))
  repeat' guard_step

open Procs.Retry.Write

def Value : Outcome → Prop
  | .returns v => Errno.restartCode? v = none
  | _ => True

private abbrev Good (op : SysM Outcome) := Produces op Value

private theorem valuePure (o : Outcome) (h : Value o) : Good (pure o) := @produces_ret _ _ _ h
private theorem errnoPure (e : Errno) (h : Ordinary e) : Good (pure (.returns e.result)) := valuePure (.returns e.result) h
private theorem exitPure : Good (pure .exits) := valuePure .exits True.intro
private theorem installPure (ip sp) : Good (pure (.executes ip sp)) := valuePure (.executes ip sp) True.intro
private theorem blockedPure : Good (pure .blocked) := valuePure .blocked True.intro
private theorem ifGood (cond : Prop) [Decidable cond] (a b : SysM Outcome)
    (left : cond → Good a) (right : ¬cond → Good b) : Good (if cond then a else b) := by
  by_cases h : cond
  · simpa only [ite_eq_left h] using left h
  · simpa only [ite_eq_right h] using right h

private theorem copes {op : ExceptT Errno SysM α} {f : Except Errno α → SysM Outcome}
    (good : Copy op) (yes : ∀ x, Good (f (.ok x))) (no : ∀ e, Ordinary e → Good (f (.error e))) :
    Good (op.run >>= f) := by
  intro c last v ran
  obtain ⟨res,mid,first,tail⟩ := run_bind_ok ran
  cases res with
  | ok x => exact yes _ tail
  | error e => exact no _ (good first) tail

private theorem fcopes {op : ExceptT Loader.Failure SysM α} {f : Except Loader.Failure α → SysM Outcome}
    {P : α → Prop} (good : Guards P op) (yes : ∀ x, Good (f (.ok x)))
    (no : ∀ e, SafeFailure e → Good (f (.error e))) : Good (op.run >>= f) := by
  intro c last v ran
  obtain ⟨res,mid,first,tail⟩ := run_bind_ok ran
  cases res with
  | ok x => exact yes _ tail
  | error e => exact no _ ((good first).1 e rfl) tail

private theorem refuse (f : Loader.Failure) (safe : SafeFailure f) :
    Good ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuse) f) := by
  cases f with
  | refused n msg => exact valuePure (.returns (BitVec.ofInt 64 (- (n : Int)))) safe
  | _ => exact produces_throw _ _

private theorem fatal (file : FileId) :
    Good ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  unfold Exit.fatal
  repeat' first
    | (with_reducible exact exitPure)
    | with_reducible refine produces_bind (fun _ => ?_)
    | dsimp only
    | split

private theorem complete (work : PendingExec) : Good (Execve.complete work) := by
  unfold Execve.complete
  repeat' (try dsimp only) <;> first
    | with_reducible apply installPure
    | with_reducible apply fatal
    | with_reducible refine produces_bind (fun _ => ?_)
    | split

private theorem early {stop : Stop} {f : α → SysM Outcome} : Good ((throw stop : SysM α) >>= f) := by
  rintro _ _ _ ⟨⟩

set_option maxHeartbeats 4000000 in
theorem executeValue (raw : RawArguments) : Good (Execve.execute raw) := by
  unfold Execve.execute
  repeat' (try dsimp only) <;> first
    | with_reducible exact blockedPure
    | (with_reducible apply errnoPure; first | assumption | apply pathErr | decide)
    | (with_reducible apply ifGood <;> intro branch)
    | with_reducible apply complete
    | with_reducible apply early
    | with_reducible apply produces_throw
    | (with_reducible refine fcopes (openSafe _ _) (fun _ => ?_) (fun _ h => ?_))
    | (with_reducible refine copes (copy_input ..) (fun _ => ?_) (fun _ h => ?_))
    | (with_reducible apply refuse; first
        | assumption
        | exact fileFailure (by assumption)
        | exact layoutFailure (by assumption)
        | exact headerFailed (by assumption)
        | exact pathFailure (by assumption)
        | exact interpFileFailure (by assumption)
        | exact refusedConcrete (by decide))
    | with_reducible refine produces_bind (fun _ => ?_)
    | split

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecErrno
