import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecDescriptionHistory
import ProvableZdr.Gate.Proof.Sub.ChildSetup.PendingMappings
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.InputRead

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files
open Sub.ExecIsolation Sub.ChildExecPath Walk Execs

/-! ## The kernel with the caller's RLIMIT_NPROC flag cleared

lean-x86: after copying the pathname, `Execve.execute` clears the caller's
`credentials.processLimitFlag` (`LinuxLemmas.Execve.limitCleared`) when it was `.possible`. The open and
the argument copy then read a kernel that differs from the pending one only in that task row. -/

private theorem inp_cleared_task {k : KernelData} {tid : Tid} {t : Task} (current : k.current = some tid) :
    (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).currentTask? = some (LinuxLemmas.Execve.limitCleared t) := by
  show (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).current.bind
    (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).task? = _
  rw [show (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).current = some tid from current, Option.bind_some,
    task?_setTask, if_pos rfl]

private theorem inp_cleared_space {k : KernelData} {tid : Tid} {t : Task} (current : k.current = some tid)
    (found : k.task? tid = some t) :
    (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).currentSpace? = k.currentSpace? := by
  unfold KernelData.currentSpace?
  rw [inp_cleared_task current]
  simp only [KernelData.currentTask?, current, Option.bind_some, found]
  rfl

private theorem inp_cleared_fs {k : KernelData} {tid : Tid} {t : Task} (current : k.current = some tid)
    (found : k.task? tid = some t) :
    (k.setTask tid (LinuxLemmas.Execve.limitCleared t)).currentFsContext? = k.currentFsContext? := by
  unfold KernelData.currentFsContext?
  rw [inp_cleared_task current]
  simp only [KernelData.currentTask?, current, Option.bind_some, found]
  rfl

private theorem inp_access_cleared {k : KernelData} {tid : Tid} {t : Task} (current : k.current = some tid)
    (found : k.task? tid = some t) {a n : Nat} (ok : VM.AccessOk k .read a n) :
    VM.AccessOk (k.setTask tid (LinuxLemmas.Execve.limitCleared t)) .read a n := by
  intro task cur
  rw [inp_cleared_task current] at cur
  cases cur
  exact ok t (by simp only [KernelData.currentTask?, current, Option.bind_some, found])

private theorem inp_buffer_cleared {k k' : KernelData} {sp : AddressSpace} {a : Nat} {bs : List UInt8}
    (b : KernelBuffer k sp a bs) (space : k'.currentSpace? = k.currentSpace?)
    (backing : k'.backing = k.backing) : KernelBuffer k' sp a bs where
  space := space.trans b.space
  bound := b.bound
  full := by rw [backing]; exact b.full
  byte := by rw [backing]; exact b.byte

private theorem inp_vectors_cleared {k k' : KernelData} {sp : AddressSpace} (v : NativeVectors k sp)
    (space : k'.currentSpace? = k.currentSpace?) (backing : k'.backing = k.backing)
    (access : ∀ a n, VM.AccessOk k .read a n → VM.AccessOk k' .read a n) : NativeVectors k' sp where
  pointer j := ⟨inp_buffer_cleared (v.pointer j).buffer space backing, (v.pointer j).decode⟩
  empty := ⟨inp_buffer_cleared v.empty.buffer space backing, v.empty.decode⟩
  string j := ⟨inp_buffer_cleared (v.string j).buffer space backing, (v.string j).nonzero,
    (v.string j).short, access _ _ (v.string j).word⟩
  path := ⟨inp_buffer_cleared v.path.buffer space backing, v.path.nonzero, v.path.short,
    access _ _ v.path.word⟩

/-! ## The executable's open: its failures are refusals -/

private theorem inp_run_bind_ok {α β : Type} {a : SysM α} {f : α → SysM β} {ctx last : Context} {v : β}
    (ran : (a >>= f).run ctx = .ok (v, last)) :
    ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .ok (v, last) := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error stop => rw [first] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [first] at ran
    exact ⟨x, mid, rfl, ran⟩

/-- Every run of `x` from a state with kernel `k` that does not stop leaves the kernel `k`, returns a
value in `P`, or returns a refusal (`Loader.Failure.refused`), never another failure. -/
def OpenRefuses {α : Type} (k : KernelData) (P : α → Prop)
    (x : ExceptT Loader.Failure SysM α) : Prop :=
  ∀ {ctx last : Context} {r : Except Loader.Failure α}, ctx.kernel = k → x.run.run ctx = .ok (r, last) →
    last.kernel = k ∧ (∀ f, r = .error f → ∃ n m, f = .refused n m) ∧ (∀ v, r = .ok v → P v)

namespace OpenRefuses

theorem bind {α β : Type} {k : KernelData} {P : β → Prop} (Q : α → Prop)
    {x : ExceptT Loader.Failure SysM α} {f : α → ExceptT Loader.Failure SysM β}
    (first : OpenRefuses k Q x) (rest : ∀ a, Q a → OpenRefuses k P (f a)) :
    OpenRefuses k P (x >>= f) := by
  intro ctx last r at0 ran
  rw [ExceptT.run_bind] at ran
  obtain ⟨r1, mid, run1, tail⟩ := inp_run_bind_ok ran
  obtain ⟨atMid, fails, vals⟩ := first at0 run1
  cases r1 with
  | ok a => exact rest a (vals a rfl) atMid tail
  | error e =>
    cases tail
    exact ⟨atMid, fun f h => by cases h; exact fails e rfl, fun v h => by cases h⟩

/-- A step that returns only `a0`, followed by the rest at `a0`. -/
theorem bind_eq {α β : Type} {k : KernelData} {P : β → Prop} (a0 : α)
    {x : ExceptT Loader.Failure SysM α} {f : α → ExceptT Loader.Failure SysM β}
    (first : OpenRefuses k (fun a => a = a0) x) (rest : OpenRefuses k P (f a0)) :
    OpenRefuses k P (x >>= f) :=
  bind (fun a => a = a0) first (fun _ isValue => isValue ▸ rest)

theorem ret {α : Type} {k : KernelData} {P : α → Prop} {a : α} (holds : P a) :
    OpenRefuses k P (pure a : ExceptT Loader.Failure SysM α) := by
  intro ctx last r at0 ran
  cases ran
  exact ⟨at0, fun f h => (by cases h), fun v h => by cases h; exact holds⟩

theorem fail {α : Type} {k : KernelData} {P : α → Prop} (e : Loader.Failure)
    (refused : ∃ n m, e = .refused n m) : OpenRefuses k P (throw e : ExceptT Loader.Failure SysM α) := by
  intro ctx last r at0 ran
  cases ran
  exact ⟨at0, fun f h => by cases h; exact refused, fun v h => by cases h⟩

theorem stop {α : Type} {k : KernelData} {P : α → Prop} (e : Stop) :
    OpenRefuses k P (liftM (throw e : SysM α) : ExceptT Loader.Failure SysM α) := by
  intro ctx last r _ ran
  cases ran

theorem branch {α : Type} {k : KernelData} {P : α → Prop} (c : Prop) [Decidable c]
    (yes no : ExceptT Loader.Failure SysM α) (left : OpenRefuses k P yes) (right : OpenRefuses k P no) :
    OpenRefuses k P (if c then yes else no) := by
  split <;> assumption

/-- A test that is decided false: only the `else` arm runs. Tried before `execve_let`, it takes the
arm through the join point's `let`, so the arm sees the join point's body with its argument. -/
theorem branch_false {α : Type} {k : KernelData} {P : α → Prop} {c : Prop} [Decidable c]
    {yes no : ExceptT Loader.Failure SysM α} (fails : ¬ c) (right : OpenRefuses k P no) :
    OpenRefuses k P (if c then yes else no) := by
  rwa [if_neg fails]

theorem mono {α : Type} {k : KernelData} {P Q : α → Prop} {x : ExceptT Loader.Failure SysM α}
    (h : ∀ a, P a → Q a) (walk : OpenRefuses k P x) : OpenRefuses k Q x := by
  intro ctx last r at0 ran
  obtain ⟨at1, fails, vals⟩ := walk at0 ran
  exact ⟨at1, fails, fun v e => h v (vals v e)⟩

theorem lift {α : Type} {k : KernelData} {op : SysM α} (reads : LinuxLemmas.Execve.Reads op) :
    OpenRefuses k (fun _ => True) (liftM op : ExceptT Loader.Failure SysM α) := by
  intro ctx last r at0 ran
  have kept := ((LinuxLemmas.Execve.ExceptReads.lift (ε := Loader.Failure) reads : LinuxLemmas.Execve.Reads _) ran).trans at0
  cases r with
  | ok v => exact ⟨kept, fun f h => (by cases h), fun _ _ => trivial⟩
  | error f =>
    exfalso
    change (do let (value, last) ← op.run ctx; pure (Except.ok value, last)) = _ at ran
    cases hop : op.run ctx with
    | error e => rw [hop] at ran; cases ran
    | ok p => rw [hop] at ran; cases ran

theorem get_bind {α : Type} {k : KernelData} {P : α → Prop}
    {f : Context → ExceptT Loader.Failure SysM α}
    (rest : ∀ c : Context, c.kernel = k → OpenRefuses k P (f c)) :
    OpenRefuses k P (liftM (get : SysM Context) >>= f) := by
  intro ctx last r at0 ran
  rw [ExceptT.run_bind] at ran
  obtain ⟨r1, mid, run1, tail⟩ := inp_run_bind_ok ran
  cases run1
  exact rest ctx at0 at0 tail

theorem share {α β : Type} {k : KernelData} {P : α → Prop} {v : β → ExceptT Loader.Failure SysM α}
    {b : (β → ExceptT Loader.Failure SysM α) → ExceptT Loader.Failure SysM α}
    (each : ∀ y, OpenRefuses k P (v y))
    (body : ∀ j, (∀ y, OpenRefuses k P (j y)) → OpenRefuses k P (b j)) : OpenRefuses k P (b v) :=
  body v each

/-- `refuseBefore` (private) of a refusal fails with that refusal or stops. -/
theorem refuseBefore {α : Type} {k : KernelData} {P : α → Prop} (failure : Loader.Failure)
    (pending : Option Errno) (refused : ∃ n m, failure = .refused n m) :
    OpenRefuses k P ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuseBefore)
      (α := α) failure pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.refuseBefore))))
  repeat' first
    | execve_jp
    | execve_let
    | with_reducible exact OpenRefuses.fail _ refused
    | ((with_reducible refine OpenRefuses.bind (fun _ => False) ?_ (fun _ h => h.elim));
        with_reducible exact OpenRefuses.stop _)
    | with_reducible apply OpenRefuses.branch
    | (try dsimp (config := { zeta := false }) only) <;> split

/-- The executable's lookup (no interpreter): the reply of a lookup, whose errno is a refusal. -/
theorem reply {k : KernelData} {result : Files.StatResult.LookupResult}
    {g : Errno → Loader.Failure} (refused : ∀ e, ∃ n m, g e = .refused n m) :
    OpenRefuses k (fun a => result = .found a)
      (ExceptT.mk (do return (← result.reply).mapError g) :
        ExceptT Loader.Failure SysM Files.StatResult.FoundFile) := by
  intro ctx last r at0 ran
  obtain ⟨x, mid, got, tail⟩ := inp_run_bind_ok ran
  have kept := (LinuxLemmas.Execve.Reads.reply result got).trans at0
  cases x with
  | error e =>
    cases tail
    exact ⟨kept, fun f h => by cases h; exact refused e, fun v h => by cases h⟩
  | ok a =>
    cases tail
    exact ⟨kept, fun f h => (by cases h), fun v h => by cases h; exact reply_found got⟩

end OpenRefuses

private theorem inp_engine_found {k : KernelData}
    (looked : ∀ cwd cred, StatResult.lookup k cwd cred enginePath .follow = .found ⟨4,metadata .regular 0o555⟩)
    {cwd : FsContext} {cred : Credentials} {a : Files.StatResult.FoundFile}
    (hit : StatResult.lookup k cwd cred enginePath .follow = .found a) : a = ⟨4,metadata .regular 0o555⟩ :=
  (StatResult.LookupResult.found.inj ((looked cwd cred).symm.trans hit)).symm

/-- The access check of the measured inode refuses or passes: its metadata has no ACL and plain
inode features on tmpfs, so neither `.unsupported` branch of `Loader.checkExecAccess` is taken. -/
private theorem inp_access_refused (fs : FileSystem) (cred : Credentials) {f : Loader.Failure}
    (bad : Loader.checkExecAccess fs cred 4 (metadata .regular 0o555) = .error f) :
    ∃ n m, f = .refused n m := by
  have acl : checkPermission (metadata .regular 0o555) cred { execute := true } ≠ .unmodeledAcl := by
    unfold checkPermission
    have off : (metadata .regular 0o555).hasAcl = false := rfl
    simp only [off, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split <;> (intro h; cases h)
  obtain ⟨i, impl⟩ : ∃ i, Files.checkedOpenImplementation (metadata .regular 0o555) = .ok i := ⟨_, rfl⟩
  unfold Loader.checkExecAccess at bad
  repeat' split at bad
  all_goals first
    | (cases bad; exact ⟨_, _, rfl⟩)
    | (cases bad; done)
    | (exfalso; exact acl (by assumption))
    | (exfalso
       have wrong := ‹Files.checkedOpenImplementation (metadata .regular 0o555) = .error _›
       rw [impl] at wrong
       cases wrong)

set_option hygiene false in
/-- One step of the walk of the executable's open that classifies what it returns. -/
local macro "refuse_step" : tactic => `(tactic| first
  | execve_jp
  | with_reducible refine OpenRefuses.branch_false (by decide) ?_
  | execve_let
  | ((with_reducible refine OpenRefuses.get_bind (fun _ hk => ?_)); subst hk)
  | with_reducible exact OpenRefuses.stop _
  | ((with_reducible refine OpenRefuses.refuseBefore _ _ ?_); exact ⟨_, _, rfl⟩)
  | with_reducible exact OpenRefuses.ret rfl
  | with_reducible exact OpenRefuses.ret trivial
  | with_reducible exact OpenRefuses.ret (inp_engine_found looked (by assumption))
  | with_reducible exact OpenRefuses.lift LinuxLemmas.Execve.Reads.task
  | with_reducible exact OpenRefuses.lift LinuxLemmas.Execve.Reads.fsContext
  | with_reducible exact OpenRefuses.lift (LinuxLemmas.Execve.except_readLeadingErrno _)
  | with_reducible exact (OpenRefuses.mono (fun _ hit => inp_engine_found looked hit)
      (OpenRefuses.reply (fun _ => ⟨_, _, rfl⟩)))
  | ((with_reducible refine OpenRefuses.fail _ ?_);
      first
        | exact ⟨_, _, rfl⟩
        | exact inp_access_refused _ _ (by assumption))
  | ((with_reducible refine OpenRefuses.bind (fun _ => False) ?_ (fun _ h => h.elim));
      first
        | with_reducible exact OpenRefuses.stop _
        | ((with_reducible refine OpenRefuses.refuseBefore _ _ ?_); exact ⟨_, _, rfl⟩))
  | with_reducible refine OpenRefuses.bind_eq (⟨4,metadata .regular 0o555⟩ : Files.StatResult.FoundFile) ?_ ?_
  | with_reducible refine OpenRefuses.bind (fun _ => True) ?_ (fun _ _ => ?_)
  | with_reducible apply OpenRefuses.branch
  | (try dsimp (config := { zeta := false }) only) <;> split)

set_option maxHeartbeats 6400000 in
/-- The open of the measured pathname, from a kernel whose lookups of it find inode 4: it keeps the
kernel, returns inode 4, or fails with a refusal (an errno return), never another loader failure. -/
theorem openRefuses_engine {k : KernelData}
    (looked : ∀ cwd cred, StatResult.lookup k cwd cred enginePath .follow =
      .found ⟨4,metadata .regular 0o555⟩) :
    OpenRefuses k (fun a => a = ⟨4,metadata .regular 0o555⟩) (execOpen enginePath) := by
  unfold execOpen LinuxLemmas.Execve.openExecutable
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.openExecutable))))
  repeat' refuse_step

/-- All results of opening the measured pathname, from the pending call's kernel or that kernel with
the caller's RLIMIT_NPROC flag cleared. The open does not stop and keeps the kernel. A lookup gives
the measured inode and metadata; every failure is a refusal (an errno return). -/
theorem openAt {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    (c : Context)
    (same : c.kernel = s.external ∨ c.kernel = s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)) :
    ∃ res last, (execOpen enginePath).run.run c = .ok (res,last) ∧ last.kernel = c.kernel ∧
      (∀ f, res = .ok f → f = ⟨4,metadata .regular 0o555⟩) ∧
      ∀ failure, res = .error failure → ∃ errno why, failure = .refused errno why := by
  obtain ⟨sel,row,ph⟩ := pendingSyscall_lookup call
  have child := (ExecReplyPathProof.child_start src.machine call nr).1
  obtain ⟨_,_,_,cwd,fc⟩ := KernelFrame.task_resources src.machine.procs.choose_spec.tasks row
    (by simp [Task.holdsResources,Task.exitWork,ph])
  have base : s.external.currentFsContext? = some cwd := by
    simp [KernelData.currentFsContext?,fc,KernelData.currentTask?,sel,row]
  obtain ⟨t,current,fs⟩ : ∃ t, c.kernel.currentTask? = some t ∧ c.kernel.currentFsContext? = some cwd := by
    rcases same with same | same <;> rw [same]
    · exact ⟨call.task,by simp [KernelData.currentTask?,sel,row],base⟩
    · exact ⟨_,inp_cleared_task sel,(inp_cleared_fs sel row).trans base⟩
  have looked : ∀ cwd cred, StatResult.lookup c.kernel cwd cred enginePath .follow =
      .found ⟨4,metadata .regular 0o555⟩ := by
    intro cwd cred
    rcases same with same | same <;> rw [same]
    · exact engineLookup inv src cwd cred
    · exact engineLookup inv src cwd cred
  have files : c.kernel.openFiles = s.external.openFiles := by
    rcases same with same | same <;> (rw [same]; try rfl)
  have unmapped : c.kernel.fileMapped 4 = false := by
    rcases same with same | same <;> rw [same]
    · exact Sub.ChildSetup.fileMapped_of_pending_exec inv src child call nr 4
    · exact Sub.ChildSetup.fileMapped_of_pending_exec inv src child call nr 4
  have noUnknown : ((c.kernel.openFiles.openFiles.toList.filter (·.2.writable?.isSome)).any
      (fun (_,f) => f.target.testFile matches .unknown)) = false := by
    apply List.any_eq_false.mpr
    rintro ⟨id,f⟩ mem
    obtain ⟨member,-⟩ := List.mem_filter.mp mem
    have hit : s.external.openFiles.openFiles.get? id = some f := by
      rw [← files]; exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have known := ModeledDescriptions.of_source inv src id f hit
    intro yes
    change (match f.target.testFile with | .unknown => true | _ => false) = true at yes
    cases h : f.target <;> simp [h,OpenTarget.testFile] at yes
    exact known h
  obtain ⟨res,last,ran,-⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecOpen
    ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop.openSafe) (ctx := c) current fs
    (looked cwd t.credentials) noUnknown unmapped rfl
  obtain ⟨kept,fails,vals⟩ := @openRefuses_engine c.kernel looked c last res rfl ran
  exact ⟨res,last,ran,kept,vals,fails⟩

/-! ## The argument copy: it stops only where `mayFail` selects a small count -/

private theorem inp_lifted_run {α : Type} {op : SysM α} {c last : Context} {x : α}
    (done_ : op.run c = .ok (x,last)) :
    ((liftM op : ExceptT Errno SysM α).run).run c = .ok (.ok x,last) := by
  change (do let (value,last) ← op.run c; pure (Except.ok value,last)) = _
  rw [done_]; rfl

/-- `readIfNext` never stops and only reads. -/
private theorem inp_ifNext_run (err : Errno) (c : Context) : ∃ failed last,
    (readIfNext (.error err)).run c = .ok (failed,last) ∧ last.kernel = c.kernel := by
  unfold readIfNext peekAnswer?
  cases left : c.answers with
  | nil => exact ⟨false,c,by simp [StateT.run_bind,StateT.run_get,left] <;> rfl,rfl⟩
  | cons head tail =>
    by_cases same : head = .error err
    · subst head
      have read : readAnswer.run c = .ok (.error err,{c with answers := tail}) := by
        simp [readAnswer,StateT.run_get,StateT.run_bind,left,StateT.run_set] <;> rfl
      have skip : (discard readAnswer : SysM PUnit).run c = .ok (PUnit.unit,{c with answers := tail}) := by
        change (do let (_,next) ← readAnswer.run c; pure (PUnit.unit,next)) = _
        rw [read]; rfl
      exact ⟨true,{c with answers := tail},by
        simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,left,List.head?_cons,
          bne_self_eq_false,Bool.false_eq_true,ite_false,↓reduceIte]
        first | (rw [skip]; rfl) | (simp only [StateT.run_bind,skip]; rfl),rfl⟩
    · exact ⟨false,c,by simp [StateT.run_bind,StateT.run_get,left,same] <;> rfl,rfl⟩

/-- The string copy refuses with `E2BIG`, stops where `mayFail` selects a count up to `bound`, or
copies `xs` having used at most `bound` bytes; it leaves the context as it was. -/
private def InpBounded (op : CopyOp CopiedStrings) (c : Context) (xs : List (List UInt8))
    (mayFail : Nat → Bool) (bound : Nat) : Prop :=
  op.run.run c = .ok (.error .E2BIG,c) ∨
    ((∃ err, op.run.run c = .error err) ∧ ∃ n, n ≤ bound ∧ mayFail n = true) ∨
    ∃ left : Nat × Nat, op.run.run c = .ok (.ok (xs,left),c) ∧ left.2 ≤ bound

private theorem inp_fold (mayFail : Nat → Bool) (order : List (Fin 12)) (c : Context)
    (acc : CopiedStrings) (body : Nat → CopiedStrings → CopyOp (ForInStep CopiedStrings))
    (each : ∀ i (acc : CopiedStrings), (body (argAddress i) acc).run.run c = .ok (.error .E2BIG,c) ∨
      ((∃ err, (body (argAddress i) acc).run.run c = .error err) ∧
        ∃ n, n ≤ acc.2.2 + 8 ∧ mayFail n = true) ∨
      ∃ left : Nat × Nat, (body (argAddress i) acc).run.run c =
        .ok (.ok (.yield (argText i :: acc.1,left)),c) ∧ left.2 ≤ acc.2.2 + 8) :
    InpBounded (forIn (order.map argAddress) acc body) c (order.reverse.map argText ++ acc.1) mayFail
      (acc.2.2 + 8 * order.length) := by
  induction order generalizing acc with
  | nil => exact .inr (.inr ⟨acc.2,rfl,by simp⟩)
  | cons i more ih =>
    simp only [List.map_cons,List.forIn_cons,List.length_cons]
    rcases each i acc with fail | ⟨⟨err,stop⟩,n,le,grows⟩ | ⟨left,pass,le⟩
    · exact .inl (copy_bind_error _ fail)
    · exact .inr (.inl ⟨⟨err,copy_bind_stop _ stop⟩,n,by omega,grows⟩)
    · rcases ih (argText i :: acc.1,left) with fail | ⟨⟨err,stop⟩,n,le',grows⟩ | ⟨rem,done_,le'⟩
      · left; apply Eq.trans (copy_bind_ok _ pass); exact fail
      · have le'' : n ≤ left.2 + 8 * more.length := le'
        right; left; exact ⟨⟨err,(copy_bind_ok _ pass).trans stop⟩,n,by omega,grows⟩
      · have le'' : rem.2 ≤ left.2 + 8 * more.length := le'
        right; right; refine ⟨rem,?_,by omega⟩
        apply Eq.trans (copy_bind_ok _ pass)
        simpa only [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
          List.singleton_append] using done_

private theorem inp_finish (mayFail : Nat → Bool) (order : List (Fin 12)) (c : Context) (budget used : Nat)
    (body : Nat → CopiedStrings → CopyOp (ForInStep CopiedStrings))
    (each : ∀ i (acc : CopiedStrings), (body (argAddress i) acc).run.run c = .ok (.error .E2BIG,c) ∨
      ((∃ err, (body (argAddress i) acc).run.run c = .error err) ∧
        ∃ n, n ≤ acc.2.2 + 8 ∧ mayFail n = true) ∨
      ∃ left : Nat × Nat, (body (argAddress i) acc).run.run c =
        .ok (.ok (.yield (argText i :: acc.1,left)),c) ∧ left.2 ≤ acc.2.2 + 8) :
    InpBounded (do let state ← forIn (order.map argAddress) ([],budget,used) body
                   return (state.1,state.2.1,state.2.2)) c (order.reverse.map argText) mayFail
      (used + 8 * order.length) := by
  rcases inp_fold mayFail order c ([],budget,used) body each with failed | ⟨⟨err,stop⟩,grows⟩ | ⟨left,ok,le⟩
  · exact .inl (copy_bind_error _ failed)
  · exact .inr (.inl ⟨⟨err,copy_bind_stop _ stop⟩,grows⟩)
  · refine .inr (.inr ⟨left,?_,le⟩)
    simp only [List.append_nil] at ok
    exact (copy_bind_ok (fun state => pure (state.1,state.2.1,state.2.2)) ok).trans rfl

/-- The native argument strings copy (`NativeVectors.strings` with the count each growth check
reads): `E2BIG`, a stop where `mayFail` selects a count at most `used + 8 * order.length`, or the
strings in vector order, with the context unchanged. -/
private theorem inp_strings {k sp} (v : NativeVectors k sp) (order : List (Fin 12))
    (c : Context) (kernel : c.kernel = k) (budget used : Nat) (mayFail : Nat → Bool) :
    InpBounded (nativeStrings (order.map argAddress) budget used mayFail) c (order.reverse.map argText)
      mayFail (used + 8 * order.length) := by
  subst k
  unfold nativeStrings
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.strings))))
  apply inp_finish mayFail order c budget used
  intro i acc
  have text := v.string i
  have short := text.short
  have copied := text.copied Loader.maxArgStrlen (by change _ < 131072; omega)
  have size : min Loader.maxArgStrlen (((argText i).length/8+1)*8) = 8 := by
    rw [Nat.div_eq_of_lt short]; decide
  have checked := lifted_ok (text.checked c rfl 8 (by decide))
  have space : getAddressSpace.run c = .ok (sp,c) := by
    simp [getAddressSpace,StateT.run_bind,StateT.run_get,text.buffer.space] <;> rfl
  have gets : (get : SysM Context).run c = .ok (c,c) := rfl
  have flatten {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
  dsimp only
  simp only [ExceptT.run_bind,StateT.run_bind,lifted_ok space,lifted_ok gets,flatten,copied,size,checked]
  by_cases small : acc.2.1 < (argText i).length + 1
  · left; rw [ite_eq_left small]; rfl
  · rw [ite_eq_right small]
    by_cases grows : mayFail (acc.2.2 + (argText i).length + 1) = true
    · right; left; rw [if_pos grows]; exact ⟨⟨_,rfl⟩,_,by omega,grows⟩
    · right; right; rw [if_neg grows]; exact ⟨_,rfl,by first | omega | (dsimp only; omega)⟩

/-- `NativeVectors.input_run` with the count each growth check reads: the copy refuses with `E2BIG`,
stops only where `mayFail` selects a count of at most 4096 bytes, or reads the gate's input. -/
private theorem inp_input {k sp} (v : NativeVectors k sp) (c : Context) (kernel : c.kernel = k)
    (stackLimit : Nat) (mayFail : Nat → Bool) : ∃ last, last.kernel = k ∧
    ((nativeInput pathBytes argvBase 0x4070d8 stackLimit mayFail).run.run c = .ok (.error .E2BIG,last) ∨
     ((∃ err, (nativeInput pathBytes argvBase 0x4070d8 stackLimit mayFail).run.run c = .error err) ∧
       ∃ n, n ≤ 4096 ∧ mayFail n = true) ∨
     (nativeInput pathBytes argvBase 0x4070d8 stackLimit mayFail).run.run c = .ok (.ok Llama2c.input,last)) := by
  have argv := v.argv_read c kernel
  have env := v.env_read c kernel
  have pathShort := v.path.short
  let limit := Loader.argumentLimit stackLimit
  let reserved := Loader.argumentPointerBytes argumentAddresses.reverse.length 0
  let budget := min (limit-reserved) (max (stackLimit / Loader.pageSize * Loader.pageSize) Loader.pageSize - 8)
  unfold nativeInput
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.input))))
  -- The two pointer reads leave the context intact.
  simp only [copy_bind_ok _ argv,copy_bind_ok _ env]
  simp only [List.length_nil]
  by_cases tight : limit ≤ reserved
  · dsimp only [limit,reserved] at tight
    exact ⟨c,kernel,.inl (by rw [ite_eq_left tight]; rfl)⟩
  · dsimp only [limit,reserved] at tight
    rw [ite_eq_right tight]
    by_cases small : budget < pathBytes.length+1
    · dsimp only [budget,limit,reserved] at small
      exact ⟨c,kernel,.inl (by rw [ite_eq_left small]; rfl)⟩
    · dsimp only [budget,limit,reserved] at small
      rw [ite_eq_right small]
      by_cases grows : mayFail (pathBytes.length+1) = true
      · exact ⟨c,kernel,.inr (.inl ⟨⟨_,by rw [if_pos grows]; rfl⟩,_,by omega,grows⟩)⟩
      · rw [if_neg grows]
        -- The `E2BIG` answer of `get_arg_page` only reads the reply.
        obtain ⟨next,last,asked,keptC⟩ := inp_ifNext_run .E2BIG c
        have kept : last.kernel = k := keptC.trans kernel
        refine ⟨last,kept,?_⟩
        simp only [copy_bind_ok _ (inp_lifted_run asked)]
        cases next with
        | true => exact .inl rfl
        | false =>
          have empty : (nativeStrings [] (budget-(pathBytes.length+1)) (pathBytes.length+1) mayFail).run.run last =
              .ok (.ok ([],budget-(pathBytes.length+1),pathBytes.length+1),last) := rfl
          dsimp only [budget,limit,reserved,nativeStrings] at empty
          simp only [Bool.false_eq_true,ite_false,↓reduceIte,copy_bind_ok _ empty]
          let order := (List.finRange 12).reverse
          have addresses : order.map argAddress = argumentAddresses.reverse := by decide +kernel
          have texts : order.reverse.map argText = Llama2c.releaseArgv := by decide +kernel
          have count : order.length = 12 := by decide
          have strings := inp_strings v order last kept (budget-(pathBytes.length+1)) (pathBytes.length+1) mayFail
          unfold InpBounded at strings
          rw [addresses,texts,count] at strings
          rcases strings with refused | ⟨⟨err,stop⟩,n,le,grows⟩ | ⟨⟨rem,used⟩,loaded,-⟩
          · exact .inl (copy_bind_error _ refused)
          · exact .inr (.inl ⟨⟨err,copy_bind_stop _ stop⟩,n,by omega,grows⟩)
          · right; right
            apply Eq.trans (copy_bind_ok _ loaded)
            simp only [show Llama2c.releaseArgv.isEmpty = false by decide,Bool.false_and,Bool.false_eq_true,
              ite_false,↓reduceIte]
            rw [show pathBytes = "/engine".toUTF8.toList by decide +kernel]
            rfl

/-- Both pathname reads and the complete native argument copy at the pending child exec, the copy
from the pending call's kernel or that kernel with the caller's RLIMIT_NPROC flag cleared. An
allocation failure or a small stack can return E2BIG; a stack growth gap stops the copy only where
`mayFail` selects a count of at most 4096 bytes (lean-x86). -/
theorem inputAt {h s w tid answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (turn : engineTurn s (.reply answers) = false)
    (nr : Engine.syscallNumber call.entry.context = 59) :
    let raw := Engine.syscallArguments call.entry.context
    ∃ sp, s.external.currentSpace? = some sp ∧
      copyPath sp s.external.backing raw.arg1.toNat .available = .copied enginePath ∧
      (∀ (c : Context), c.kernel = s.external →
        (checkUserString raw.arg1.toNat pathMax).run c = .ok ((),c)) ∧
      ∀ (c : Context), (c.kernel = s.external ∨
          c.kernel = s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)) →
        ∀ limit mayFail, ∃ last, last.kernel = c.kernel ∧
        ((execInput enginePath raw.arg2.toNat raw.arg3.toNat limit mayFail).run.run c = .ok (.error .E2BIG,last) ∨
         ((∃ err, (execInput enginePath raw.arg2.toNat raw.arg3.toNat limit mayFail).run.run c = .error err) ∧
           ∃ n, n ≤ 4096 ∧ mayFail n = true) ∨
         (execInput enginePath raw.arg2.toNat raw.arg3.toNat limit mayFail).run.run c = .ok (.ok Llama2c.input,last)) := by
  dsimp only
  obtain ⟨sel,row,_⟩ := pendingSyscall_lookup call
  have child := (ExecReplyPathProof.child_start src.machine call nr).1
  have path := pathAt inv src call turn nr
  obtain ⟨sp,v⟩ := path.nativeVectors src.machine child call nr
  have addr := (path.saved src.machine child call nr).address call
  have args := path.vectors src.machine child call nr
  rw [addr,args.argv,args.env]
  refine ⟨sp,v.path.buffer.space,?_,fun c same => v.path.checked c same _ (by decide),?_⟩
  · simp only [copyPath,v.path.copied pathMax (by decide)]
    rfl
  · intro c same limit mayFail
    have vec : NativeVectors c.kernel sp := by
      rcases same with same | same <;> rw [same]
      · exact v
      · exact inp_vectors_cleared v (inp_cleared_space sel row) rfl
          (fun _ _ ok => inp_access_cleared sel row ok)
    exact inp_input vec c rfl limit mayFail

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
