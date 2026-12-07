import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecLookup

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files Sub.ExecIsolation Execs

/-! lean-x86: `Execve.openExecutable` reads the open-file allocation and the open
callback answers (`readLeadingErrno?`), refuses through `refuseBefore`, and rejects a pending
interpreter failure. `NoStop` carries along the walk, from a kernel `k`, that no step stops, that the
kernel stays `k`, and the values a step returns. -/

/-- A storage answer is optional: the read never stops. -/
private theorem storageTotal (c : Context) :
    ∃ v last, StatResult.readLookupStorageError?.run c = .ok (v,last) := by
  obtain ⟨kernel,answers,events,failed,cpu⟩ := c
  cases answers with
  | nil => exact ⟨_,_,rfl⟩
  | cons a rest =>
    cases a
    case error err =>
      unfold StatResult.readLookupStorageError? peekError? peekAnswer?
      simp only [StateT.run_bind,StateT.run_get,pure_bind,List.head?_cons,StateT.run_pure]
      split <;> exact ⟨_,_,rfl⟩
    all_goals exact ⟨_,_,rfl⟩

/-- A leading error answer is optional: the read never stops. -/
private theorem leadingTotal (p : Errno → Bool) (c : Context) :
    ∃ v last, ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readLeadingErrno?) p).run c =
      .ok (v,last) := by
  obtain ⟨kernel,answers,events,failed,cpu⟩ := c
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.readLeadingErrno?))))
  cases answers with
  | nil => exact ⟨_,_,rfl⟩
  | cons a rest =>
    cases a
    case error err =>
      unfold readLeadingError? peekError? peekAnswer?
      simp only [StateT.run_bind,StateT.run_get,pure_bind,List.head?_cons,StateT.run_pure]
      split <;> exact ⟨_,_,rfl⟩
    all_goals exact ⟨_,_,rfl⟩

/-- From a context with kernel `k`, `x` does not stop, keeps the kernel, and returns values in `P`. -/
private def NoStop {ε α : Type} (k : KernelData) (P : α → Prop) (x : ExceptT ε SysM α) : Prop :=
  ∀ {ctx : Context}, ctx.kernel = k →
    ∃ r last, x.run.run ctx = .ok (r,last) ∧ last.kernel = k ∧ ∀ v, r = .ok v → P v

private theorem NoStop.bind {ε α β : Type} {k : KernelData} {P : β → Prop} (Q : α → Prop)
    {x : ExceptT ε SysM α} {f : α → ExceptT ε SysM β}
    (first : NoStop k Q x) (rest : ∀ a, Q a → NoStop k P (f a)) : NoStop k P (x >>= f) := by
  intro ctx at0
  obtain ⟨r,mid,ran,atMid,q⟩ := first at0
  rw [ExceptT.run_bind,StateT.run_bind,ran]
  cases r with
  | ok a => exact rest a (q a rfl) atMid
  | error e => exact ⟨.error e,mid,rfl,atMid,fun _ h => by cases h⟩

/-- A bind on the file the lookup found: the rest runs on that file. -/
private theorem NoStop.bindFound {ε β : Type} {k : KernelData} {P : β → Prop}
    {file : StatResult.FoundFile} {x : ExceptT ε SysM StatResult.FoundFile}
    {f : StatResult.FoundFile → ExceptT ε SysM β}
    (first : NoStop k (fun a => a = file) x) (rest : NoStop k P (f file)) : NoStop k P (x >>= f) :=
  NoStop.bind (fun a => a = file) first (fun a h => by subst h; exact rest)

private theorem NoStop.ret {ε α : Type} {k : KernelData} {P : α → Prop} {a : α} (holds : P a) :
    NoStop k P (pure a : ExceptT ε SysM α) := by
  intro ctx at0
  exact ⟨.ok a,ctx,rfl,at0,fun _ h => by cases h; exact holds⟩

private theorem NoStop.fail {ε α : Type} {k : KernelData} {P : α → Prop} (e : ε) :
    NoStop k P (throw e : ExceptT ε SysM α) := by
  intro ctx at0
  exact ⟨.error e,ctx,rfl,at0,fun _ h => by cases h⟩

/-- A join point that takes no value is walked once (`execve_let`). One that takes a value (the
file found, the implementation, an answer read) is unfolded into each call, so the walk keeps the
value: the file must stay inode 4 for the mapped-file check. -/
private theorem NoStop.share {ε α : Type} {k : KernelData} {P : α → Prop} {v : Unit → ExceptT ε SysM α}
    {b : (Unit → ExceptT ε SysM α) → ExceptT ε SysM α} (each : ∀ y, NoStop k P (v y))
    (body : ∀ j, (∀ y, NoStop k P (j y)) → NoStop k P (b j)) : NoStop k P (b v) :=
  body v each

private theorem NoStop.get_bind {ε α : Type} {k : KernelData} {P : α → Prop}
    {f : Context → ExceptT ε SysM α} (rest : ∀ c : Context, c.kernel = k → NoStop k P (f c)) :
    NoStop k P (liftM (get : SysM Context) >>= f) := by
  intro ctx at0
  have got : (liftM (get : SysM Context) : ExceptT ε SysM Context).run.run ctx = .ok (.ok ctx,ctx) := rfl
  rw [ExceptT.run_bind,StateT.run_bind,got]
  exact rest ctx at0 at0

private theorem NoStop.task_bind {ε α : Type} {k : KernelData} {P : α → Prop} {t : Task}
    {f : Task → ExceptT ε SysM α} (hit : k.currentTask? = some t) (rest : NoStop k P (f t)) :
    NoStop k P (liftM getCurrentTask >>= f) := by
  intro ctx at0
  subst at0
  have getT : getCurrentTask.run ctx = .ok (t,ctx) := by
    simp [getCurrentTask,StateT.run_bind,hit] <;> rfl
  have got : (liftM getCurrentTask : ExceptT ε SysM Task).run.run ctx = .ok (.ok t,ctx) := by
    change (Except.ok <$> getCurrentTask : SysM (Except ε Task)).run ctx = _
    rw [StateT.run_map,getT]; rfl
  rw [ExceptT.run_bind,StateT.run_bind,got]
  exact rest rfl

private theorem NoStop.fs_bind {ε α : Type} {k : KernelData} {P : α → Prop} {cwd : FsContext}
    {f : FsContext → ExceptT ε SysM α} (hit : k.currentFsContext? = some cwd) (rest : NoStop k P (f cwd)) :
    NoStop k P (liftM getFsContext >>= f) := by
  intro ctx at0
  subst at0
  have getFs : getFsContext.run ctx = .ok (cwd,ctx) := by
    simp [getFsContext,StateT.run_bind,StateT.run_get,hit] <;> rfl
  have got : (liftM getFsContext : ExceptT ε SysM FsContext).run.run ctx = .ok (.ok cwd,ctx) := by
    change (Except.ok <$> getFsContext : SysM (Except ε FsContext)).run ctx = _
    rw [StateT.run_map,getFs]; rfl
  rw [ExceptT.run_bind,StateT.run_bind,got]
  exact rest rfl

private theorem NoStop.leading {ε : Type} {k : KernelData} (p : Errno → Bool) :
    NoStop k (fun _ => True)
      (liftM ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readLeadingErrno?) p) :
        ExceptT ε SysM (Option Errno)) := by
  intro ctx at0
  obtain ⟨v,last,ran⟩ := leadingTotal p ctx
  refine ⟨.ok v,last,?_,(LinuxLemmas.Execve.except_readLeadingErrno p ran).trans at0,fun _ _ => trivial⟩
  change (Except.ok <$> (privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.readLeadingErrno?) p :
    SysM (Except ε (Option Errno))).run ctx = _
  rw [StateT.run_map,ran]; rfl

/-- The executable's lookup found `file`: the reply returns it or a storage errno. -/
private theorem NoStop.reply {ε : Type} {k : KernelData} {result : StatResult.LookupResult}
    {file : StatResult.FoundFile} {g : Errno → ε} (found : result = .found file) :
    NoStop k (fun a => a = file)
      (ExceptT.mk (do return (← result.reply).mapError g) : ExceptT ε SysM StatResult.FoundFile) := by
  subst found
  intro ctx at0
  obtain ⟨stored,last,ran⟩ := storageTotal ctx
  cases stored with
  | some e =>
    have rep : (StatResult.LookupResult.found file).reply.run ctx = .ok (.error e.toErrno,last) := by
      simp only [StatResult.LookupResult.reply,StateT.run_bind,ran] <;> rfl
    refine ⟨.error (g e.toErrno),last,?_,(LinuxLemmas.Execve.Reads.reply _ rep).trans at0,fun _ h => by cases h⟩
    show ((StatResult.LookupResult.found file).reply >>= fun x => pure (x.mapError g)).run ctx = _
    rw [StateT.run_bind,rep]; rfl
  | none =>
    have rep : (StatResult.LookupResult.found file).reply.run ctx = .ok (.ok file,last) := by
      simp only [StatResult.LookupResult.reply,StateT.run_bind,ran] <;> rfl
    refine ⟨.ok file,last,?_,(LinuxLemmas.Execve.Reads.reply _ rep).trans at0,fun _ h => by cases h; rfl⟩
    show ((StatResult.LookupResult.found file).reply >>= fun x => pure (x.mapError g)).run ctx = _
    rw [StateT.run_bind,rep]; rfl

/-- `refuseBefore` with no pending interpreter failure returns its refusal. -/
private theorem NoStop.refuseBefore {α : Type} {k : KernelData} {P : α → Prop} (failure : Loader.Failure)
    {pending : Option Errno} (none_ : pending = none) :
    NoStop k P ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuseBefore)
      (α := α) failure pending) := by
  subst none_
  intro ctx at0
  exact ⟨.error failure,ctx,rfl,at0,fun _ h => by cases h⟩

/-- One step of the walk of the executable's open. -/
local macro "open_step" : tactic => `(tactic| first
  | execve_jp
  | execve_let
  | ((with_reducible refine NoStop.get_bind (fun _ hk => ?_)); subst hk)
  | with_reducible refine NoStop.task_bind (by assumption) ?_
  | with_reducible refine NoStop.fs_bind (by assumption) ?_
  | with_reducible refine NoStop.bindFound (file := ⟨4,metadata .regular 0o555⟩) ?_ ?_
  | with_reducible exact NoStop.fail _
  | with_reducible exact NoStop.ret trivial
  | ((with_reducible refine NoStop.refuseBefore _ ?_); rfl)
  | with_reducible exact NoStop.leading _
  | ((with_reducible refine NoStop.reply ?_); assumption)
  | with_reducible refine NoStop.bind (fun _ => True) ?_ (fun _ _ => ?_)
  | (try dsimp (config := { zeta := false }) only) <;> split)

set_option maxHeartbeats 6400000 in
/-- With no interpreter, the open stops only for a writer outside the model or a mapped executable;
the lookup finds inode 4, which is unmapped, and every writable description is modeled. -/
private theorem openSafe {k : KernelData} {t : Task} {cwd : FsContext}
    (task : k.currentTask? = some t) (fs : k.currentFsContext? = some cwd)
    (looked : StatResult.lookup k cwd t.credentials enginePath .follow =
      .found ⟨4,metadata .regular 0o555⟩)
    (noUnknown : ((k.openFiles.openFiles.toList.filter (·.2.writable?.isSome)).any
      (fun (_,f) => f.target.testFile matches .unknown)) = false)
    (unmapped : k.fileMapped 4 = false) :
    NoStop k (fun _ => True) (execOpen enginePath) := by
  unfold execOpen LinuxLemmas.Execve.openExecutable
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.openExecutable))))
  repeat' open_step
  all_goals exfalso
  all_goals first
    | exact Bool.false_ne_true (noUnknown.symm.trans (by assumption))
    | exact Bool.false_ne_true (unmapped.symm.trans (by assumption))
    | (simp only [Option.isSome_none,Option.join_none,Option.filter_none,Bool.false_and,
        Bool.false_eq_true] at *)
    | simp_all

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
