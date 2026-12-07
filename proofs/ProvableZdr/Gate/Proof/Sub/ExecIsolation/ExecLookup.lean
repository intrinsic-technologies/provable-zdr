import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenLookup
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecWalk

/-!
# The lookup of `/engine` by `execve`

`Execve.openExecutable` returns the file its lookup found. The root directory keeps the boot
tree's `engine` entry (inode 4, a regular file) along every reached history, because the only
name `OnlyModelFile` lets change is the checkpoint's. So a successful `openExecutable "/engine"`
on a kernel with the source's file system returns inode 4.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
  LinuxUserProofs Walk Execs

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The name of the engine in the root directory, and its absolute path. -/
def engineName : List UInt8 := [101,110,103,105,110,101]
def enginePath : List UInt8 := 47 :: engineName

/-- The root directory keeps the `engine` entry of the boot tree, and inode 4 keeps the metadata
the boot tree gives it. -/
theorem engine_entry {h s} (reach : Reached installed h s) (files : ∀ e ∈ h, OnlyModelFile e) :
    (∀ dir, s.external.fileSystem.directories.get? 0 = some dir →
      dir.entries.get? engineName = some (.known 4)) ∧
      s.external.fileSystem.metadata.get? 4 = some (metadata .regular 0o555) := by
  induction reach with
  | boot boot loaded =>
    refine ⟨?_, by rw [(Files.boot_files loaded).1]; rfl⟩
    intro dir atRoot
    rw [(Files.boot_files loaded).1] at atRoot
    have eq := Option.some.inj atRoot
    subst dir
    rfl'
  | @snoc hist before d after es prior step ih =>
    have last := files ⟨before,d,after,es⟩ (by simp)
    obtain ⟨entry, md⟩ := ih fun e mem => files e (List.mem_append_left _ mem)
    refine ⟨?_, (last.2.2.2.2.2.1 4 (by decide)).symm.trans md⟩
    intro dir found
    obtain ⟨_,_,_,_,_,_,_,_,names,_⟩ := last
    obtain ⟨old,was,_,_,entries,_⟩ := names _ found
    exact (entries engineName (by decide +kernel)).symm.trans (entry _ was)

/-! ### The file `openExecutable` returns -/

namespace Yields

end Yields

theorem reply_found {result : Files.StatResult.LookupResult} {ctx last : Context}
    {found : Files.StatResult.FoundFile} (ran : result.reply.run ctx = .ok (.ok found, last)) :
    result = .found found := by
  cases result with
  | gap reason => cases ran
  | failed error =>
    simp only [Files.StatResult.LookupResult.reply] at ran
    obtain ⟨x, mid, _, tail⟩ := run_bind_ok ran
    cases x <;> cases tail
  | found file =>
    simp only [Files.StatResult.LookupResult.reply] at ran
    obtain ⟨x, mid, _, tail⟩ := run_bind_ok ran
    cases x <;> cases tail
    rfl

/-! ### The file `openExecutable` returns (lean-x86: any interpreter argument) -/

/-- Every successful run of `x` from a state with kernel `k` returns a value in `P` and leaves the
kernel `k`. -/
def Finds {ε α : Type} (k : KernelData) (P : α → Prop) (x : ExceptT ε SysM α) : Prop :=
  ∀ {ctx last v}, ctx.kernel = k → x.run.run ctx = .ok (.ok v, last) → P v ∧ last.kernel = k

namespace Finds

theorem bind {ε α β : Type} {k : KernelData} {P : β → Prop} (Q : α → Prop)
    {x : ExceptT ε SysM α} {f : α → ExceptT ε SysM β}
    (first : Finds k Q x) (rest : ∀ a, Q a → Finds k P (f a)) : Finds k P (x >>= f) := by
  intro ctx last v at0 ran
  rw [ExceptT.run_bind] at ran
  obtain ⟨r, mid, run1, tail⟩ := run_bind_ok ran
  cases r with
  | ok a =>
    obtain ⟨q, atMid⟩ := first at0 run1
    exact rest a q atMid tail
  | error e => cases tail

theorem bindSame {ε α : Type} {k : KernelData} {P : α → Prop}
    {x : ExceptT ε SysM α} {f : α → ExceptT ε SysM α}
    (first : Finds k P x) (rest : ∀ a, P a → Finds k P (f a)) : Finds k P (x >>= f) :=
  bind P first rest

theorem ret {ε α : Type} {k : KernelData} {P : α → Prop} {a : α} (holds : P a) :
    Finds k P (pure a : ExceptT ε SysM α) := by
  intro ctx last v at0 ran
  cases ran
  exact ⟨holds, at0⟩

theorem fail {ε α : Type} {k : KernelData} {P : α → Prop} (e : ε) :
    Finds k P (throw e : ExceptT ε SysM α) := by
  intro ctx last v _ ran
  cases ran

theorem stop {ε α : Type} {k : KernelData} {P : α → Prop} (e : Stop) :
    Finds k P (liftM (throw e : SysM α) : ExceptT ε SysM α) := by
  intro ctx last v _ ran
  cases ran

theorem branch {ε α : Type} {k : KernelData} {P : α → Prop} (c : Prop) [Decidable c]
    (yes no : ExceptT ε SysM α) (left : Finds k P yes) (right : Finds k P no) :
    Finds k P (if c then yes else no) := by
  split <;> assumption

theorem mono {ε α : Type} {k : KernelData} {P Q : α → Prop} {x : ExceptT ε SysM α}
    (h : ∀ a, P a → Q a) (finds : Finds k P x) : Finds k Q x := by
  intro ctx last v at0 ran
  obtain ⟨p, at1⟩ := finds at0 ran
  exact ⟨h v p, at1⟩

theorem lift {ε α : Type} {k : KernelData} {op : SysM α} (reads : LinuxLemmas.Execve.Reads op) :
    Finds k (fun _ => True) (liftM op : ExceptT ε SysM α) := by
  intro ctx last v at0 ran
  exact ⟨trivial, ((LinuxLemmas.Execve.ExceptReads.lift (ε := ε) reads : LinuxLemmas.Execve.Reads _) ran).trans at0⟩

theorem get_bind {ε α : Type} {k : KernelData} {P : α → Prop} {f : Context → ExceptT ε SysM α}
    (rest : ∀ c : Context, c.kernel = k → Finds k P (f c)) :
    Finds k P (liftM (get : SysM Context) >>= f) := by
  intro ctx last v at0 ran
  rw [ExceptT.run_bind] at ran
  obtain ⟨r, mid, run1, tail⟩ := run_bind_ok ran
  cases run1
  exact rest ctx at0 at0 tail

theorem share {ε α β : Type} {k : KernelData} {P : α → Prop} {v : β → ExceptT ε SysM α}
    {b : (β → ExceptT ε SysM α) → ExceptT ε SysM α} (each : ∀ y, Finds k P (v y))
    (body : ∀ j, (∀ y, Finds k P (j y)) → Finds k P (b j)) : Finds k P (b v) :=
  body v each

/-- `refuseBefore` (private) never succeeds. -/
theorem refuseBefore {α : Type} {k : KernelData} {P : α → Prop} (failure : Loader.Failure)
    (pending : Option Errno) :
    Finds k P ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.refuseBefore)
      (α := α) failure pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.refuseBefore))))
  -- `if pending.isSome then liftM (throw (.input .invalid)); throw failure`: both arms fail.
  repeat' first
    | execve_jp
    | execve_let
    | with_reducible exact Finds.fail _
    | ((with_reducible refine Finds.bind (fun _ => False) ?_ (fun _ h => h.elim));
        with_reducible exact Finds.stop _)
    | with_reducible apply Finds.branch
    | (try dsimp (config := { zeta := false }) only) <;> split

/-- The executable's lookup (no interpreter): the reply of a lookup that found the file. -/
theorem reply {k : KernelData} {result : Files.StatResult.LookupResult}
    {g : Errno → Loader.Failure} :
    Finds k (fun a => result = .found a)
      (ExceptT.mk (do return (← result.reply).mapError g) :
        ExceptT Loader.Failure SysM Files.StatResult.FoundFile) := by
  intro ctx last v at0 ran
  obtain ⟨x, mid, got, tail⟩ := run_bind_ok ran
  cases x with
  | error e => cases tail
  | ok a =>
    cases tail
    exact ⟨reply_found got, (LinuxLemmas.Execve.Reads.reply result got).trans at0⟩

end Finds

/-- One structural step of a walk that follows the value `openExecutable` returns. -/
local macro "find_step" : tactic => `(tactic| first
  | execve_jp
  | execve_let
  | ((with_reducible refine Finds.get_bind (fun _ hk => ?_)); subst hk)
  | with_reducible exact Finds.fail _
  | with_reducible exact Finds.stop _
  | with_reducible exact Finds.refuseBefore _ _
  | with_reducible exact Finds.ret trivial
  | with_reducible exact Finds.ret (by assumption)
  | with_reducible exact Finds.ret ⟨_, _, by assumption⟩
  | with_reducible exact Finds.lift LinuxLemmas.Execve.Reads.task
  | with_reducible exact Finds.lift LinuxLemmas.Execve.Reads.fsContext
  | with_reducible exact Finds.lift (LinuxLemmas.Execve.except_readLeadingErrno _)
  | with_reducible exact Finds.mono (fun _ h => ⟨_, _, h⟩) Finds.reply
  | ((with_reducible refine Finds.bind (fun _ => False) ?_ (fun _ h => h.elim));
      first
        | with_reducible exact Finds.fail _
        | with_reducible exact Finds.stop _
        | with_reducible exact Finds.refuseBefore _ _)
  | with_reducible refine Finds.bindSame ?_ (fun _ _ => ?_)
  | with_reducible refine Finds.bind (fun _ => True) ?_ (fun _ _ => ?_)
  | with_reducible apply Finds.branch
  | (try dsimp (config := { zeta := false }) only) <;> split)

set_option maxHeartbeats 6400000 in
/-- `openExecutable` returns the file of its lookup, made on the kernel it starts from (for the
executable or an interpreter). -/
theorem open_finds (k : KernelData) (path : List UInt8) (interpreter : Option (Option Errno)) :
    Finds k (fun a => ∃ (cwd : FsContext) (cred : Credentials),
      Files.StatResult.lookup k cwd cred path .follow = .found a)
      (LinuxLemmas.Execve.openExecutable path interpreter) := by
  unfold LinuxLemmas.Execve.openExecutable
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve
      `LinuxUser.Syscalls.Execve.openExecutable))))
  repeat' find_step

/-- `openExecutable` returns the file of its lookup, made on the kernel it starts from. -/
theorem open_found {path : List UInt8} {c c' : Context} {file : Files.StatResult.FoundFile}
    (ran : (ExceptT.run (execOpen path)).run c = .ok (.ok file, c')) :
    ∃ (cwd : FsContext) (cred : Credentials),
      Files.StatResult.lookup c.kernel cwd cred path .follow = .found file :=
  (open_finds c.kernel path none rfl ran).1

theorem lookup_resolved {k : KernelData} {cwd : FsContext} {cred : Credentials} {path : List UInt8}
    {found : Files.StatResult.FoundFile}
    (hit : Files.StatResult.lookup k cwd cred path .follow = .found found) :
    k.fileSystem.resolveFrom cwd.currentDirectory cred path .follow =
      .found found.file found.metadata := by
  unfold Files.StatResult.lookup Files.StatResult.lookupFrom at hit
  split at hit
  · cases hit
  split at hit <;> cases hit
  assumption

/-- On a kernel with the source's file system, a lookup of `/engine` finds inode 4. -/
theorem engine_lookup {h s w} (inv : Invariant installed h s w) {k : KernelData}
    (tree : k.fileSystem = s.external.fileSystem) {cwd : FsContext} {cred : Credentials}
    {found : Files.StatResult.FoundFile}
    (hit : Files.StatResult.lookup k cwd cred enginePath .follow = .found found) :
    found.file = 4 := by
  have resolved := lookup_resolved hit
  rw [tree] at resolved
  have past := fun e mem => (inv.edges e mem).files
  have shape := Quiet.shape_of_invariant inv
  obtain ⟨dir, atRoot⟩ := Option.isSome_iff_exists.mp shape.directory
  have rootMd := Files.root_metadata_history inv.reached past
  obtain ⟨entry, md⟩ := engine_entry inv.reached past
  exact ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenLookup
    ProvableZdr.Gate.Proof.Extra.ChildTrack.resolve_root_file) shape.root dir atRoot rootMd rfl rfl
      (by decide) (show Path.parse enginePath = ⟨true,[engineName],false⟩ by rfl')
      (by decide +kernel) (fun e hit => Option.some.inj (hit.symm.trans (entry dir atRoot)))
      (fun m mAt => Option.some.inj (mAt.symm.trans md) ▸ rfl) resolved).1

/-- Fact (e): `execve` of `/engine` on a kernel with the source's file system opens inode 4. -/
theorem open_engine {h s w} (inv : Invariant installed h s w) {c c' : Context}
    (tree : c.kernel.fileSystem = s.external.fileSystem) {file : Files.StatResult.FoundFile}
    (ran : (ExceptT.run (execOpen enginePath)).run c = .ok (.ok file, c')) : file.file = 4 := by
  obtain ⟨cwd, cred, hit⟩ := open_found ran
  exact engine_lookup inv tree hit

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
