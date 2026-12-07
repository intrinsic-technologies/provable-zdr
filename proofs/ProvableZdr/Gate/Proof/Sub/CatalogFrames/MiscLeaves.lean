import ProvableZdr.Gate.Proof.Sub.CatalogFrames.StatLeaves
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PathWalk
import ProvableZdr.Gate.Proof.Machine.Quiet.MremapWait

/-! # More tty leaves: file syncs, truncation, `mremap` and `madvise` effects

`KernelData.syncFile` folds over a file's holes, so the tty leaf cannot unfold it; the main proof proves it
keeps the ttys (`Quiet.Retry.Remap.sync`, private), and the `mremap` effect too
(`Quiet.Retry.Remap.effect`, private). `madvise`'s `apply` folds over the range's pages
(`tty_foldl`). The leaf closer `ttyz_leaf` is `ttyx_leaf` with these lemmas tried first; it is
registered as `hwalk_leaf`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

section Loops
variable {R : KernelData → KernelData → Prop} [Pre R]

/-! ## `ExceptT` throws and loops -/

theorem from_exceptThrowThe {ε : Type} {k : KernelData} {α : Type} (e : ε) :
    From R k (α := Except ε α) (throwThe ε e : ExceptT ε SysM α) :=
  From.ret (R := R) (Except.error e)

omit [Pre R] in
theorem from_exceptThrowStop {ε : Type} {k : KernelData} {α : Type} (s : Stop) :
    From R k (α := Except ε α) (throwThe Stop s : ExceptT ε SysM α) := by
  rintro _ _ _ _ ⟨⟩

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_exceptThrowThe _
    | with_reducible exact from_exceptThrowStop _)

theorem from_exceptGet {ε : Type} {k : KernelData} :
    From R k (α := Except ε Context) (get : ExceptT ε SysM Context) :=
  From.map (R := R) Except.ok From.get

omit [Pre R] in
/-- Reading the context in `ExceptT`: its kernel is related to the origin. -/
theorem from_exceptGetContext {ε : Type} {k : KernelData} {α : Type}
    (f : Context → ExceptT ε SysM α) (hf : ∀ c, R k c.kernel → From R k (α := Except ε α) (f c)) :
    From R k (α := Except ε α) (get >>= f : ExceptT ε SysM α) := by
  change From R k ((ExceptT.lift (get : SysM Context) : ExceptT ε SysM Context).run >>= ExceptT.bindCont f)
  intro ctx last v prior ran
  obtain ⟨x, mid, r1, r2⟩ := run_bind_ok ran
  cases r1
  exact hf ctx prior prior r2

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible refine from_exceptGetContext _ (fun _ _ => ?_)
    | with_reducible exact from_exceptGet)

theorem from_filterMapM {k : KernelData} {α β : Type} (f : α → SysM (Option β))
    (hf : ∀ x, From R k (f x)) (xs : List α) : From R k (xs.filterMapM f) := by
  unfold List.filterMapM
  suffices h : ∀ (xs : List α) (acc : List β), From R k (List.filterMapM.loop f xs acc) by apply h
  intro xs
  induction xs with
  | nil => intro acc; exact From.ret (R := R) _
  | cons x xs ih =>
    intro acc
    rw [List.filterMapM.loop]
    refine From.seq (hf x) fun o => ?_
    cases o with
    | none => exact ih _
    | some b => exact ih _

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine from_filterMapM _ (fun _ => ?_) _)

theorem from_listForIn' {k : KernelData} {α β : Type} :
    ∀ (xs : List α) (init : β) (f : (a : α) → a ∈ xs → β → SysM (ForInStep β)),
      (∀ a h b, From R k (f a h b)) → From R k (forIn' xs init f)
  | [], init, _, _ => by simp only [List.forIn'_nil]; exact From.ret (R := R) _
  | x :: xs, init, f, hf => by
    rw [List.forIn'_cons]
    refine From.seq (hf _ _ _) fun step => ?_
    cases step with
    | done b => exact From.ret (R := R) _
    | yield b => exact from_listForIn' xs b _ (fun _ _ _ => hf _ _ _)

theorem from_rangeForIn' {k : KernelData} {β : Type} (r : Std.Legacy.Range) (init : β)
    (f : (i : Nat) → i ∈ r → β → SysM (ForInStep β)) (hf : ∀ i h b, From R k (f i h b)) :
    From R k (forIn' r init f) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact from_listForIn' _ _ _ (fun _ _ _ => hf _ _ _)

theorem from_rangeForIn {k : KernelData} {β : Type} (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → SysM (ForInStep β)) (hf : ∀ i b, From R k (f i b)) :
    From R k (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact From.forIn _ _ _ hf

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible refine from_rangeForIn' _ _ _ (fun _ _ _ => ?_)
    | with_reducible refine from_rangeForIn _ _ _ (fun _ _ => ?_)
    | with_reducible refine from_listForIn' _ _ _ (fun _ _ _ => ?_))

end Loops

theorem TtyKept.syncFile (k : KernelData) (file : FileId) : TtyKept k (k.syncFile file) :=
  TtyKept.of_ttys ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.MremapWait
    ProvableZdr.Gate.Proof.Quiet.Retry.Remap.sync) k file)

theorem TtyKept.mremapEffect {k : KernelData} {sid : AddressSpaceId} {sp : AddressSpace}
    {a : Memory.Mremap.Arguments} {b : Memory.Mremap.Bounds} {choice : Memory.Mremap.Choice sp a b}
    {result : Syscalls.Effect} (run : Memory.Mremap.effect k sid sp a choice = some result) :
    TtyKept k result.kernel :=
  TtyKept.of_ttys ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.MremapWait
    ProvableZdr.Gate.Proof.Quiet.Retry.Remap.effect) run)

theorem TtyKept.truncateFileContents (k : KernelData) (file : FileId) (size : Nat) :
    TtyKept k (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  split
  · exact TtyKept.refl _
  · exact (TtyKept.same rfl).trans (TtyKept.syncFile _ file)

theorem TtyKept.truncateFile (k : KernelData) (file : FileId) (size : Nat) (cred : Credentials) :
    TtyKept k (k.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  split
  · exact TtyKept.refl _
  · exact (TtyKept.truncateFileContents k file size).trans (TtyKept.same rfl)

theorem tty_foldl {α : Type} (f : KernelData → α → KernelData) (h : ∀ r x, TtyKept r (f r x)) :
    ∀ (xs : List α) (init : KernelData), TtyKept init (xs.foldl f init)
  | [], _ => TtyKept.refl _
  | x :: xs, init => (h init x).trans (tty_foldl f h xs _)

/-- The relation-specific closers, with the lemmas of this file. -/
macro "ttyz_base" : tactic => `(tactic| first
  | with_reducible exact TtyKept.syncFile _ _
  | with_reducible exact TtyKept.truncateFileContents _ _ _
  | with_reducible exact TtyKept.truncateFile _ _ _ _
  | tty_eq TtyKept.mremapEffect
  | ttyx_base)

/-- `ttyx_leaf` with `ttyz_base`, and folds over lists (`tty_foldl`). -/
macro "ttyz_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | ttyz_base
  | (with_reducible refine tty_foldl _ (fun _ _ => ?_) _ _)
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; ttyz_base)
  | ((with_reducible show Walk.ExP _ _); intro _ _; (try dsimp only); ttyz_base)
  | ((with_reducible show Walk.OptP _ _); intro _ _; (try dsimp only); ttyz_base)
  | ((with_reducible show Walk.ExP _ _); rintro ⟨_, _⟩ _; (try dsimp only); ttyz_base)
  | ((with_reducible show Walk.OptP _ _); rintro ⟨_, _⟩ _; (try dsimp only); ttyz_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

set_option maxHeartbeats 4000000 in
theorem TtyKept.madviseApply (k : KernelData) (sid : AddressSpaceId) (sp : AddressSpace)
    (a : Memory.Madvise.Arguments) (pages : Nat) : TtyKept k (Memory.Madvise.apply k sid sp a pages) := by
  unfold Memory.Madvise.apply
  dsimp only
  split
  · refine (tty_foldl _ ?_ _ _).trans (tty_foldl _ (fun r f => TtyKept.syncFile r f) _ _)
    rintro r ⟨page, mapping⟩
    ttyz_leaf
  · split
    · refine tty_foldl _ ?_ _ _
      rintro r ⟨page, mapping⟩
      ttyz_leaf
    · split
      · refine tty_foldl _ ?_ _ _
        rintro r ⟨page, mapping⟩
        ttyz_leaf
      · ttyz_leaf

set_option maxHeartbeats 4000000 in
theorem TtyKept.madviseEffect (k : KernelData) (sid : AddressSpaceId) (sp : AddressSpace)
    (a : Memory.Madvise.Arguments)
    (choice : Memory.RangeChoice (Memory.Madvise.limit k sp a) Errno.notListedYet) :
    TtyKept k (Memory.Madvise.effect k sid sp a choice).kernel := by
  unfold Memory.Madvise.effect
  repeat' first
    | exact TtyKept.refl _
    | exact TtyKept.madviseApply _ _ _ _ _
    | exact (TtyKept.madviseApply _ _ _ _ _).trans (TtyKept.same rfl)
    | split
    | (dsimp only [Syscalls.Effect.returning])

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); first
    | (with_reducible exact TtyKept.madviseApply _ _ _ _ _)
    | (with_reducible exact TtyKept.madviseEffect _ _ _ _ _)
    | (ttyz_leaf; done)))

/-! ## Futex subroutines -/

set_option maxHeartbeats 2000000 in
theorem TtyKept.futexLookup {k u : KernelData} {task : Task} {address : BitVec 64} {p : Bool}
    {key : FutexKey} (h : Futex.lookup? k task address p = some (key, u)) : TtyKept k u := by
  revert h
  unfold Futex.lookup?
  intro h
  refine Walk.OptP.elim (P := fun r : FutexKey × KernelData => TtyKept k r.2) h ?_
  ttyz_leaf

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); (tty_eq TtyKept.futexLookup); (first | exact TtyKept.refl _ | assumption)))

set_option maxHeartbeats 4000000 in
theorem from_futexResolveKey {k : KernelData} (address : BitVec 64) (isPrivate : Bool) :
    From TtyKept k (α := Except Errno FutexKey)
      ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.resolveKey) address isPrivate) := by
  repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_futexResolveKey _ _)

set_option maxHeartbeats 4000000 in
theorem from_futexWait {k : KernelData} (address : BitVec 64) (isPrivate : Bool)
    (expected bitset : BitVec 32) (deadline : Option Deadline) :
    From TtyKept k (α := Except Errno Outcome)
      ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wait) address isPrivate
        expected bitset deadline) := by
  repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_futexWait _ _ _ _ _)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
