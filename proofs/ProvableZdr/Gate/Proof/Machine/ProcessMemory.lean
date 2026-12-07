import ProvableZdr.Gate.Proof.Machine.KernelFrame.Stores
import ProvableZdr.Gate.Proof.MachineProcsRows
import ProvableZdr.Gate.Proof.Files.WriteActions
import ProvableZdr.Gate.LinuxLemmas.UserMemory

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions.KernelKeeps

/-- Copying bytes and observing time can change the contents of existing address spaces,
their backing, and the clock. The set of address-space IDs stays fixed. -/
inductive MemoryFrame (k : KernelData) : KernelData → Prop where
  | update (spaces : Std.TreeMap AddressSpaceId AddressSpace) (backing : BackingStore) (time : TimeState) :
      spaces.contains = k.spaces.contains → MemoryFrame k {k with spaces, backing, time}

namespace MemoryFrame

private theorem spaceCompare (a b : AddressSpaceId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdAddressSpaceId.ord]

local instance : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) where
  eq_swap := by intros; simp only [spaceCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intros
    simp only [spaceCompare] at *
    exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

theorem refl (k : KernelData) : MemoryFrame k k := .update _ _ _ rfl

theorem modifySpace (k : KernelData) (id : AddressSpaceId) (edit : AddressSpace → AddressSpace) :
    MemoryFrame k (k.modifySpace id edit) :=
  .update _ _ _ (funext fun _ => Std.TreeMap.contains_modify)

theorem trans {k m u : KernelData} (a : MemoryFrame k m) (b : MemoryFrame m u) : MemoryFrame k u := by
  cases a with | update _ _ _ before =>
    cases b with | update _ _ _ after =>
      exact .update _ _ _ (after.trans before)

theorem fresh (k : KernelData) (id start count perms kind grows) :
    MemoryFrame k (k.mapFreshPages id start count perms kind grows) := by
  unfold KernelData.mapFreshPages
  exact (MemoryFrame.update _ _ _ rfl).trans (MemoryFrame.modifySpace ..)

theorem holds {k u : KernelData} {child} (frame : MemoryFrame k u) (old : Facts k child) : Facts u child := by
  cases frame with
  | update spaces backing time keys =>
    refine ⟨old.domain.of_domains (fun _ m => m) (fun _ m => m), ?_, old.groups, old.fork.of_tables rfl rfl rfl,
      old.parents.of_processes rfl, old.leaders.of_tables rfl, old.noNotification, old.initParent.of_processes rfl,
      old.waits.of_tasks rfl⟩
    unfold KernelData.tasksValid
    dsimp only
    rw [keys]
    exact old.tasks

theorem page {k u : KernelData} {id n} (copied : k.copyFilePage id n = some u) : MemoryFrame k u := by
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copied
  exact .update _ _ _ (funext fun _ => Std.TreeMap.contains_modify)

theorem of_stores {k u} (h : KernelFrame.StoreEdits k u) : MemoryFrame k u := by
  induction h with
  | refl => exact .refl _
  | page copied => exact page copied
  | backing => exact .update _ _ _ rfl
  | trans _ _ a b => exact a.trans b

theorem pages (k : KernelData) (id : AddressSpaceId) (addr n : Nat) :
    MemoryFrame k (k.copyFilePages id addr n) := of_stores (.pages k id addr n)

theorem copy {k u : KernelData} {addr bytes} (copied : k.copyToUser addr bytes = some u) : MemoryFrame k u :=
  of_stores (.copy copied)

private theorem inspect {P : KernelData → Prop} {α} {f : Context → SysM α}
    (rest : ∀ c, P c.kernel → Files.WriteActions.KernelKeeps P (f c)) :
    Files.WriteActions.KernelKeeps P (get >>= f) :=
  fun {ctx _ _} h ran => rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

private theorem put {P : KernelData → Prop} {k : KernelData} (h : P k) : Files.WriteActions.KernelKeeps P (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

local macro "copy_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible apply access
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

theorem failedStore (k : KernelData) (addr n : Nat) : MemoryFrame k (k.failedStore addr n) :=
  of_stores (.failedStore k addr n)

/-- The complete successful or faulting scalar store records the writes and any CoW repair. -/
theorem scalar_edits {ctx last : Context} {n addr value b}
    (ran : ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n addr value).run ctx = .ok (b, last)) : KernelFrame.StoreEdits ctx.kernel last.kernel := by
  let P := KernelFrame.StoreEdits ctx.kernel
  have failed : Files.WriteActions.KernelKeeps P (failStore addr n) := by
    rintro c _ _ prior ⟨⟩
    exact prior.trans (.failedStore c.kernel _ _)
  apply (show Files.WriteActions.KernelKeeps P ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n addr value) from ?_) (.refl _) ran
  unfold_writeUserScalar
  with_reducible refine seq (access ..) (fun _ => ?_)
  with_reducible apply inspect
  intro mid prior
  dsimp only
  split
  · rename_i u stored
    split at stored <;> try contradiction
    repeat' first
      | with_reducible apply put (prior.trans (.copy stored))
      | with_reducible exact failed
      | with_reducible apply succeeds
      | copy_step
  · exact seq failed (fun _ => ret _)

/-- A scalar store keeps the task tables and space IDs even after a copy-on-write fault. -/
theorem scalar {ctx last : Context} {n addr value b}
    (ran : ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n addr value).run ctx = .ok (b, last)) : MemoryFrame ctx.kernel last.kernel :=
  of_stores (scalar_edits ran)

/-- The copy-out itself (`writeUserBytesEnd`, lean-x86), complete or partial;
`writeUserBytesWithCount` compares its result with `.completed`. -/
theorem writeEnd {ctx last : Context} {addr bytes n full value}
    (ran : (writeUserBytesEnd addr bytes n full).run ctx = .ok (value, last)) : MemoryFrame ctx.kernel last.kernel := by
  let P := MemoryFrame ctx.kernel
  have space : Files.WriteActions.KernelKeeps P getAddressSpace := by unfold getAddressSpace; repeat' copy_step
  have shortFault (n m) : Files.WriteActions.KernelKeeps P (checkShortCopyFault n m) := by
    unfold checkShortCopyFault; repeat' copy_step
  apply (show Files.WriteActions.KernelKeeps P (writeUserBytesEnd addr bytes n full) from ?_) (.refl _) ran
  unfold writeUserBytesEnd
  repeat' first
    | (apply put; exact MemoryFrame.trans (by assumption) (copy (by assumption)))
    | with_reducible apply shortFault
    | with_reducible exact space
    | with_reducible apply inspect; intro c old
    | copy_step

/-- Any successful byte copy-out, including a partial store. -/
theorem write {ctx last : Context} {addr bytes full value}
    (ran : (writeUserBytes addr bytes full).run ctx = .ok (value, last)) : MemoryFrame ctx.kernel last.kernel := by
  let P := MemoryFrame ctx.kernel
  have ended (n) : Files.WriteActions.KernelKeeps P (writeUserBytesEnd addr bytes n full) :=
    fun prior run => MemoryFrame.trans prior (writeEnd run)
  have counted (n) : Files.WriteActions.KernelKeeps P (writeUserBytesWithCount addr bytes n full) := by
    unfold writeUserBytesWithCount
    repeat' first | with_reducible apply ended | copy_step
  apply (show Files.WriteActions.KernelKeeps P (writeUserBytes addr bytes full) from ?_) (.refl _) ran
  unfold writeUserBytes
  repeat' first | with_reducible apply counted | copy_step

end MemoryFrame
end ProvableZdr.Gate.Proof.Procs
