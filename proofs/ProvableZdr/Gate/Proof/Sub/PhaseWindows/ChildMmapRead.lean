import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildReadsIO
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerMappings
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorUpdates

/-! # A child's `mmap` keeps PID 1's bytes

Row 9 of `ChildMmapExecExitRead`: `HandlerReadOn [9]`.

Why a walk: no catalog frame states that a child's `mmap` keeps space 0 and the backing bytes
below the cursor. `Procs.MmapCall.body_preserves` gives only `MemoryFrame` (any spaces, any
backing), the descriptor frame `DescriptorOps` says nothing about pages, and
`MapView` (`Machine/KernelFrame/HandlerMappings.lean`) is private and covers rows 10/11/12 only.

`MapKeep k u` is that view without its `free` field: PID 1's task table and space 0 are
unchanged, the cursor only grows and every byte below the old cursor is unchanged. The `mmap`
walk is the `MapCall` walk (`Sub/KfFields/ModelOwnedMemory.lean:88-218`) with
`ModelMappingOwned` replaced by `MapKeep` and `OwnerSpace` by "the caller's space is not
space 0". The engine's driver sweep keeps the result by `Walk.dispatch_noKvm`, with `NoKvm` from
`Procs.MmapCall.body_preserves` at `DescriptorOps`. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildMmapRead
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame ChildReadsIO
open LinuxUser.Syscalls.Memory

/-- PID 1's view of a kernel step. Adapted from `Machine/KernelFrame/HandlerMappings.lean:8-13`
(`MapView`, without `free`). -/
structure MapKeep (k u : KernelData) : Prop where
  tasks : u.tasks = k.tasks
  parent : u.space? ⟨0⟩ = k.space? ⟨0⟩
  cursor : k.backing.nextPage ≤ u.backing.nextPage
  bytes : ∀ p, p < k.backing.nextPage → ∀ j < BackingStore.pageSize, u.backing.read p j = k.backing.read p j

namespace MapKeep

theorem refl (k : KernelData) : MapKeep k k := ⟨rfl, rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem trans {k m u : KernelData} (a : MapKeep k m) (b : MapKeep m u) : MapKeep k u :=
  ⟨b.tasks.trans a.tasks, b.parent.trans a.parent, Nat.le_trans a.cursor b.cursor,
    fun p low j bound => (b.bytes p (Nat.lt_of_lt_of_le low a.cursor) j bound).trans (a.bytes p low j bound)⟩

theorem modify {k : KernelData} {slot : AddressSpaceId} (off : slot ≠ ⟨0⟩) (f : AddressSpace → AddressSpace) :
    MapKeep k (k.modifySpace slot f) :=
  ⟨rfl, TwoProcessFrame.modifySpace_peer k off f, Nat.le_refl _, fun _ _ _ _ => rfl⟩

/-- Adapted from `Machine/KernelFrame/HandlerMappings.lean:22-30` (`MapView.fresh`). -/
theorem fresh {k : KernelData} {slot : AddressSpaceId} (off : slot ≠ ⟨0⟩) (a n perm kind down) :
    MapKeep k (k.mapFreshPages slot a n perm kind down) := by
  refine ⟨rfl, TwoProcessFrame.modifySpace_peer _ off _, Nat.le_add_right _ _, ?_⟩
  intro p low j bound
  unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate BackingStore.allocate KernelData.modifySpace
  exact VM.read_clearPages_outside {k.backing with nextPage := k.backing.nextPage + n}
    k.backing.nextPage n p j bound (fun inside => (Nat.not_le_of_lt low) inside.1)

/-- Adapted from `Sub/PhaseWindows/ChildReadsIO.lean:99-122` (`fillHoles_read`, cursor part). -/
theorem fillHoles_cursor (k : KernelData) (file : FileId) (indices : List Nat) :
    k.backing.nextPage ≤ (k.fillHoles file indices).backing.nextPage := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u : KernelData => k.backing.nextPage ≤ u.backing.nextPage) _ _
    (Nat.le_refl _)
  intro u prior idx _
  dsimp only
  cases hc : u.fileSystem.contents.get? file with
  | none => exact prior
  | some contents =>
    cases contents with
    | unknown _ => exact prior
    | known size pages =>
      dsimp only
      split
      · exact prior
      · exact Nat.le_trans prior (Nat.le_succ _)

theorem syncFile_cursor (k : KernelData) (file : FileId) :
    k.backing.nextPage ≤ (k.syncFile file).backing.nextPage := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact Nat.le_refl _
  · generalize hx : k.fillHoles file _ = v
    have low : k.backing.nextPage ≤ v.backing.nextPage := hx ▸ fillHoles_cursor ..
    split <;> exact low

theorem sync {k : KernelData} (plain : Space0Plain k) (file : FileId) : MapKeep k (k.syncFile file) :=
  ⟨(Handlers.syncFile k file).tasks, (sync_reads plain file).2, syncFile_cursor k file,
    fun _ low _ bound => syncFile_read k file low bound⟩

/-- A copy-on-write repair in a space other than space 0. -/
theorem copyFilePage {k u : KernelData} {slot : AddressSpaceId} {page : Nat} (off : slot ≠ ⟨0⟩)
    (got : k.copyFilePage slot page = some u) : MapKeep k u := by
  refine ⟨(Procs.copyFilePage_tables got).1, ?_, ?_,
    fun _ low _ bound => BssStep.copyFilePage_read_below got low bound⟩
  · unfold KernelData.copyFilePage at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
    obtain ⟨sp, vm, ⟨copy, store⟩, repaired, rfl⟩ := got
    exact TwoProcessFrame.modifySpace_peer _ off _
  · -- Adapted from `CrossTaskWalk.lean:79-91` (`PageStep.copyFilePage`, cursor part).
    unfold KernelData.copyFilePage at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
    obtain ⟨sp, vm, ⟨copy, store⟩, repaired, rfl⟩ := got
    unfold AddressSpace.copyFilePage at repaired
    split at repaired <;> try contradiction
    split at repaired <;> try contradiction
    cases repaired
    exact Nat.le_succ _

/-- Adapted from `Machine/KernelFrame/Stores.lean:17-30` (`StoreEdits.pages`). -/
theorem copies (k : KernelData) {slot : AddressSpaceId} (off : slot ≠ ⟨0⟩) (addr n : Nat) :
    MapKeep k (k.copyFilePages slot addr n) := by
  have loop (g : KernelData) (p count : Nat) : MapKeep g (KernelData.copyFilePages.go slot g p count) := by
    induction count generalizing g p with
    | zero => exact .refl _
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact .refl _ | split
      apply MapKeep.trans _ (ih _ _)
      cases copied : g.copyFilePage slot p with
      | none => exact .refl _
      | some u => exact copyFilePage off copied
  unfold KernelData.copyFilePages
  split <;> first | exact .refl _ | exact loop _ _ _

theorem filePages {k : KernelData} {slot : AddressSpaceId} (off : slot ≠ ⟨0⟩) (plain : Space0Plain k)
    (args : Mmap.Arguments) (file address mayWrite populated) :
    MapKeep k (Mmap.mapFilePages k slot args file address mayWrite populated) := by
  unfold Mmap.mapFilePages
  dsimp only
  refine ((modify off _).trans (sync ?_ file)).trans (copies _ off _ _)
  exact plain.of_eq (TwoProcessFrame.modifySpace_peer _ off _)

/-- PID 1's bytes at the gate are read through PID 1's task, space 0 and backing pages below the
cursor. Adapted from `Machine/KernelFrame/HandlerMappings.lean:57-74` (`peer_mapping_gateByte`). -/
theorem gateByte {h s w} (inv : Invariant installed h s w) (mi : MachineInv s) {u : KernelData}
    (view : MapKeep s.external u) (a : Nat) :
    Control.gateByte {s with external := u} a = Control.gateByte s a := by
  obtain ⟨parent, row, _, _, _⟩ := mi.pid1.pid1Process.task
  have sid := inv.endpoint.refined.machine.images.taskSpace parent row
  have now : u.task? pid1 = some parent := by simpa only [KernelData.task?, view.tasks] using row
  simp only [Control.gateByte, now, row, bind, Option.bind, sid, view.parent]
  cases vm : s.external.space? ⟨0⟩ with
  | none => rfl
  | some sp =>
    cases mapped : sp.mappingAt? a with
    | none => simp only [AddressSpace.readByte?, AddressSpace.resolve, mapped, bind, Option.bind]
    | some m =>
      cases back : m.backing with
      | none => simp only [AddressSpace.readByte?, AddressSpace.resolve, mapped, back, bind, Option.bind, Option.map_none]
      | some pb =>
        have same := view.bytes pb (parent_page_below_cursor inv vm mapped back) (a % BackingStore.pageSize)
          (Nat.mod_lt _ (by decide))
        simp only [AddressSpace.readByte?, AddressSpace.resolve, mapped, back, Option.map_some, bind, Option.bind, same]

end MapKeep

/-! ## The `mmap` walk

Adapted from `Sub/KfFields/ModelOwnedMemory.lean:88-218` (`MapCall`, `ModelMappingOwned` →
`MapKeep`, `OwnerSpace` → `off`). -/

namespace MapCall
open LinuxUser.Syscalls Walk Memory.Mmap

private def From {α : Type} (k : KernelData) (op : SysM α) : Prop :=
  ∀ {c last v}, c.kernel = k → op.run c = .ok (v,last) → MapKeep k last.kernel

private theorem readBind {k : KernelData} {α β : Type} {op : SysM α} {f : α → SysM β}
    (read : Reads op) (rest : ∀ v, From k (f v)) : From k (op >>= f) := by
  intro c last v src ran
  obtain ⟨v,mid,first,tail⟩ := run_bind_ok ran
  exact rest v ((read first).trans src) tail

private theorem knownTask {k : KernelData} {α : Type} {t : Task} {f : Task → SysM α}
    (selected : k.currentTask? = some t) (rest : From k (f t)) : From k (getCurrentTask >>= f) := by
  intro c last v src ran
  obtain ⟨v,mid,first,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,found⟩ := run_getCurrentTask first
  cases Option.some.inj ((src ▸ found).symm.trans selected)
  exact rest src tail

private theorem inspect {k : KernelData} {α : Type} {f : Context → SysM α}
    (rest : ∀ c, c.kernel = k → From k (f c)) : From k (get >>= f) := by
  intro c last v src ran
  exact rest c src src (by simpa only [StateT.run_bind,StateT.run_get,pure_bind] using ran)

private theorem effect {k : KernelData} (e : Syscalls.Effect) (h : MapKeep k e.kernel) :
    From k (applyEffect e) := by rintro _ _ _ _ ⟨⟩; exact h

private theorem stop {k : KernelData} {α : Type} (e : Stop) : From k (throw e : SysM α) := by
  rintro _ _ _ _ ⟨⟩

private theorem stopBind {k} {α β : Type} (e : Stop) (f : α → SysM β) : From k ((throw e : SysM α) >>= f) := by
  intro c last v _ ran
  obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
  cases bad

private theorem resolve {α : Type} {sp minimum args form k slot} (off : slot ≠ ⟨0⟩)
    (choice : Choice sp minimum args form) (check : Nat → Option Errno)
    (failed : Syscalls.Effect → α) (success : Nat → α) (pred : α → Prop)
    (onFailure : ∀ e, MapKeep k e.kernel → pred (failed e)) (onSuccess : ∀ a, pred (success a)) :
    pred (choice.resolve k slot check failed success) := by
  cases choice <;> simp only [Choice.resolve] <;>
    repeat' first
      | (apply onFailure; dsimp only [Syscalls.Effect.returning]; repeat' first | exact .refl _ | exact .modify off _ | split)
      | apply onSuccess
      | split

private theorem failedFile {k slot} (off : slot ≠ ⟨0⟩) (sp args src)
    (choice : Choice sp k.placementFloor args (Form.ofFile args src.waits (src.preUnmapRefused sp k.capMmapFloor args))) {failure}
    (bad : selectFile k slot sp args src choice = .error failure) : MapKeep k failure.kernel := by
  cases src <;> cases choice <;> simp only [selectFile, Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad; dsimp only [Syscalls.Effect.returning]; repeat' first | exact .refl _ | exact .modify off _ | split)
    | split at bad

private theorem anonymous {k slot} (off : slot ≠ ⟨0⟩) (space args)
    (choice : Choice space k.placementFloor args (Form.ofAnonymous args)) :
    MapKeep k (Mmap.effect k slot space args choice).kernel := by
  unfold Mmap.effect
  split
  · exact .refl _
  · apply resolve off choice _ id _ (fun e => MapKeep k e.kernel) (fun _ h => h)
    exact fun _ => .fresh off _ _ _ _ _

local macro "choiceRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.choiceRead)
local macro "sourceRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.sourceRead)
local macro "countRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.countRead)
local macro "methodRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.methodRead)

local macro "map_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply stopBind
  | with_reducible apply stop
  | rw [pure_bind]
  | with_reducible refine knownTask (k := _) (t := _) (by assumption) ?_
  | with_reducible refine inspect (fun c same => ?_); try rw [same]
  | with_reducible refine readBind (choiceRead _ _ _ _) (fun _ => ?_)
  | with_reducible refine readBind (sourceRead _ _ _) (fun _ => ?_)
  | with_reducible refine readBind (countRead _ _) (fun _ => ?_)
  | with_reducible refine readBind (Reads.descriptor ..) (fun _ => ?_)
  | with_reducible refine readBind (methodRead _ (by assumption) _) (fun _ => ?_)
  | with_reducible refine readBind Reads.space (fun _ => ?_)
  | with_reducible refine readBind Reads.table (fun _ => ?_)
  | with_reducible apply stop
  | split)

set_option maxHeartbeats 1600000 in
private theorem file {k : KernelData} {t : Task} (cur : k.currentTask? = some t)
    (off : t.space ≠ ⟨0⟩) (plain : Space0Plain k) (args) : From k (executeFile args) := by
  unfold executeFile
  -- lean-x86 opens `executeFile` with a `fileSupported` check.
  cases sup : Mmap.fileSupported args <;>
    simp only [sup, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  all_goals repeat' first
    | (apply effect; exact .refl _)
    | (apply effect; exact MapKeep.filePages off plain _ _ _ _ _)
    | (apply effect; exact failedFile off _ _ _ _ (by assumption))
    | map_step

set_option maxHeartbeats 1000000 in
private theorem withoutDriver {k tab} {t : Task} (cur : k.currentTask? = some t)
    (off : t.space ≠ ⟨0⟩) (args) (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) :
    From k (executeDriverWithoutMmap args d) := by
  unfold executeDriverWithoutMmap
  repeat' first
    | (apply effect; exact .refl _)
    | (apply effect; apply resolve off _ _ id _ (fun e => MapKeep k e.kernel)
        (fun _ h => h) (fun _ => .refl _))
    | map_step

private theorem driver {k : KernelData} {t : Task} (cur : k.currentTask? = some t)
    (off : t.space ≠ ⟨0⟩) (args opened noExec mapping) : From k (executeDriverMapping args opened noExec mapping) := by
  have failed {sp minimum} (ch : Choice sp minimum args .driver) (test : Nat → Option Errno) {e}
      (bad : ch.resolve k t.space test Except.error Except.ok = .error e) : MapKeep k e.kernel :=
    resolve off ch test (Except.error (α := Nat)) Except.ok (fun res => res = .error e → MapKeep k e.kernel)
      (fun _ h eq => by cases eq; exact h) (fun _ eq => nomatch eq) bad
  unfold executeDriverMapping
  repeat' first
    | (apply effect; exact .refl _)
    | (apply effect; exact failed _ _ (by assumption))
    | (apply effect; exact .modify off _)
    | map_step

set_option maxHeartbeats 2000000 in
private theorem handler {k : KernelData} {t : Task} (cur : k.currentTask? = some t)
    (off : t.space ≠ ⟨0⟩) (plain : Space0Plain k) (args) : From k (Mmap.execute args) := by
  unfold Mmap.execute
  repeat' first
    | (apply effect; exact anonymous off _ _ _)
    | with_reducible exact withoutDriver cur off _ _
    | with_reducible exact driver cur off _ _ _ _
    | with_reducible exact file cur off plain _
    | map_step

/-- A child's `mmap` (catalog row 9) keeps PID 1's view, through the engine's driver sweep. -/
theorem keep {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (nine : Engine.syscallNumber call.entry.context = 9)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    MapKeep s.external r.kernel := by
  obtain ⟨sel, found, _⟩ := pendingSyscall_lookup call
  have cur : s.external.currentTask? = some call.task := by
    simpa only [KernelData.currentTask?, sel, Option.bind_some] using found
  have off : call.task.space ≠ ⟨0⟩ := (mi.peerPages.2.peers tid call.task child found).1
  rw [nine] at ran
  refine And.left (Walk.dispatch_noKvm (R := fun v => MapKeep s.external v ∧ VM.NoKvm v) And.right
    (handler := Handler.returning fun raw => Mmap.execute (.decode raw)) rfl ?_ ran)
  intro last out body
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  exact ⟨handler cur off (.of_prefix pk) _ rfl inner,
    ((Procs.MmapCall.body_preserves (S := DescriptorOps s.external) DescriptorOps.memory
      DescriptorOps.syncFile _) (DescriptorOps.refl mi.pid1.noKvm) inner).free⟩

end MapCall

/-- Kernel-frame's `HandlerReadOn` for row 9: a child's `mmap` keeps every byte PID 1 reads at the
gate. -/
theorem mmap_readOn {h s w answers a b} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (read : Control.gateByte s a = some b) :
    HandlerReadOn [9] s answers a b := by
  intro tid r call child _ member ran
  have nine : Engine.syscallNumber call.entry.context = 9 :=
    BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)
  rw [(MapCall.keep mi pk call child nine ran).gateByte inv mi a]
  exact read

end ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildMmapRead
