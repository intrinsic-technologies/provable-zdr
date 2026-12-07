import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsMem
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsIO
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorUpdates

/-! # A child's mmap preserves parent-page isolation

The catalog records descriptor-table effects. The readable-byte frame in
`PhaseWindows.ChildMmapRead` allows arbitrary changes to a child's page table.
For isolation we distinguish splits, unmaps, fresh allocations, and file mappings.
The only driver capable of returning backing pages is excluded by `VM.NoKvm`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame
open Sub.ExecIsolation.IsolationProof Sub.PhaseWindows Sub.ChildExecPath
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory

namespace MmapRow

/-- Fresh file regions initially have no backing. Entries outside the region keep theirs.
Adapted from `Machine/PrefixDecisions.lean:1103-1130`. -/
private theorem unbacked (start : Nat) (region : AddressSpace.Region) :
    PagesWithin (fun sp => sp.mapRegion start region (fun _ => { backing := none })) := by
  intro sp q p hit
  refine ⟨q, ?_⟩
  by_cases empty : region.pageCount = 0
  · simpa [AddressSpace.mapRegion, empty] using hit
  · rw [VM.mapRegion_pages _ _ _ _ empty] at hit
    split at hit
    · cases hit
    · exact hit

/-- Each successful private copy substitutes a fresh page, including across a partially
populated range. Adapted from `CrossTaskWalk.lean:132-149`. -/
private theorem copies (k : KernelData) (slot : AddressSpaceId) (addr len : Nat) :
    Keeps k (k.copyFilePages slot addr len) := by
  have loop (n page : Nat) (s : KernelData) :
      Keeps s (KernelData.copyFilePages.go slot s page n) := by
    induction n generalizing s page with
    | zero => exact fun iso alloc => ⟨iso, alloc⟩
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      repeat' first | exact fun iso alloc => ⟨iso, alloc⟩ | split
      cases got : s.copyFilePage slot page with
      | none => exact ih _ _
      | some changed => exact (copyFilePage_keeps got).trans (ih _ _)
  unfold KernelData.copyFilePages
  split
  · exact fun iso alloc => ⟨iso, alloc⟩
  · exact loop _ _ k

private def MapSafe (k u : KernelData) : Prop := IsoFree k → Isolated u

private theorem same (k : KernelData) : MapSafe k k := And.left

private theorem filePages {k : KernelData} {slot : AddressSpaceId} (off : slot ≠ ⟨0⟩)
    (plain : ChildReadsIO.Space0Plain k) (args : Mmap.Arguments) (file address mayWrite populated) :
    MapSafe k (Mmap.mapFilePages k slot args file address mayWrite populated) := by
  intro old
  unfold Mmap.mapFilePages
  dsimp only
  apply (copies _ _ _ _).apply
  have first := old.modifyPeer off (unbacked (address / BackingStore.pageSize)
    { pageCount := Range.pageCount args.length, permissions := args.permissions,
      kind := Mmap.fileKind args mayWrite ⟨file, args.offset.toNat / BackingStore.pageSize⟩ })
  apply (Keeps.same (fun alloc => (ParentFileMemory.sync _ alloc file).pages alloc)
    (ChildReadsIO.sync_reads (plain.of_eq (TwoProcessFrame.modifySpace_peer _ off _)) file).2).apply
  exact first.1

open Walk Memory.Mmap

/-! The control flow below is adapted from `Sub/PhaseWindows/ChildMmapRead.lean:160-312`.
At a driver method the no-KVM premise refines the result to `none`. -/
private def From {α : Type} (k : KernelData) (op : SysM α) : Prop :=
  ∀ {c last v}, c.kernel = k → op.run c = .ok (v,last) → MapSafe k last.kernel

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

private theorem effect {k : KernelData} (e : Syscalls.Effect) (h : MapSafe k e.kernel) :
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
    (onFailure : ∀ e, MapSafe k e.kernel → pred (failed e)) (onSuccess : ∀ a, pred (success a)) :
    pred (choice.resolve k slot check failed success) := by
  cases choice <;> simp only [Choice.resolve] <;>
    repeat' first
      | (apply onFailure; dsimp only [Syscalls.Effect.returning]; repeat' first | exact same _ | exact fun h => (h.modifyPeer off (within_splitRange _ _)).1 | exact fun h => (h.modifyPeer off (within_unmapPages _ _)).1 | split)
      | apply onSuccess
      | split

private theorem failedFile {k slot} (off : slot ≠ ⟨0⟩) (sp args src)
    (choice : Choice sp k.placementFloor args (Form.ofFile args src.waits (src.preUnmapRefused sp k.capMmapFloor args))) {failure}
    (bad : selectFile k slot sp args src choice = .error failure) : MapSafe k failure.kernel := by
  cases src <;> cases choice <;> simp only [selectFile, Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad; dsimp only [Syscalls.Effect.returning]; repeat' first | exact same _ | exact fun h => (h.modifyPeer off (within_splitRange _ _)).1 | exact fun h => (h.modifyPeer off (within_unmapPages _ _)).1 | split)
    | split at bad

private theorem anonymous {k slot} (off : slot ≠ ⟨0⟩) (space args)
    (choice : Choice space k.placementFloor args (Form.ofAnonymous args)) :
    MapSafe k (Mmap.effect k slot space args choice).kernel := by
  unfold Mmap.effect
  split
  · exact same _
  · apply resolve off choice _ id _ (fun e => MapSafe k e.kernel) (fun _ h => h)
    exact fun _ h => (h.freshPeer off _ _ _ _ _).1

local macro "choiceRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.choiceRead)
local macro "sourceRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.sourceRead)
local macro "countRead" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.ProcessMmap ProvableZdr.Gate.Proof.Procs.MmapCall.countRead)

/-- Adapted from `Machine/PrefixSyscallsA.lean:2576-2594`. Only the KVM driver can
return a mapping, and the source file table contains no KVM object. -/
private theorem driverNone {k : KernelData} {tab : FileTable} (d : Files.DescriptorContext k tab)
    {method : MappingRequest → SysM (Option DriverMapping)}
    (route : Files.FileOperations.mmapRoute d = .method method) (req : MappingRequest)
    {α : Type} {f : Option DriverMapping → SysM α} (rest : From k (f none)) :
    From k (method req >>= f) := by
  intro c last v src ran old
  unfold Files.FileOperations.mmapRoute at route
  generalize eq : d.openFile.target = target at route
  -- lean-x86: a socket routes `mmap` to a gap (VSOCK model), like every other target.
  cases target <;> try contradiction
  case driver file =>
    injection route with h; subst method
    cases file with
    | null _ | nsm _ =>
      exact rest src (by simpa only [DriverFile.mapping, pure_bind] using ran) old
    | kvm object => exact (old.2.files _ _ d.openFilePresent object eq).elim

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
  | with_reducible refine readBind Reads.space (fun _ => ?_)
  | with_reducible refine readBind Reads.table (fun _ => ?_)
  | with_reducible apply stop
  | split)

set_option maxHeartbeats 1600000 in
private theorem file {k : KernelData} {t : Task} (cur : k.currentTask? = some t)
    (off : t.space ≠ ⟨0⟩) (plain : ChildReadsIO.Space0Plain k) (args) : From k (executeFile args) := by
  unfold executeFile
  -- lean-x86 opens `executeFile` with a `fileSupported` check.
  cases sup : Mmap.fileSupported args <;>
    simp only [sup, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  all_goals repeat' first
    | (apply effect; exact same _)
    | (apply effect; exact filePages off plain _ _ _ _ _)
    | (apply effect; exact failedFile off _ _ _ _ (by assumption))
    | map_step

set_option maxHeartbeats 1000000 in
private theorem withoutDriver {k tab} {t : Task} (cur : k.currentTask? = some t)
    (off : t.space ≠ ⟨0⟩) (args) (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) :
    From k (executeDriverWithoutMmap args d) := by
  unfold executeDriverWithoutMmap
  repeat' first
    | (apply effect; exact same _)
    | (apply effect; apply resolve off _ _ id _ (fun e => MapSafe k e.kernel)
        (fun _ h => h) (fun _ => same _))
    | map_step

set_option maxHeartbeats 2000000 in
private theorem handler {k : KernelData} {t : Task} (cur : k.currentTask? = some t)
    (off : t.space ≠ ⟨0⟩) (plain : ChildReadsIO.Space0Plain k) (args) : From k (Mmap.execute args) := by
  unfold Mmap.execute
  repeat' first
    | (apply effect; exact anonymous off _ _ _)
    | with_reducible exact withoutDriver cur off _ _
    | with_reducible refine driverNone _ (by assumption) _ ?_
    | with_reducible exact file cur off plain _
    | map_step

end MmapRow

/-- A child mmap preserves parent isolation and allocation bounds, including after the
driver sweep. -/
theorem mmapRow : RowIso [9] := by
  intro h s w answers tid r call inv mi pk child pending member ran old
  obtain ⟨sel, found, _⟩ := pendingSyscall_lookup call
  have cur : s.external.currentTask? = some call.task := by
    simpa only [KernelData.currentTask?, sel, Option.bind_some] using found
  have off := (mi.peerPages.2.peers tid call.task child found).1
  rw [show Engine.syscallNumber call.entry.context = 9 from
    BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)] at ran
  refine (Walk.dispatch_noKvm (R := IsoFree) (fun h => h.2)
    (handler := Handler.returning fun raw => Mmap.execute (.decode raw)) rfl ?_ ran).1
  intro last out body
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  exact ⟨MmapRow.handler cur off (.of_prefix pk) _ rfl inner ⟨old, mi.pid1.noKvm⟩,
    ((Procs.MmapCall.body_preserves (S := DescriptorOps s.external) DescriptorOps.memory
      DescriptorOps.syncFile _) (DescriptorOps.refl mi.pid1.noKvm) inner).free⟩

end ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
