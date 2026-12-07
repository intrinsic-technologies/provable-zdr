import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealMmap
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Kept

/-! # `HandlerFrame 9`: `mmap`

Row 9 of the footprint keeps the pipes (`{ pipes := false }`). Every `mmap` effect changes only the
spaces, the backing store (fresh pages, filled holes) and the files (`syncFile`), so
`Kept (footprint 9)` holds for every run, for any flags, a vCPU mapping included: the vCPU's
`mmap` method only reads the VM. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Memory
open ProvableZdr.Gate.Proof.Sub.CatalogFrames

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

theorem footprint9_files : (footprint 9).files = true := rfl

/-- A step outside the ttys, the pipes, the open files and the VMs that does not lower the
cursor, for a row that does not keep the files. -/
theorem kept_outside {row : Footprint} (hf : row.files = true) {k u : KernelData}
    (ttys : u.ttys = k.ttys) (pipes : u.pipes = k.pipes) (openFiles : u.openFiles = k.openFiles)
    (kvm : u.drivers.kvm = k.drivers.kvm) (next : k.backing.nextPage ≤ u.backing.nextPage) : Kept row k u :=
  ⟨.of_ttys ttys, (fun h => by rw [hf] at h; cases h), (fun h => by rw [hf] at h; cases h),
    fun _ => pipes, (fun _ => by rw [openFiles]), noKvm_same openFiles kvm, next⟩

theorem kept_modifySpace {row : Footprint} (hf : row.files = true) (k : KernelData)
    (id : AddressSpaceId) (f : AddressSpace → AddressSpace) : Kept row k (k.modifySpace id f) :=
  kept_outside hf rfl rfl rfl rfl (Nat.le_refl _)

theorem kept_mapFreshPages {row : Footprint} (hf : row.files = true) (k : KernelData)
    (id : AddressSpaceId) (start count : Nat) (perm : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) (growsDown : Bool) :
    Kept row k (k.mapFreshPages id start count perm kind growsDown) := by
  rw [mapFreshPages_eq]
  exact kept_outside hf rfl rfl rfl rfl (Nat.le_add_right _ count)

theorem fillHoles_others (s : KernelData) (file : FileId) (indices : List Nat) :
    (s.fillHoles file indices).ttys = s.ttys ∧ (s.fillHoles file indices).pipes = s.pipes := by
  unfold KernelData.fillHoles
  refine foldl_inv (fun t : KernelData => t.ttys = s.ttys ∧ t.pipes = s.pipes) _
    (fun t index h => ?_) indices s ⟨rfl, rfl⟩
  dsimp only
  split
  · split
    · exact h
    · exact h
  · exact h

theorem kept_syncFile {row : Footprint} (hf : row.files = true) (s : KernelData) (file : FileId) :
    Kept row s (s.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact Kept.refl _ _
  · split
    · exact kept_outside hf (fillHoles_others s file _).1 (fillHoles_others s file _).2
        (fresh_fillHoles s file _).openFiles (fresh_fillHoles s file _).kvm
        (fresh_fillHoles s file _).grows
    · exact kept_outside hf (fillHoles_others s file _).1 (fillHoles_others s file _).2
        (fresh_fillHoles s file _).openFiles (fresh_fillHoles s file _).kvm
        (fresh_fillHoles s file _).grows

theorem kept_mapFilePages {row : Footprint} (hf : row.files = true) (kernel : KernelData)
    (spaceId : AddressSpaceId) (a : Mmap.Arguments) (file : FileId) (address : Nat)
    (mayWrite : Bool) (populated : Mmap.PopulatedCount (Mmap.pagesWithinFile kernel file a)) :
    Kept row kernel (Mmap.mapFilePages kernel spaceId a file address mayWrite populated) := by
  unfold Mmap.mapFilePages
  dsimp only
  exact Kept.trans (kept_modifySpace hf _ _ _)
    (Kept.trans (kept_syncFile hf _ _) (Kept.copyFilePages _ _ _ _ _))

/-! ## The effects -/

theorem kept_resolve {α : Type} {space : AddressSpace} {minAddr : Nat}
    {a : Mmap.Arguments} {form : Mmap.Form} {row : Footprint} (hfiles : row.files = true)
    (kernel : KernelData) (spaceId : AddressSpaceId) (check : Nat → Option Errno)
    (fails : Syscalls.Effect → α) (selects : Nat → α) (choice : Mmap.Choice space minAddr a form)
    (P : α → Prop) (hf : ∀ e : Syscalls.Effect, Kept row kernel e.kernel → P (fails e))
    (hs : ∀ n, P (selects n)) : P (choice.resolve kernel spaceId check fails selects) := by
  unfold Mmap.Choice.resolve
  split
  · dsimp only
    apply hf
    dsimp only [Syscalls.Effect.returning]
    split
    · exact kept_modifySpace hfiles _ _ _
    · exact Kept.refl _ _
  · split
    · exact hf _ (Kept.refl _ _)
    · exact hs _
  · split
    · exact hf _ (Kept.refl _ _)
    · exact hf _ (kept_modifySpace hfiles _ _ _)

theorem kept_mmapEffect {row : Footprint} (hfiles : row.files = true) (kernel : KernelData)
    (spaceId : AddressSpaceId) (space : AddressSpace) (a : Mmap.Arguments)
    (choice : Mmap.Choice space kernel.placementFloor a (Mmap.Form.ofAnonymous a)) :
    Kept row kernel (Mmap.effect kernel spaceId space a choice).kernel := by
  unfold Mmap.effect
  split
  · exact Kept.refl _ _
  · refine kept_resolve (P := fun e : Syscalls.Effect => Kept row kernel e.kernel) hfiles kernel
      spaceId _ _ _ choice (fun _ h => h) fun n => ?_
    unfold Mmap.install
    exact kept_mapFreshPages hfiles _ _ _ _ _ _ _

theorem kept_installFile {row : Footprint} (hfiles : row.files = true) (kernel : KernelData)
    (spaceId : AddressSpaceId) (a : Mmap.Arguments) (file : FileId) (address : Nat)
    (mayWrite : Bool) (populated : Mmap.PopulatedCount (Mmap.pagesWithinFile kernel file a)) :
    Kept row kernel (Mmap.installFile kernel spaceId a file address mayWrite populated).kernel :=
  kept_mapFilePages hfiles kernel spaceId a file address mayWrite populated

theorem kept_selectFile {row : Footprint} (hfiles : row.files = true) (kernel : KernelData)
    (spaceId : AddressSpaceId) (space : AddressSpace) (a : Mmap.Arguments) (source : Mmap.Source)
    (choice : Mmap.Choice space kernel.placementFloor a
      (Mmap.Form.ofFile a source.waits (source.preUnmapRefused space kernel.capMmapFloor a))) {e : Syscalls.Effect}
    (h : Mmap.selectFile kernel spaceId space a source choice = .error e) :
    Kept row kernel e.kernel := by
  have resolved : ∀ {β : Type} (check : Nat → Option Errno)
      (selects : Nat → Except Syscalls.Effect β),
      (∀ n e', selects n = .error e' → Kept row kernel e'.kernel) →
      choice.resolve kernel spaceId check .error selects = .error e → Kept row kernel e.kernel :=
    fun check selects hs => kept_resolve (P := fun r => r = .error e → Kept row kernel e.kernel)
      hfiles kernel spaceId check .error selects choice
      (fun e' h' eq => by cases eq; exact h') (fun n eq => hs n e eq)
  unfold Mmap.selectFile at h
  cases source with
  | badDescriptor =>
    cases h
    exact Kept.refl _ _
  | file f md o =>
    dsimp only at h
    exact resolved _ _ (fun n e' eq => by cases eq) h

theorem kept_driverResolve {row : Footprint} (hfiles : row.files = true) (kernel : KernelData)
    (spaceId : AddressSpaceId) {space : AddressSpace} {minAddr : Nat} {a : Mmap.Arguments}
    {form : Mmap.Form} (check : Nat → Option Errno) (v : BitVec 64)
    (choice : Mmap.Choice space minAddr a form) :
    Kept row kernel
      (choice.resolve kernel spaceId check id fun _ => Syscalls.Effect.returning v kernel).kernel :=
  kept_resolve (P := fun e : Syscalls.Effect => Kept row kernel e.kernel) hfiles kernel spaceId
    check _ _ choice (fun _ h => h) fun _ => Kept.refl _ _

/-- A driver mapping's failure, through `Except`. -/
theorem kept_resolveError {row : Footprint} (hfiles : row.files = true) (kernel : KernelData)
    (spaceId : AddressSpaceId) {space : AddressSpace} {minAddr : Nat} {a : Mmap.Arguments}
    {form : Mmap.Form} (check : Nat → Option Errno) (choice : Mmap.Choice space minAddr a form)
    {e : Syscalls.Effect}
    (h : choice.resolve kernel spaceId check Except.error Except.ok = Except.error e) :
    Kept row kernel e.kernel :=
  kept_resolve (P := fun r : Except Syscalls.Effect Nat => r = .error e → Kept row kernel e.kernel)
    hfiles kernel spaceId check _ _ choice (fun _ h' eq => by cases eq; exact h')
    (fun _ eq => by cases eq) h

theorem kept_installDriverMapping {row : Footprint} (hfiles : row.files = true)
    (kernel : KernelData) (spaceId : AddressSpaceId) (mapping : DriverMapping)
    (a : Mmap.Arguments) (address : Nat) :
    Kept row kernel (Mmap.installDriverMapping kernel spaceId mapping a address).kernel := by
  unfold Mmap.installDriverMapping
  exact kept_modifySpace hfiles _ _ _

/-! ## The walk -/

theorem From.keptApply {row : Footprint} {k x : KernelData} {e : Syscalls.Effect}
    (ok : Kept row x e.kernel) (h : Kept row k x) : Walk.From (Kept row) k (applyEffect e) := by
  unfold applyEffect
  exact Walk.From.seq (Walk.From.setKernel (Kept.trans h ok)) (fun _ => Walk.From.ret _)

theorem kept_vcpuMapping (row : Footprint) (id : KvmVcpuId) (req : MappingRequest) :
    Walk.Act (Kept row) (Kvm.vcpuMapping id req) :=
  Walk.Act.of_from fun _ => by unfold Kvm.vcpuMapping; repeat' hwalk

theorem kept_driverMapping (row : Footprint) (d : DriverFile) (req : MappingRequest) :
    Walk.Act (Kept row) (d.mapping req) := by
  cases d with
  | kvm o =>
    cases o with
    | vcpu id =>
      exact Walk.Act.of_from (R := Kept row) fun _ =>
        Walk.From.map _ (Walk.From.of_act (kept_vcpuMapping row id req))
    | _ => exact Walk.Act.of_from (R := Kept row) fun _ => Walk.From.ret _
  | _ => exact Walk.Act.of_from (R := Kept row) fun _ => Walk.From.ret _

/-- A driver's `mmap` method, whatever the driver. -/
theorem From.keptDriverMap {row : Footprint} {k kernel : KernelData} {table : FileTable}
    (descriptor : Files.DescriptorContext kernel table)
    {map : MappingRequest → SysM (Option DriverMapping)}
    (route : Files.FileOperations.mmapRoute descriptor = .method map)
    (req : MappingRequest) {β : Type} (f : Option DriverMapping → SysM β)
    (hf : ∀ x, Walk.From (Kept row) k (f x)) : Walk.From (Kept row) k (map req >>= f) := by
  unfold Files.FileOperations.mmapRoute at route
  cases ht : descriptor.openFile.target with
  | driver d =>
    simp only [ht] at route
    cases route
    exact Walk.From.seq (Walk.From.of_act (kept_driverMapping row d req)) hf
  -- lean-x86: a socket routes `mmap` to a gap (VSOCK model), like every other target.
  | _ => simp only [ht, reduceCtorEq] at route

theorem kept_populatedRead (row : Footprint) (a : Mmap.Arguments) (limit : Nat) :
    Walk.Act (Kept row) (Mmap.PopulatedCount.read a limit) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Mmap.PopulatedCount.read
  -- As in `sk_populatedRead`: the body's subtype is not reducibly `PopulatedCount limit`.
  apply Walk.From.branch
  · exact Walk.From.ret _
  · refine Walk.From.seq Walk.From.answer fun x => ?_
    split
    · apply Walk.From.dbranch
      · intro _
        exact Walk.From.ret _
      · intro _
        exact Walk.From.stop _
    · exact Walk.From.stop _

/-- The frame of an `mmap` effect, from the walk's hypothesis at the kernel it was built from. -/
syntax "mmap_kept" : tactic
macro_rules | `(tactic| mmap_kept) => `(tactic| exact From.keptApply (Kept.refl _ _) (by assumption))
macro_rules | `(tactic| mmap_kept) => `(tactic| exact From.keptApply (kept_installDriverMapping footprint9_files _ _ _ _ _) (by assumption))
macro_rules | `(tactic| mmap_kept) => `(tactic| exact From.keptApply (kept_driverResolve footprint9_files _ _ _ _ _) (by assumption))
macro_rules | `(tactic| mmap_kept) => `(tactic| exact From.keptApply (kept_selectFile footprint9_files _ _ _ _ _ _ (by assumption)) (by assumption))
macro_rules | `(tactic| mmap_kept) => `(tactic| exact From.keptApply (kept_installFile footprint9_files _ _ _ _ _ _ _) (by assumption))
macro_rules | `(tactic| mmap_kept) => `(tactic| exact From.keptApply (kept_mmapEffect footprint9_files _ _ _ _ _) (by assumption))
macro_rules | `(tactic| mmap_kept) => `(tactic| exact From.keptApply (kept_resolveError footprint9_files _ _ _ _ ‹_›) (by assumption))

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "applyEffect"; mmap_kept))

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_bind_fvar; refine From.keptDriverMap _ (by assumption) _ _ (fun _ => ?_)))

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "PopulatedCount.read"; exact Walk.From.of_act (kept_populatedRead _ _ _)))

set_option maxHeartbeats 4000000 in
theorem kept_executeFile (a : Mmap.Arguments) :
    Walk.Act (Kept (footprint 9)) (Mmap.executeFile a) := by
  refine Walk.Act.of_from fun _ => ?_
  -- lean-x86 opens `executeFile` with a `fileSupported` check (as in `sk_executeFile`).
  cases hf : Mmap.fileSupported a with
  | false =>
    unfold Mmap.executeFile
    simp only [hf, Bool.not_false, ite_true]
    first
      | exact Walk.From.stop _
      | (intro ctx last v _ ran
         obtain ⟨x, mid, r1, _⟩ := Walk.run_bind_ok ran
         cases r1)
  | true =>
    unfold Mmap.executeFile
    simp only [hf, Bool.not_true, Bool.false_eq_true, ite_false]
    repeat' hwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Mmap.executeFile"; exact Walk.From.of_act (kept_executeFile _)))

set_option maxHeartbeats 4000000 in
theorem kept_mmapExecute (a : Mmap.Arguments) :
    Walk.Act (Kept (footprint 9)) (Mmap.execute a) :=
  Walk.Act.of_from fun _ => by unfold Mmap.execute; repeat' hwalk

/-- **`HandlerFrame 9`.** -/
theorem frame_9 :
    HandlerFrame 9 (Handler.returning fun raw => Mmap.execute (Mmap.Arguments.decode raw)) := by
  refine handlerFrame_of_kept fun raw => ?_
  unfold Handler.returning
  exact Walk.Act.of_from (R := Kept (footprint 9)) fun _ =>
    Walk.From.map _ (Walk.From.of_act (kept_mmapExecute _))

end ProvableZdr.Gate.Proof.Quiet.Handlers
