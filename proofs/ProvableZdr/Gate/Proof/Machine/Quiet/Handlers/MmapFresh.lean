import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealMmap

/-! # An `mmap` keeps the file tree and every page below the allocation cursor

`MFrame k u`: the tree, the open descriptions and the KVM table are kept, the allocation cursor
only grows, and every page below the old cursor keeps its bytes. Every way an `mmap` ends is
such a step when every known file has a page at each index within its size (`AllWhole`): the
space edits change only the spaces; a fresh mapping zeroes pages at the cursor; a file
mapping's `syncFile` fills no hole; a population copy goes to a fresh page. The only driver
with an `mmap` method is a KVM vCPU, which `VM.NoKvm` rules out. `MK k u` is `MFrame k u` from a
kernel with `VM.NoKvm` and `AllWhole`; it is a preorder, so the walk proves it for `mmap`
(`mk_mmapRow`). Under `FilePagesSealed` the file pages lie below the cursor, so `MFrame` gives
the inode frame (`MFrame.inodeFrame`). -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Memory

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- Every known file has a page at each index within its size. -/
def AllWhole (k : KernelData) : Prop :=
  ∀ file size pages, k.fileSystem.contents.get? file = some (.known size pages) →
    ∀ index < BackingStore.pageCount size, (pages.get? index).isSome

/-- The tree, the descriptions and the KVM table kept; the cursor grown; every page below the
old cursor kept. -/
structure MFrame (k u : KernelData) : Prop where
  tree : u.fileSystem = k.fileSystem
  next : k.backing.nextPage ≤ u.backing.nextPage
  old : ∀ p < k.backing.nextPage, ∀ off < BackingStore.pageSize,
    u.backing.read p off = k.backing.read p off
  openFiles : u.openFiles = k.openFiles
  kvm : u.drivers.kvm = k.drivers.kvm

namespace MFrame

theorem refl (k : KernelData) : MFrame k k := ⟨rfl, Nat.le_refl _, fun _ _ _ _ => rfl, rfl, rfl⟩

theorem trans {a b c : KernelData} (ab : MFrame a b) (bc : MFrame b c) : MFrame a c :=
  ⟨bc.tree.trans ab.tree, Nat.le_trans ab.next bc.next,
    fun p hp off ho => (bc.old p (Nat.lt_of_lt_of_le hp ab.next) off ho).trans (ab.old p hp off ho),
    bc.openFiles.trans ab.openFiles, bc.kvm.trans ab.kvm⟩

theorem same {k u : KernelData} (fs : u.fileSystem = k.fileSystem) (b : u.backing = k.backing)
    (o : u.openFiles = k.openFiles) (v : u.drivers.kvm = k.drivers.kvm) : MFrame k u :=
  ⟨fs, by rw [b]; exact Nat.le_refl _, fun _ _ _ _ => by rw [b], o, v⟩

theorem below {p off next : Nat} (hp : p < next) (ho : off < BackingStore.pageSize) :
    p * BackingStore.pageSize + off < next * BackingStore.pageSize :=
  calc
    _ < p * BackingStore.pageSize + BackingStore.pageSize := Nat.add_lt_add_left ho _
    _ = (p + 1) * BackingStore.pageSize := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hp

theorem mapFreshPages (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (gd : Bool) :
    MFrame k (k.mapFreshPages id start count perms kind gd) := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · show k.backing.nextPage ≤ k.backing.nextPage + count
    exact Nat.le_add_right _ _
  · intro p hp off ho
    show (BackingStore.clearPages _ _ _).read p off = _
    rw [LinuxUserProofs.Memory.read_clearPages]
    rw [ite_eq_left (Or.inl (below hp ho))]
    rfl

theorem copyFilePage_eq {k u : KernelData} {id n} (copied : k.copyFilePage id n = some u) :
    MFrame k u := by
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at copied
  obtain ⟨_, _, ⟨_, _⟩, made, eq⟩ := copied
  cases eq
  unfold AddressSpace.copyFilePage at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  simp only [Option.some.injEq, Prod.mk.injEq] at made
  obtain ⟨rfl, rfl⟩ := made
  refine ⟨rfl, Nat.le_succ _, ?_, rfl, rfl⟩
  intro p hp off ho
  have page : (p * BackingStore.pageSize + off) / BackingStore.pageSize = p := by
    rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < BackingStore.pageSize),
      Nat.div_eq_of_lt ho, Nat.add_zero]
  show (BackingStore.copyPage _ _ _).read p off = _
  rw [LinuxUserProofs.Memory.read_copyPage]
  split
  · rename_i h
    rw [page] at h
    exact absurd h (Nat.ne_of_lt hp)
  · rfl

theorem copyFilePage (k : KernelData) (id : AddressSpaceId) (n : Nat) :
    MFrame k ((k.copyFilePage id n).getD k) := by
  cases copied : k.copyFilePage id n with
  | none => exact refl k
  | some u => exact copyFilePage_eq copied

theorem copyFilePages (k : KernelData) (id : AddressSpaceId) (addr n : Nat) :
    MFrame k (k.copyFilePages id addr n) := by
  have loop (g : KernelData) (p count : Nat) : MFrame g (KernelData.copyFilePages.go id g p count) := by
    induction count generalizing g p with
    | zero => exact refl _
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact refl _ | split
      exact (copyFilePage g id p).trans (ih _ _)
  unfold KernelData.copyFilePages
  split <;> first | exact refl _ | exact loop _ _ _

theorem foldl_fixed {α β : Type} (f : β → α → β) (b : β) :
    ∀ l : List α, (∀ a ∈ l, f b a = b) → l.foldl f b = b
  | [], _ => rfl
  | a :: l, h => by
    rw [List.foldl_cons, h a (List.mem_cons_self ..)]
    exact foldl_fixed f b l (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem fillHoles_whole {s : KernelData} (aw : AllWhole s) (file : FileId) (indices : List Nat) :
    s.fillHoles file indices = s := by
  unfold KernelData.fillHoles
  apply foldl_fixed
  intro i _
  dsimp only
  split
  · rename_i size pages found
    apply ite_eq_left
    apply Bool.or_eq_true_iff.mpr
    by_cases h : BackingStore.pageCount size ≤ i
    · exact .inl (decide_eq_true h)
    · exact .inr (aw file size pages found i (by omega))
  · rfl

theorem syncFile (k : KernelData) (file : FileId) (aw : AllWhole k) : MFrame k (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact refl _
  · rw [fillHoles_whole aw]
    split <;> exact same rfl rfl rfl rfl

/-- The file pages lie below the cursor under the seal, so they keep their bytes. -/
theorem inodeFrame {k u : KernelData} (h : MFrame k u) (sealed : FilePagesSealed k) :
    Files.InodeFrame k u :=
  ⟨h.tree, fun p hp off ho => h.old p (sealed.allocated p hp) off ho⟩

end MFrame

theorem AllWhole.of_tree {k u : KernelData} (aw : AllWhole k) (tree : u.fileSystem = k.fileSystem) :
    AllWhole u := by
  intro file size pages found
  rw [tree] at found
  exact aw file size pages found

/-! ## The effects -/

theorem MFrame.mapFilePages (kernel : KernelData) (spaceId : AddressSpaceId)
    (a : Mmap.Arguments) (file : FileId) (address : Nat) (mayWrite : Bool)
    (populated : Mmap.PopulatedCount (Mmap.pagesWithinFile kernel file a)) (aw : AllWhole kernel) :
    MFrame kernel (Mmap.mapFilePages kernel spaceId a file address mayWrite populated) := by
  unfold Mmap.mapFilePages
  dsimp only
  refine MFrame.trans ?_ (MFrame.copyFilePages _ _ _ _)
  refine MFrame.trans ?_ (MFrame.syncFile _ _ (aw.of_tree rfl))
  exact MFrame.same rfl rfl rfl rfl

theorem MFrame.installFile (kernel : KernelData) (spaceId : AddressSpaceId)
    (a : Mmap.Arguments) (file : FileId) (address : Nat) (mayWrite : Bool)
    (populated : Mmap.PopulatedCount (Mmap.pagesWithinFile kernel file a)) (aw : AllWhole kernel) :
    MFrame kernel (Mmap.installFile kernel spaceId a file address mayWrite populated).kernel :=
  MFrame.mapFilePages kernel spaceId a file address mayWrite populated aw

/-- What a reply's choice does before a mapping: each failure is an `MFrame` step. -/
theorem resolve_casesM {α : Type} {space : AddressSpace} {minAddr : Nat}
    {a : Mmap.Arguments} {form : Mmap.Form} (kernel : KernelData) (spaceId : AddressSpaceId)
    (check : Nat → Option Errno) (fails : Syscalls.Effect → α) (selects : Nat → α)
    (choice : Mmap.Choice space minAddr a form) (P : α → Prop)
    (hf : ∀ e : Syscalls.Effect, MFrame kernel e.kernel → P (fails e)) (hs : ∀ n, P (selects n)) :
    P (choice.resolve kernel spaceId check fails selects) := by
  unfold Mmap.Choice.resolve
  split
  · dsimp only
    apply hf
    dsimp only [Syscalls.Effect.returning]
    split
    · exact MFrame.same rfl rfl rfl rfl
    · exact MFrame.refl _
  · split
    · exact hf _ (MFrame.refl _)
    · exact hs _
  · split
    · exact hf _ (MFrame.refl _)
    · exact hf _ (MFrame.same rfl rfl rfl rfl)

theorem MFrame.mmapEffect (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (a : Mmap.Arguments)
    (choice : Mmap.Choice space kernel.placementFloor a (Mmap.Form.ofAnonymous a)) :
    MFrame kernel (Mmap.effect kernel spaceId space a choice).kernel := by
  unfold Mmap.effect
  split
  · exact MFrame.refl _
  · refine resolve_casesM (P := fun e : Syscalls.Effect => MFrame kernel e.kernel) kernel spaceId _ _ _
      choice (fun _ h => h) fun n => ?_
    unfold Mmap.install
    exact MFrame.mapFreshPages _ _ _ _ _ _ _

theorem MFrame.selectFile (kernel : KernelData) (spaceId : AddressSpaceId)
    (space : AddressSpace) (a : Mmap.Arguments) (source : Mmap.Source)
    (choice : Mmap.Choice space kernel.placementFloor a
      (Mmap.Form.ofFile a source.waits (source.preUnmapRefused space kernel.capMmapFloor a)))
    {e : Syscalls.Effect} (h : Mmap.selectFile kernel spaceId space a source choice = .error e) :
    MFrame kernel e.kernel := by
  have resolved : ∀ {β : Type} (check : Nat → Option Errno) (selects : Nat → Except Syscalls.Effect β),
      (∀ n e', selects n = .error e' → MFrame kernel e'.kernel) →
      choice.resolve kernel spaceId check .error selects = .error e → MFrame kernel e.kernel :=
    fun check selects hs => resolve_casesM (P := fun r => r = .error e → MFrame kernel e.kernel)
      kernel spaceId check .error selects choice
      (fun e' h' eq => by cases eq; exact h') (fun n eq => hs n e eq)
  unfold Mmap.selectFile at h
  cases source with
  | badDescriptor =>
    cases h
    exact MFrame.refl _
  | file f md o =>
    dsimp only at h
    exact resolved _ _ (fun n e' eq => by cases eq) h

theorem MFrame.driverResolve (kernel : KernelData) (spaceId : AddressSpaceId)
    {space : AddressSpace} {minAddr : Nat} {a : Mmap.Arguments} {form : Mmap.Form}
    (check : Nat → Option Errno) (v : BitVec 64) (choice : Mmap.Choice space minAddr a form) :
    MFrame kernel (choice.resolve kernel spaceId check id fun _ => Syscalls.Effect.returning v kernel).kernel :=
  resolve_casesM (P := fun e : Syscalls.Effect => MFrame kernel e.kernel) kernel spaceId check _ _ choice
    (fun _ h => h) fun _ => MFrame.refl _

/-! ## The walk -/

/-- `MFrame` from a kernel with no KVM object whose known files are whole. -/
def MK (k u : KernelData) : Prop := VM.NoKvm k → AllWhole k → MFrame k u

theorem MK.refl (k : KernelData) : MK k k := fun _ _ => MFrame.refl k

theorem MK.trans {a b c : KernelData} (ab : MK a b) (bc : MK b c) : MK a c := fun nk aw =>
  have one := ab nk aw
  one.trans (bc (noKvm_same one.openFiles one.kvm nk) (aw.of_tree one.tree))

instance : Pre MK := ⟨MK.refl, MK.trans⟩

theorem From.effApplyMK {k x : KernelData} {e : Syscalls.Effect} (ok : AllWhole x → MFrame x e.kernel)
    (h : MK k x) : Walk.From MK k (applyEffect e) := by
  unfold applyEffect
  refine Walk.From.seq (Walk.From.setKernel ?_) (fun _ => Walk.From.ret _)
  intro nk aw
  have one := h nk aw
  exact one.trans (ok (aw.of_tree one.tree))

theorem From.throw_bindMK {k : KernelData} {α β : Type} (err : Stop) (f : α → SysM β) :
    Walk.From MK k (throw err >>= f) := by
  intro ctx last v _ ran
  obtain ⟨x, mid, r1, _⟩ := Walk.run_bind_ok ran
  cases r1

/-- A driver's `mmap` method: with no KVM object, the descriptor is no vCPU, and the null and
NSM devices map nothing. -/
theorem From.driverMapMK {k kernel : KernelData} {table : FileTable}
    (descriptor : Files.DescriptorContext kernel table)
    {map : MappingRequest → SysM (Option DriverMapping)}
    (route : Files.FileOperations.mmapRoute descriptor = .method map) (hk : MK k kernel)
    (req : MappingRequest) {β : Type} (f : Option DriverMapping → SysM β)
    (hf : Walk.From MK k (f none)) : Walk.From MK k (map req >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, r1, r2⟩ := Walk.run_bind_ok ran
  intro nk aw
  have one := hk nk aw
  have nkx : VM.NoKvm kernel := noKvm_same one.openFiles one.kvm nk
  unfold Files.FileOperations.mmapRoute at route
  cases ht : descriptor.openFile.target with
  | driver d =>
    simp only [ht] at route
    cases route
    cases d with
    | kvm o => exact absurd ht (nkx.files _ _ descriptor.openFilePresent o)
    | null n =>
      cases r1
      exact hf prior r2 nk aw
    | nsm n =>
      cases r1
      exact hf prior r2 nk aw
  -- lean-x86: a socket routes `mmap` to a gap (VSOCK model), like every other target.
  | _ => simp only [ht, reduceCtorEq] at route

syntax "mmap_effM" : tactic
macro_rules | `(tactic| mmap_effM) => `(tactic| exact From.effApplyMK (fun _ => MFrame.refl _) (by assumption))
macro_rules | `(tactic| mmap_effM) => `(tactic| exact From.effApplyMK (fun _ => MFrame.driverResolve _ _ _ _ _) (by assumption))
macro_rules | `(tactic| mmap_effM) => `(tactic| exact From.effApplyMK (fun _ => MFrame.selectFile _ _ _ _ _ _ (by assumption)) (by assumption))
macro_rules | `(tactic| mmap_effM) => `(tactic| exact From.effApplyMK (fun aw => MFrame.installFile _ _ _ _ _ _ _ aw) (by assumption))
macro_rules | `(tactic| mmap_effM) => `(tactic| exact From.effApplyMK (fun _ => MFrame.mmapEffect _ _ _ _ _) (by assumption))

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "applyEffect"; mmap_effM))

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_bind_fvar; refine From.driverMapMK _ (by assumption) (by assumption) _ _ ?_))

theorem mk_populatedRead (a : Mmap.Arguments) (limit : Nat) :
    Walk.Act MK (Mmap.PopulatedCount.read a limit) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Mmap.PopulatedCount.read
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

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "PopulatedCount.read"; exact Walk.From.of_act (mk_populatedRead _ _)))

set_option maxHeartbeats 4000000 in
theorem mk_executeFile (a : Mmap.Arguments) : Walk.Act MK (Mmap.executeFile a) := by
  refine Walk.Act.of_from fun _ => ?_
  cases hf : Mmap.fileSupported a with
  | false =>
    unfold Mmap.executeFile
    simp only [hf, Bool.not_false, ite_true]
    first | exact From.throw_bindMK _ _ | exact Walk.From.stop _
  | true =>
    unfold Mmap.executeFile
    simp only [hf, Bool.not_true, Bool.false_eq_true, ite_false]
    repeat' hwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Mmap.executeFile"; exact Walk.From.of_act (mk_executeFile _)))

set_option maxHeartbeats 4000000 in
theorem mk_mmapExecute (a : Mmap.Arguments) : Walk.Act MK (Mmap.execute a) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Mmap.execute
  repeat' hwalk

/-- The catalog's `mmap` row, around the return. -/
theorem mk_mmapRow (raw : RawArguments) :
    Walk.Act MK (Handler.returning (fun raw => Mmap.execute (Mmap.Arguments.decode raw)) raw) := by
  unfold Handler.returning
  exact Walk.Act.of_from (R := MK) fun _ => Walk.From.map _ (Walk.From.of_act (mk_mmapExecute _))

end ProvableZdr.Gate.Proof.Quiet.Handlers
