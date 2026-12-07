import ProvableZdr.Gate.Proof.Sub.CatalogFrames.TtyLeaves
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.Sealed
import ProvableZdr.Gate.LinuxLemmas.UserMemory

/-! # A walkable frame for a census row

`Kept row k u` collects what `HandlerEffect` asks of a handler whose footprint is `row`:

- every tty's output is kept;
- when the row keeps the files, the tree is kept and a store leaves the file bytes and keeps the
  pages sealed (`SealedFrame`);
- the pipes, and the open descriptions, when the row keeps them;
- the absence of KVM objects;
- the allocation cursor only grows (so later pages are fresh).

It is a preorder (`Pre`), so the walker (`hwalk`) proves it for a whole handler from
its kernel updates. `Kept.effect` turns it into `HandlerEffect` for a row's number. The leaves:

- an update outside the ttys, the file system, the backing store, the spaces, the pipes, the open
  descriptions and the VMs (`Kept.of_fields`);
- a kernel store (`KernelFrame.StoreEdits`: `copyToUser`, `copyFilePage(s)`, `failedStore`);
- a stack growth, which extends a mapping of the space (`Kept.growAt`, `from_growingAt`);
- `setSignalMask`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

/-- What a handler with footprint `row` keeps. -/
structure Kept (row : Footprint) (k u : KernelData) : Prop where
  tty : TtyKept k u
  fs : row.files = false → u.fileSystem = k.fileSystem
  files : row.files = false → SealedFrame k u
  pipes : row.pipes = false → u.pipes = k.pipes
  openFiles : row.openFiles = false → u.openFiles.openFiles = k.openFiles.openFiles
  noKvm : VM.NoKvm k → VM.NoKvm u
  next : k.backing.nextPage ≤ u.backing.nextPage

namespace Kept

theorem refl (row : Footprint) (k : KernelData) : Kept row k k :=
  ⟨.refl k, fun _ => rfl, fun _ => .refl k, fun _ => rfl, fun _ => rfl, id, Nat.le_refl _⟩

theorem trans {row : Footprint} {a b c : KernelData} (ab : Kept row a b) (bc : Kept row b c) :
    Kept row a c :=
  ⟨ab.tty.trans bc.tty, fun f => (bc.fs f).trans (ab.fs f), fun f => (ab.files f).trans (bc.files f),
    fun p => (bc.pipes p).trans (ab.pipes p), fun o => (bc.openFiles o).trans (ab.openFiles o),
    fun free => bc.noKvm (ab.noKvm free), Nat.le_trans ab.next bc.next⟩

instance (row : Footprint) : Pre (Kept row) := ⟨refl row, trans⟩

/-- The frame of a row gives the handler effect of its number. -/
theorem effect {nr : Nat} {raw : RawArguments} {k u : KernelData} (h : Kept (footprint nr) k u) :
    HandlerEffect nr raw k u :=
  ⟨fun _ => h.tty, fun sealed noKvm _ =>
    ⟨fun f => h.files f sealed, h.pipes, h.openFiles, fun _ => h.noKvm noKvm⟩⟩

/-- An update outside the observed tables, backing, spaces and VMs. -/
theorem of_fields {row : Footprint} {k u : KernelData} (ttys : u.ttys = k.ttys)
    (fs : u.fileSystem = k.fileSystem) (back : u.backing = k.backing) (spaces : u.spaces = k.spaces)
    (pipes : u.pipes = k.pipes) (descs : u.openFiles.openFiles = k.openFiles.openFiles)
    (vms : u.drivers.kvm.vms = k.drivers.kvm.vms) : Kept row k u :=
  ⟨.of_ttys ttys, fun _ => fs,
    fun _ sealed => ⟨⟨fs, fun _ _ _ _ => by rw [back]⟩, sealed.same fs (by rw [back]) spaces⟩,
    fun _ => pipes, fun _ => descs,
    fun free => ⟨by simpa only [descs] using free.files, by rw [vms]; exact free.vms⟩,
    Nat.le_of_eq (by rw [back])⟩

theorem of_fieldsOf {row : Footprint} {k u : KernelData} (h : fieldsOf u = fieldsOf k) :
    Kept row k u := by
  simp only [fieldsOf, Prod.mk.injEq] at h
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  exact of_fields a b c d e (by rw [f]) (by rw [g])

/-- Every field but the backing store and the address spaces. -/
structure Others (k u : KernelData) : Prop where
  ttys : u.ttys = k.ttys
  fs : u.fileSystem = k.fileSystem
  next : k.backing.nextPage ≤ u.backing.nextPage
  pipes : u.pipes = k.pipes
  openFiles : u.openFiles = k.openFiles
  kvm : u.drivers.kvm = k.drivers.kvm

theorem Others.of_stores {k u : KernelData} (h : StoreEdits k u) : Others k u := by
  induction h with
  | refl k => exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  | page copied =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at copied
    obtain ⟨_, _, ⟨_, _⟩, made, eq⟩ := copied
    cases eq
    unfold AddressSpace.copyFilePage at made
    split at made <;> try contradiction
    split at made <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at made
    obtain ⟨rfl, rfl⟩ := made
    exact ⟨rfl, rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  | backing _ written =>
    exact ⟨rfl, rfl, Nat.le_of_eq (VM.writeBytes_nextPage written).symm, rfl, rfl, rfl⟩
  | trans _ _ one two =>
    exact ⟨two.ttys.trans one.ttys, two.fs.trans one.fs, Nat.le_trans one.next two.next,
      two.pipes.trans one.pipes, two.openFiles.trans one.openFiles, two.kvm.trans one.kvm⟩

/-- A kernel store. -/
theorem of_stores {row : Footprint} {k u : KernelData} (h : StoreEdits k u) : Kept row k u :=
  have o := Others.of_stores h
  ⟨.of_ttys o.ttys, fun _ => o.fs, fun _ => sealed_stores h, fun _ => o.pipes,
    fun _ => by rw [o.openFiles],
    fun free => ⟨by simpa only [o.openFiles] using free.files, by rw [o.kvm]; exact free.vms⟩, o.next⟩

theorem copyToUser {row : Footprint} {k u : KernelData} {addr bytes}
    (copied : k.copyToUser addr bytes = some u) : Kept row k u :=
  of_stores (StoreEdits.copy copied)

theorem copyFilePage_eq {row : Footprint} {k u : KernelData} {id n}
    (copied : k.copyFilePage id n = some u) : Kept row k u :=
  of_stores (StoreEdits.page copied)

theorem copyFilePage (row : Footprint) (k : KernelData) (id : AddressSpaceId) (n : Nat) :
    Kept row k ((k.copyFilePage id n).getD k) := by
  cases copied : k.copyFilePage id n with
  | none => exact refl row k
  | some u => exact copyFilePage_eq copied

theorem copyFilePages (row : Footprint) (k : KernelData) (id : AddressSpaceId) (addr n : Nat) :
    Kept row k (k.copyFilePages id addr n) :=
  of_stores (StoreEdits.pages k id addr n)

theorem failedStore (row : Footprint) (k : KernelData) (addr n : Nat) :
    Kept row k (k.failedStore addr n) :=
  of_stores (StoreEdits.failedStore k addr n)

/-- A stack growth that extends the mapping `stack` found in the space: in a sealed kernel no
mapping maps a file shared (`FilePagesSealed.mapping_unshared`). -/
theorem growAt (row : Footprint) (k : KernelData) (id : AddressSpaceId) (start count a : Nat)
    (stack : AddressSpace.Mapping) (hit : k.mappingAt? id a = some stack) :
    Kept row k (StackGrowth.grow k id start count stack.permissions stack.kind) := by
  have o : Others k (StackGrowth.grow k id start count stack.permissions stack.kind) := by
    by_cases hc : count = 0
    · have same : StackGrowth.grow k id start count stack.permissions stack.kind = k := by
        simp [StackGrowth.grow, hc]
      rw [same]
      exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
    · rw [grow_eq k id start count _ _ hc]
      exact ⟨rfl, rfl, Nat.le_add_right _ _, rfl, rfl, rfl⟩
  exact ⟨.of_ttys o.ttys, fun _ => o.fs,
    fun _ => sealed_grow k id start count _ _ (fun sealed => sealed.mapping_unshared hit),
    fun _ => o.pipes, fun _ => by rw [o.openFiles],
    fun free => noKvm_grow free id start count _ _, o.next⟩

theorem setSignalMask (row : Footprint) (k : KernelData) (tid mask) :
    Kept row k (k.setSignalMask tid mask) :=
  of_fieldsOf (setSignalMask_fields k tid mask)

end Kept

/-! ## Stack growth -/

/-- Stack growth retries the body from a grown stack; each growth extends the mapping found above
the new pages. A relation that every such growth keeps is kept. -/
theorem from_growingAt {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {α : Type}
    {body : SysM α}
    (grow : ∀ k' id start count a (stack : AddressSpace.Mapping), k'.mappingAt? id a = some stack →
      R k' (StackGrowth.grow k' id start count stack.permissions stack.kind))
    (hb : From R k body) : From R k (growingStacks body) := by
  intro ctx last v prior ran
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran prior
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  revert prior
  induction fuel generalizing state answers with
  | zero => intro _; contradiction
  | succ fuel ih =>
    intro prior
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack hit
        exact ih _ _ ran (Pre.trans prior (grow _ _ _ _ _ _ hit))
      · contradiction
    · rename_i val mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact hb (last := mid) prior ok
    · contradiction

theorem act_growingAt {R : KernelData → KernelData → Prop} [Pre R] {α : Type} {body : SysM α}
    (grow : ∀ k' id start count a (stack : AddressSpace.Mapping), k'.mappingAt? id a = some stack →
      R k' (StackGrowth.grow k' id start count stack.permissions stack.kind))
    (h : Walk.Act R body) : Walk.Act R (growingStacks body) := by
  with_reducible refine Walk.Act.of_from (R := R) (fun k => ?_)
  with_reducible exact from_growingAt grow (Walk.From.of_act h)

/-- A nested `growingStacks` block inside a `Kept` walk. -/
theorem kept_from_growing {row : Footprint} {k : KernelData} {α : Type} {body : SysM α}
    (hb : From (Kept row) k body) : From (Kept row) k (growingStacks body) :=
  from_growingAt (fun _ _ _ _ _ _ hit => Kept.growAt row _ _ _ _ _ _ hit) hb

macro_rules | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine kept_from_growing ?_)

/-! ## The walk -/

/-- A leaf `Kept row a u` where an equation `f m … = some (… u …)` produced `u`. -/
macro "kept_eq" t:term : tactic =>
  `(tactic| with_reducible refine Kept.trans ?_ ($t (by with_reducible assumption)))

/-- The relation's closers for `Kept row k u`. -/
macro "kept_base" : tactic => `(tactic| first
  | with_reducible exact Kept.refl _ _
  | kept_eq Kept.copyToUser
  | kept_eq Kept.copyFilePage_eq
  | with_reducible exact Kept.copyFilePage _ _ _ _
  | with_reducible exact Kept.copyFilePages _ _ _ _ _
  | with_reducible exact Kept.failedStore _ _ _ _
  | with_reducible exact Kept.setSignalMask _ _ _ _
  | (refine Kept.of_fields ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (ttys_eq; done)))

/-- Close `Kept row k u` by unfolding the update; results of `Option` and `Except` computations
are introduced with their equations. -/
macro "kept_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | kept_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; kept_base)
  | ((with_reducible show Walk.ExP _ _); intro _ _; (try dsimp only); kept_base)
  | ((with_reducible show Walk.OptP _ _); intro _ _; (try dsimp only); kept_base)
  | ((with_reducible show Walk.ExP _ _); rintro ⟨_, _⟩ _; (try dsimp only); kept_base)
  | ((with_reducible show Walk.OptP _ _); rintro ⟨_, _⟩ _; (try dsimp only); kept_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show Kept _ _ _); kept_leaf; done))

/-! ## Shared subroutines -/

set_option maxHeartbeats 1000000 in
theorem kept_writeUserScalar (row : Footprint) (n a v) : Walk.Act (Kept row) ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n a v) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (kept_writeUserScalar _ _ _ _))

set_option maxHeartbeats 1000000 in
theorem kept_writeUserBytesWithCount (row : Footprint) (a bs n full) :
    Walk.Act (Kept row) (writeUserBytesWithCount a bs n full) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (kept_writeUserBytesWithCount _ _ _ _ _))

/-! ## From walks to `HandlerFrame` -/

theorem kept_growing {row : Footprint} {α : Type} {body : SysM α} (h : Walk.Act (Kept row) body) :
    Walk.Act (Kept row) (growingStacks body) :=
  act_growingAt (fun _ _ _ _ _ _ hit => Kept.growAt row _ _ _ _ _ _ hit) h

/-- A row whose every run keeps its footprint's frame. -/
theorem handlerFrame_of_kept {nr : Nat} {handler : Handler}
    (walk : ∀ raw, Walk.Act (Kept (footprint nr)) (handler raw)) : HandlerFrame nr handler :=
  fun raw _ _ _ ran => (walk raw ran).effect

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
