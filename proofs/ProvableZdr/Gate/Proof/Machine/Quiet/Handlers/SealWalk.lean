import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealInv
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MemoryInodes
import ProvableZdr.Gate.Proof.Machine.ChildTransfers

/-! # Walking a handler for the seal invariant

The leaves of `SealKept`: updates outside the file pages, the spaces, the open files and the
VMs; the kernel stores and stack growth (`memoryInodes`); a fatal exit (
`fileEffect_exit`); metadata changes that keep every inode's kind; offset moves of a description the
handler read; epoll notifications. A stack grows with the kind of the stack mapping above it, which
the seal shows maps no file shared (`From.growingAt`). -/

set_option linter.unusedSectionVars false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame
open Walk Retry

theorem SealKept.refl (k : KernelData) : SealKept k k := id

/-- The seal from its parts: the file pages, the cursor and the spaces as before, and the KVM facts
kept. -/
theorem SealKept.of_parts {k u : KernelData} (pages : u.fileSystem.pages = k.fileSystem.pages)
    (next : u.backing.nextPage = k.backing.nextPage) (spaces : u.spaces = k.spaces)
    (nk : VM.NoKvm k → VM.NoKvm u) (dev : NoKvmDevice k → NoKvmDevice u) : SealKept k u := by
  rintro ⟨sealed, free, d⟩
  have sp : ∀ id, u.space? id = k.space? id := fun id => by simp only [KernelData.space?, spaces]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, nk free, dev d⟩
  · intro p hp; rw [pages] at hp; rw [next]; exact sealed.allocated p hp
  · intro id s f; rw [sp] at f; rw [pages]; exact sealed.covered id s f
  · intro id s f; rw [sp] at f; rw [next]; exact sealed.stored id s f
  · intro id s f; rw [sp] at f; exact sealed.disjoint id s f
  · intro id s f; rw [sp] at f; exact sealed.unshared id s f

theorem noKvm_same {k u : KernelData} (openFiles : u.openFiles = k.openFiles) (kvm : u.drivers.kvm = k.drivers.kvm)
    (free : VM.NoKvm k) : VM.NoKvm u :=
  ⟨fun id f found => free.files id f (by rw [openFiles] at found; exact found),
    by rw [kvm]; exact free.vms⟩

theorem SealKept.of_fileEffect {k u : KernelData} (h : FileEffect k u) : SealKept k u := by
  rintro ⟨sealed, free, dev⟩
  obtain ⟨io, sealed', free'⟩ := h sealed free
  exact ⟨sealed', free', NoKvmDevice.of_sameMetadata (congrArg FileSystem.metadata io.tree) dev⟩

theorem SealKept.of_stores {k u : KernelData} (h : StoreEdits k u) : SealKept k u :=
  SealKept.of_fileEffect (FileEffect.store memoryInodes.stores h)

theorem SealKept.copyToUser {k u : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some u) :
    SealKept k u := SealKept.of_stores (StoreEdits.copy ok)
theorem SealKept.copyFilePage_eq {k u : KernelData} {id n} (h : k.copyFilePage id n = some u) :
    SealKept k u := SealKept.of_stores (.page h)
theorem SealKept.copyFilePages (k : KernelData) (id addr n) : SealKept k (k.copyFilePages id addr n) :=
  SealKept.of_stores (StoreEdits.pages k id addr n)
theorem SealKept.failedStore (k : KernelData) (addr n) : SealKept k (k.failedStore addr n) :=
  SealKept.of_stores (StoreEdits.failedStore k addr n)
theorem SealKept.copyFilePage (k : KernelData) (id n) : SealKept k ((k.copyFilePage id n).getD k) := by
  cases h : k.copyFilePage id n with
  | none => exact SealKept.refl k
  | some u => exact SealKept.copyFilePage_eq h

theorem SealKept.grow {k : KernelData} {id start count perm kind}
    (nk : FilePagesSealed k → ∀ page w, kind ≠ .sharedFile page w) :
    SealKept k (StackGrowth.grow k id start count perm kind) :=
  SealKept.of_fileEffect (memoryInodes.growth k id start count perm kind nk)

theorem SealKept.release {k u : KernelData} (h : OpenRelease k u) : SealKept k u :=
  SealKept.of_fileEffect (FileEffect.of_release h)

/-! ## Metadata, offsets and epoll -/

theorem NoKvmDevice.modify' {k u : KernelData} (dev : NoKvmDevice k) {file : FileId}
    {f : FileMetadata → FileMetadata} (kind : ∀ m, (f m).kind = m.kind)
    (h : u.fileSystem.metadata = k.fileSystem.metadata.modify file f) : NoKvmDevice u := by
  intro id md found
  rw [h, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at found
  split at found
  · rename_i same
    have e := Nat.compare_eq_eq.mp same
    subst e
    cases hm : k.fileSystem.metadata[file]? with
    | none => rw [hm] at found; cases found
    | some m =>
      rw [hm] at found; cases found; rw [kind]
      exact dev file m (by rw [Std.TreeMap.get?_eq_getElem?]; exact hm)
  · exact dev id md (by rw [Std.TreeMap.get?_eq_getElem?]; exact found)

theorem removePrivileges_kind (cred : Credentials) (m : FileMetadata) :
    (m.removePrivileges cred).kind = m.kind := by
  unfold FileMetadata.removePrivileges; split <;> rfl

theorem SealKept.removeFilePrivileges (k : KernelData) (file : FileId) (cred : Credentials) :
    SealKept k (k.removeFilePrivileges file cred) :=
  SealKept.of_parts rfl rfl rfl (noKvm_same rfl rfl)
    (fun d => NoKvmDevice.modify' d (removePrivileges_kind cred) rfl)

/-- Moving the offset of a description that the handler read from `x`. -/
theorem SealKept.setOffsetFrom {x m : KernelData} {id : OpenFileId} {o : OpenFile} (h : SealKept x m)
    (present : x.openFiles.openFiles.get? id = some o) (offset : Nat) :
    SealKept x (m.setOpenFileOffset id o offset) := by
  intro inv
  have target := inv.noKvm.files id o present
  obtain ⟨sealed, free, dev⟩ := h inv
  refine ⟨sealed.same rfl rfl rfl, ⟨?_, free.vms⟩, dev⟩
  intro j f found
  simp only [KernelData.setOpenFileOffset, OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact target
  · exact free.files j f (by rw [Std.TreeMap.get?_eq_getElem?]; exact found)

theorem noKvm_mapEpolls {k : KernelData} (free : VM.NoKvm k) (f : Epoll.State → Epoll.State) :
    VM.NoKvm { k with openFiles := k.openFiles.mapEpolls f } := by
  refine ⟨?_, free.vms⟩
  intro id file found ko
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
  cases hf : k.openFiles.openFiles[id]? with
  | none => rw [hf] at found; cases found
  | some opened =>
    rw [hf] at found
    simp only [Option.map_some, Option.some.injEq] at found
    subst found
    split
    · intro h; cases h
    all_goals exact free.files id opened (by rw [Std.TreeMap.get?_eq_getElem?]; exact hf) ko

theorem SealKept.mapEpolls (k : KernelData) (f : Epoll.State → Epoll.State) :
    SealKept k { k with openFiles := k.openFiles.mapEpolls f } :=
  SealKept.of_parts rfl rfl rfl (fun free => noKvm_mapEpolls free f) (fun d => d)

theorem SealKept.notifyTty (k : KernelData) (id : TtyId) (events : BitVec 32) :
    SealKept k (k.notifyTty id events) := by
  unfold KernelData.notifyTty; exact SealKept.mapEpolls _ _

/-! ## Open-file tables without KVM targets -/

/-- Every description of `t` is on no KVM object or is the one `base` has. -/
def OpenOk (base t : OpenFileTable) : Prop :=
  ∀ j f, t.openFiles.get? j = some f → (∀ ko, f.target ≠ .driver (.kvm ko)) ∨ base.openFiles.get? j = some f

theorem OpenOk.refl (base : OpenFileTable) : OpenOk base base := fun _ _ h => .inr h

theorem OpenOk.insert {base t : OpenFileTable} (h : OpenOk base t) {j : OpenFileId} {o : OpenFile}
    (target : ∀ ko, o.target ≠ .driver (.kvm ko)) : OpenOk base (t.insert j o) := by
  intro i f found
  simp only [OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact .inl target
  · exact h i f (by rw [Std.TreeMap.get?_eq_getElem?]; exact found)

theorem OpenOk.mapEpolls {base t : OpenFileTable} (h : OpenOk base t) (f : Epoll.State → Epoll.State) :
    OpenOk base (t.mapEpolls f) := by
  intro i file found
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
  cases hf : t.openFiles[i]? with
  | none => rw [hf] at found; cases found
  | some opened =>
    rw [hf] at found
    simp only [Option.map_some, Option.some.injEq] at found
    subst found
    split
    · exact .inl (fun _ h => by cases h)
    all_goals exact h i opened (by rw [Std.TreeMap.get?_eq_getElem?]; exact hf)

theorem OpenOk.noKvm {k u : KernelData} (h : OpenOk k.openFiles u.openFiles) (vms : u.drivers.kvm.vms = k.drivers.kvm.vms)
    (free : VM.NoKvm k) : VM.NoKvm u := by
  refine ⟨fun j f found ko => ?_, by rw [vms]; exact free.vms⟩
  rcases h j f found with ok | old
  · exact ok ko
  · exact free.files j f old ko

/-- The seal from equations for its parts and open-file targets without KVM objects. -/
theorem SealKept.of_open {k u : KernelData} (contents : u.fileSystem.contents = k.fileSystem.contents)
    (next : u.backing.nextPage = k.backing.nextPage) (spaces : u.spaces = k.spaces)
    (opened : OpenOk k.openFiles u.openFiles) (vms : u.drivers.kvm.vms = k.drivers.kvm.vms)
    (metadata : u.fileSystem.metadata = k.fileSystem.metadata) : SealKept k u :=
  SealKept.of_parts (by unfold FileSystem.pages; rw [contents]) next spaces (opened.noKvm vms)
    (NoKvmDevice.of_sameMetadata metadata)

/-! ## Exit and stack growth -/

theorem seal_fatal (pid : ProcessId) (status : ExitStatus) : Walk.Act SealKept (Exit.fatal pid status) :=
  fun {ctx} _ _ ran => SealKept.of_fileEffect (fileEffect_exit memoryInodes.stores
    (ExitEffects.fatal ctx.kernel pid status (ctx := ctx) (.tables rfl) ran))

/-- Stack growth retries the body from a grown stack, with the kind of the stack mapping above. -/
theorem From.growingAt {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {α : Type}
    {body : SysM α}
    (grow : ∀ k' id start count (stack : AddressSpace.Mapping) addr, k'.mappingAt? id addr = some stack →
      R k' (StackGrowth.grow k' id start count stack.permissions stack.kind))
    (hb : Walk.From R k body) : Walk.From R k (growingStacks body) := by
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
        exact ih _ _ ran (Pre.trans prior (grow _ _ _ _ stack _ hit))
      · contradiction
    · rename_i val mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact hb (last := mid) prior ok
    · contradiction

theorem From.growingSeal {k : KernelData} {α : Type} {body : SysM α}
    (hb : Walk.From SealKept k body) : Walk.From SealKept k (growingStacks body) :=
  From.growingAt (fun _ _ _ _ _ _ hit => SealKept.grow (fun sealed => sealed.mapping_unshared hit)) hb

/-! ## Head guard for subroutine lemmas

Every `hwalk_lemma` alternative runs on every goal of a walk. `walk_head` fails at once unless the
goal is `Walk.From R k op` with `op` headed by a constant whose name ends in one of the given
suffixes, so a lemma's `exact` only runs on the goals it may close. -/

open Lean Elab Tactic Meta in
elab "walk_head" ps:(ppSpace str)+ : tactic => do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.getAppFn.isConstOf ``Walk.From do throwError "walk_head: not a walk goal"
  let op := ty.appArg!.consumeMData
  let some n := op.getAppFn.constName? | throwError "walk_head: no constant head"
  let s := n.toString
  unless ps.any (fun p => let p := p.getString; s == p || s.endsWith ("." ++ p)) do
    throwError "walk_head: {n}"

macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "growingStacks"; with_reducible refine From.growingSeal ?_))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Exit.fatal"; with_reducible exact Walk.From.of_act (seal_fatal _ _)))

/-! ## Steps that only read -/

/-- A Gate.step that only reads keeps every preorder. -/
theorem From.ofReads {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {α : Type}
    {op : SysM α} (r : ProvableZdr.Gate.Proof.Walk.Reads op) : Walk.From R k op :=
  fun prior ran => by rw [r ran]; exact prior

macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "checkUserAccess"; with_reducible exact From.ofReads (ProvableZdr.Gate.Proof.Walk.Reads.access _ _ _)))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "readUserBytes"; with_reducible exact From.ofReads (ProvableZdr.Gate.Proof.Walk.Reads.readBytes _ _)))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "importUserIovecs"; with_reducible exact From.ofReads (ProvableZdr.Gate.Proof.Walk.Reads.importIovecs _ _)))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "descriptorContext?"; with_reducible exact From.ofReads (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _)))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "getCurrentTask"; with_reducible exact From.ofReads ProvableZdr.Gate.Proof.Walk.Reads.task))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "getAddressSpace"; with_reducible exact From.ofReads ProvableZdr.Gate.Proof.Walk.Reads.space))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "getFileTable"; with_reducible exact From.ofReads ProvableZdr.Gate.Proof.Walk.Reads.table))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "readSucceedsOr"; with_reducible exact From.ofReads (ProvableZdr.Gate.Proof.Walk.Reads.succeeds _)))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "readErrorAnswer?"; with_reducible exact From.ofReads (ProvableZdr.Gate.Proof.Walk.Reads.errors _)))

/-! ## Range loops -/

theorem From.forIn'List {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {α β : Type} :
    ∀ (xs : List α) (init : β) (f : (a : α) → a ∈ xs → β → SysM (ForInStep β)),
      (∀ a h b, Walk.From R k (f a h b)) → Walk.From R k (forIn' xs init f)
  | [], init, f, _ => by rw [List.forIn'_nil]; exact Walk.From.ret _
  | x :: xs, init, f, hf => by
    rw [List.forIn'_cons]
    refine Walk.From.seq (hf _ _ _) fun step => ?_
    cases step with
    | done b => exact Walk.From.ret b
    | yield b => exact From.forIn'List xs b _ (fun a h b => hf _ _ _)

theorem From.forIn'Range {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {β : Type}
    (r : Std.Legacy.Range) (init : β) (f : (a : Nat) → a ∈ r → β → SysM (ForInStep β))
    (hf : ∀ a h b, Walk.From R k (f a h b)) : Walk.From R k (Std.Legacy.Range.forIn' r init f) := by
  change Walk.From R k (forIn' r init f)
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact From.forIn'List _ _ _ (fun _ _ _ => hf _ _ _)

theorem From.forInRange {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {β : Type}
    (r : Std.Legacy.Range) (init : β) (f : Nat → β → SysM (ForInStep β))
    (hf : ∀ a b, Walk.From R k (f a b)) : Walk.From R k (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Walk.From.forIn _ _ _ hf

macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "forIn"; with_reducible refine From.forInRange _ _ _ (fun _ _ => ?_)))
macro_rules | `(tactic| hwalk_lemma) => `(tactic| (walk_head "forIn'"; with_reducible refine From.forIn'Range _ _ _ (fun _ _ _ => ?_)))

/-! ## Leaf tactics -/

/-- A leaf `SealKept a u` where an equation `f m … = some (… u …)` produced `u`. -/
macro "seal_eq" t:term : tactic =>
  `(tactic| with_reducible refine SealKept.trans' ?_ ($t (by with_reducible assumption)))

/-- Close a field equation `u.f = k.f` by unfolding `u`. -/
macro "fields_eq" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | with_reducible rfl
  | split
  | hunfold_lhs))

/-- Close `OpenOk base t` by walking the table expression `t`. -/
macro "open_ok" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | with_reducible exact OpenOk.refl _
  | (with_reducible refine OpenOk.insert ?_ (fun _ h => by cases h))
  | (with_reducible refine OpenOk.mapEpolls ?_ _)
  | split
  | hunfold))

/-- The relation-specific closers for `SealKept k u`. -/
macro "seal_base" : tactic => `(tactic| first
  | with_reducible exact SealKept.refl _
  | seal_eq SealKept.copyToUser
  | seal_eq SealKept.copyFilePage_eq
  | with_reducible exact SealKept.copyFilePage _ _ _
  | with_reducible exact SealKept.copyFilePages _ _ _ _
  | with_reducible exact SealKept.failedStore _ _ _
  | with_reducible exact seal_writeFile _ _ _ _
  | with_reducible exact seal_syncFile _ _
  | with_reducible exact SealKept.removeFilePrivileges _ _ _
  | with_reducible exact SealKept.notifyTty _ _ _
  | (with_reducible refine SealKept.setOffsetFrom ?_ (by first | exact Files.DescriptorContext.openFilePresent _ | assumption) _))

/-- Close `SealKept k u` for an update `u` written out as a structure. -/
macro "seal_same" : tactic =>
  `(tactic| (refine SealKept.of_open ?_ ?_ ?_ ?_ ?_ ?_ <;> first | (open_ok; done) | (fields_eq; done)))

/-- Close `SealKept k u` by unfolding the update. -/
macro "seal_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | seal_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; seal_base)
  | owalk
  | split
  | ktrans
  | hunfold
  | seal_same
  | eq_route))

open Lean Elab Tactic in
/-- Fails unless the goal is a `SealKept` leaf. -/
elab "seal_goal" : tactic => do
  let t ← Meta.whnfR (← instantiateMVars (← getMainTarget))
  unless t.isAppOf ``SealKept do throwError "seal_goal: not a SealKept leaf"

macro_rules | `(tactic| hwalk_leaf) => `(tactic| (seal_goal; seal_leaf; done))

end ProvableZdr.Gate.Proof.Quiet.Handlers
