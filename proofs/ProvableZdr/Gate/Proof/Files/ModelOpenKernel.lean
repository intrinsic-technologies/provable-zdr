import ProvableZdr.Gate.Proof.Files.ModelWriteKernel
import ProvableZdr.Gate.Proof.Files.WeightsBirth
import ProvableZdr.Gate.Proof.Files.OpenExecution
import ProvableZdr.Gate.Proof.Files.Dispatch

/-! # The kernel effect of an exclusive create while the model inode holds data

An `open(2)` with `O_WRONLY|O_CREAT|O_EXCL|O_CLOEXEC` never opens or truncates
an existing inode. It can only create a regular inode at the kernel's fresh
identity. That identity is not 7 once inode 7 has a contents row, because the
allocator skips every identity the kernel names. -/

namespace ProvableZdr.Gate.Proof.Files.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ModelWrite (Grown)

/-- Membership in an identity set, as a predicate of the set. -/
private def Has (x : FileId) (s : Std.HashSet FileId) : Prop := x ∈ s

private theorem Has.ins {x y : FileId} {s : Std.HashSet FileId} (h : Has x s) : Has x (s.insert y) :=
  Std.HashSet.mem_insert.mpr (.inr h)

private theorem Has.opt {x : FileId} {s : Std.HashSet FileId} (h : Has x s) (o : Option FileId) :
    Has x (o.elim s s.insert) := by
  cases o with
  | none => exact h
  | some _ => exact h.ins

/-- A fold that only inserts keeps every member. -/
private theorem foldKeeps {α β : Type} {cmp : α → α → Ordering} (t : Std.TreeMap α β cmp) {x : FileId}
    {acc : Std.HashSet FileId} {f : Std.HashSet FileId → α → β → Std.HashSet FileId}
    (base : Has x acc) (each : ∀ s a b, Has x s → Has x (f s a b)) : Has x (t.foldl f acc) := by
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn _ _ base
  exact fun s kept kv _ => each s kv.1 kv.2 kept

private theorem listHits {β : Type} {x : FileId} (l : List (FileId × β)) {acc : Std.HashSet FileId}
    (present : Has x acc ∨ ∃ kv ∈ l, kv.1 = x) : Has x (l.foldl (fun s kv => s.insert kv.1) acc) := by
  induction l generalizing acc with
  | nil =>
    rcases present with kept | ⟨_,member,_⟩
    · exact kept
    · cases member
  | cons head tail ih =>
    rw [List.foldl_cons]
    refine ih (present.elim (fun kept => .inl kept.ins) ?_)
    rintro ⟨kv,member,rfl⟩
    rcases List.mem_cons.mp member with rfl | later
    · exact .inl Std.HashSet.mem_insert_self
    · exact .inr ⟨kv,later,rfl⟩

/-- A fold that inserts each listed identity keeps every member. -/
private theorem listKeeps {x : FileId} {s : Std.HashSet FileId} (h : Has x s) (ids : List FileId) :
    Has x (ids.foldl (·.insert ·) s) := by
  induction ids generalizing s with
  | nil => exact h
  | cons _ rest ih => exact ih h.ins

/-- A fold that inserts every key collects each key of the table. -/
private theorem keyHits {β : Type} (t : Std.TreeMap FileId β compare) {x : FileId} {acc : Std.HashSet FileId}
    (present : (t.get? x).isSome = true) : Has x (t.foldl (fun s key _ => s.insert key) acc) := by
  obtain ⟨value,found⟩ := Option.isSome_iff_exists.mp present
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact listHits _ (.inr ⟨(x,value),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,rfl⟩)

private theorem tree_contents_used {fs : FileSystem} {id : FileId}
    (present : (fs.contents.get? id).isSome = true) : Has id fs.fileIdsInUse := by
  unfold FileSystem.fileIdsInUse
  exact keyHits _ present

/-- The allocator's scan set names every inode that has a contents row. -/
theorem contents_used {k : KernelData} {id : FileId}
    (present : (k.fileSystem.contents.get? id).isSome = true) : id ∈ k.fileIdsInUse := by
  show Has id k.fileIdsInUse
  unfold KernelData.fileIdsInUse
  refine foldKeeps _ (foldKeeps _ (foldKeeps _ (foldKeeps _
    (tree_contents_used present) ?cwd) ?opened) ?spaces) ?execs
  case cwd => exact fun _ _ _ h => h.ins
  case opened =>
    intro s _ opened h
    split <;> first | exact h | exact h.ins | exact h.opt _
  case spaces =>
    intro s _ space h
    refine foldKeeps _ ((h.opt _).opt _) ?_
    intro s _ region h
    split <;> first | exact h | exact h.ins
  case execs => exact fun _ _ _ h => listKeeps h _

/-- A new inode never takes the identity of one that has a contents row. -/
theorem fresh_not_present {k : KernelData} {id : FileId}
    (present : (k.fileSystem.contents.get? id).isSome = true) : k.freshFile ≠ id := by
  intro same
  apply fresh_file_unused k
  rw [same]
  exact contents_used present

/-- Creating an inode leaves every other contents row alone. -/
theorem createRegular_other (fs : FileSystem) (parent : FileId) (name : List UInt8) (md : FileMetadata)
    {file id : FileId} (ne : file ≠ id) :
    (fs.createRegular parent name md file).contents.get? id = fs.contents.get? id := by
  change (fs.contents.insert file (.known 0 {}))[id]? = fs.contents[id]?
  rw [Std.TreeMap.getElem?_insert]
  split
  · rename_i same
    exact (ne (Nat.compare_eq_eq.mp same)).elim
  · rfl

/-- Every admitted outcome of an exclusive create keeps the page store, and
either keeps the file tree or adds one regular inode at the fresh identity. -/
theorem exclusive_storage {k : KernelData} {rs : Open.Resources} {raw : RawArguments}
    (flags : raw.arg2 = 0x800c1)
    (choice : Open.Choice k rs (Open.Arguments.decode raw).toRequest) :
    (Open.effect k rs _ choice).kernel.backing = k.backing ∧
      ((Open.effect k rs _ choice).kernel.fileSystem = k.fileSystem ∨
        ∃ parent name md, (Open.effect k rs _ choice).kernel.fileSystem =
          k.fileSystem.createRegular parent name md k.freshFile) := by
  have pathOnly : (Open.Arguments.decode raw).toRequest.pathOnly = false := by
    simp only [Open.Arguments.decode, flags, Open.Arguments.toRequest, Open.Request.build,
      Open.Request.pathOnly]; decide
  have creates : (Open.Arguments.decode raw).toRequest.creates = true := by
    simp only [Open.Arguments.decode, flags, Open.Arguments.toRequest, Open.Request.build,
      Open.Request.creates]; decide
  have exclusive : (Open.Arguments.decode raw).toRequest.exclusive = true := by
    simp only [Open.Arguments.decode, flags, Open.Arguments.toRequest, Open.Request.build,
      Open.Request.exclusive]; decide
  have never {path : List UInt8} {file : FileId} {md : FileMetadata}
      (target : Open.lookup k rs (Open.Arguments.decode raw).toRequest path = .existing file md) : False := by
    unfold Open.lookup at target
    simp only [pathOnly, creates, exclusive, Bool.false_eq_true, Bool.and_self, ↓reduceIte] at target
    repeat first | contradiction | split at target
  cases choice with
  | openedExisting reserve path copied file md target after opened kernel opening => exact (never target).elim
  | created => exact ⟨rfl,.inr ⟨_,_,_,rfl⟩⟩
  | failed err failure =>
    cases failure with
    | createdAfterLookup => exact ⟨rfl,.inr ⟨_,_,_,rfl⟩⟩
    | truncation reservation path copied file md target => exact (never target).elim
    | _ => exact ⟨rfl,.inl rfl⟩

/-- The open handler under its stack-growth retries: the committed choice was
made in a state grown from the entry state. -/
private theorem retry (request : Open.Request) {k : KernelData} {ctx last : Context} {v}
    (grown : Grown request.execute k ctx.kernel)
    (ran : (growingStacks request.execute).run ctx = .ok (v,last)) :
    ∃ (k' : KernelData) (rs : Open.Resources) (choice : Open.Choice k' rs request),
      Grown request.execute k k' ∧ last.kernel = (Open.effect k' rs request choice).kernel ∧
      v = (Open.effect k' rs request choice).value := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at grown ran
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · rename_i sid start count rest failed
      dsimp only at ran
      split at ran
      · rename_i stack mapped
        exact ih _ (grown.grow ⟨_,rfl,failed⟩ mapped) _ ran
      · contradiction
    · rename_i value next ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      obtain ⟨rs,choice,_,effect,returned⟩ := open_run_effect ok
      exact ⟨_,rs,choice,grown,effect,returned⟩
    · contradiction

/-- An accepted exclusive create leaves inode 7's contents row and every page
allocated at entry as they were, once inode 7 has a contents row. -/
theorem model_open_dispatch {k : KernelData} {raw : RawArguments} {answers cpu r}
    (flags : raw.arg2 = 0x800c1) (present : (k.fileSystem.contents.get? 7).isSome = true)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    r.kernel.fileSystem.contents.get? 7 = k.fileSystem.contents.get? 7 ∧
      ∀ p, p < k.backing.nextPage → ∀ off, off < BackingStore.pageSize →
        r.kernel.backing.read p off = k.backing.read p off := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨_,_,_,_,handler,_,sweep,endState⟩ := dispatch_return which ran
  obtain ⟨k',rs,choice,grown,effect,_⟩ := retry _ .same handler
  obtain ⟨tree,_,bytes⟩ := grown.frame
  obtain ⟨_,sweepTree,sweepBacking⟩ := driver_frame sweep
  obtain ⟨backing,storage⟩ := exclusive_storage flags choice
  have here : (k'.fileSystem.contents.get? 7).isSome = true := by rw [tree]; exact present
  refine ⟨?_,?_⟩
  · rw [endState, sweepTree, effect]
    rcases storage with same | ⟨parent,name,md,created⟩
    · rw [same, tree]
    · rw [created, createRegular_other _ _ _ _ (fresh_not_present here), tree]
  · intro p allocated off inPage
    rw [endState, sweepBacking, effect, backing]
    exact bytes p allocated off inPage

end ProvableZdr.Gate.Proof.Files.ModelOpen
