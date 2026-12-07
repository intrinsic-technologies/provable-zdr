import ProvableZdr.Gate.Proof.Files.CreateEffect

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

def BoundedIds (n : Nat) (s : Std.HashSet FileId) : Prop := ∀ id ∈ s, id < n

private theorem ins {s id n} (bound : BoundedIds n s) (small : id < n) :
    BoundedIds n (s.insert id) := by
  intro k mem
  rcases Std.HashSet.mem_insert.mp mem with eq | was
  · simpa [beq_iff_eq.mp eq] using small
  · exact bound k was

private theorem opt {s n} {id : Option FileId} (bound : BoundedIds n s)
    (small : ∀ i, id = some i → i < n) : BoundedIds n (id.elim s s.insert) := by
  cases id with
  | none => exact bound
  | some i => exact ins bound (small i rfl)

private theorem foldBound {α β : Type} {cmp : α → α → Ordering}
    (t : Std.TreeMap α β cmp) {acc : Std.HashSet FileId} {n} {f : Std.HashSet FileId → α → β → Std.HashSet FileId}
    (base : BoundedIds n acc) (each : ∀ kv ∈ t.toList, ∀ s, BoundedIds n s → BoundedIds n (f s kv.1 kv.2)) :
    BoundedIds n (t.foldl f acc) := by
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn _ _ base
  exact fun s bound kv member => each kv member s bound

private theorem keysFold {α : Type} (t : Std.TreeMap Nat α compare) {acc n}
    (base : BoundedIds n acc) (small : ∀ k ∈ t.keys, k < n) :
    BoundedIds n (t.foldl (fun s k _ => s.insert k) acc) := by
  apply foldBound t base
  intro kv member s h
  apply ins h
  apply small
  rw [← Std.TreeMap.map_fst_toList_eq_keys]
  exact List.mem_map.mpr ⟨kv,member,rfl⟩

/-- Every source the kernel allocator scans in the persistent filesystem. -/
structure BoundedTree (n : Nat) (fs : FileSystem) : Prop where
  contents : ∀ k ∈ fs.contents.keys, k < n
  metaKeys : ∀ k ∈ fs.metadata.keys, k < n
  dirs : ∀ kv ∈ fs.directories.toList, kv.1 < n ∧ kv.2.parent < n ∧
    ∀ p ∈ kv.2.entries.toList, ∀ id, p.2 = .known id → id < n

theorem BoundedTree.ids {fs n} (tree : BoundedTree n fs) : BoundedIds n fs.fileIdsInUse := by
  unfold FileSystem.fileIdsInUse
  apply keysFold _ _ tree.contents
  apply keysFold _ _ tree.metaKeys
  apply foldBound _ (by simp [BoundedIds])
  intro kv mem s base
  obtain ⟨key,parent,entries⟩ := tree.dirs kv mem
  apply foldBound _ (ins (ins base key) parent)
  intro p member s prior
  cases eq : p.2 with
  | known id => exact ins prior (entries p member id eq)
  | unknown => exact prior
  | absent => exact prior

private theorem listBound {s : Std.HashSet FileId} {n : Nat} (bound : BoundedIds n s) :
    ∀ {ids : List FileId}, (∀ id ∈ ids, id < n) → BoundedIds n (ids.foldl (·.insert ·) s) := by
  intro ids small
  induction ids generalizing s with
  | nil => exact bound
  | cons id rest ih =>
    exact ih (ins bound (small id List.mem_cons_self)) fun i hi => small i (List.mem_cons_of_mem _ hi)

/-- The allocator also scans file references outside the filesystem. These are
the values in the tables, including entries whose task is currently parked. On lean-x86
`KernelData.fileIdsInUse` scans no socket or socket binding (main has no AF_UNIX
pathname sockets), scans each space's ELF interpreter, and scans every file a pending exec
pins (`PendingExec.files`); the fields follow it. -/
structure BoundedReferences (n : Nat) (k : KernelData) : Prop where
  tree : BoundedTree n k.fileSystem
  cwd : ∀ p ∈ k.fsContexts.toList, p.2.currentDirectory < n
  opened : ∀ p ∈ k.openFiles.openFiles.toList,
    (match p.2.target with
    | .file id => id < n
    | .driver d => ∀ id, d.node? = some id → id < n
    | _ => True)
  spaces : ∀ p ∈ k.spaces.toList, (∀ id, p.2.executable = some id → id < n) ∧
    (∀ id, p.2.interpreter = some id → id < n) ∧
    ∀ r ∈ p.2.regions.toList,
      (match r.2.kind with | .privateFile f | .sharedFile f _ => f.file < n | _ => True)
  execs : ∀ p ∈ k.pendingExecs.toList, ∀ id ∈ p.2.files, id < n

theorem BoundedReferences.ids {k n} (refs : BoundedReferences n k) : BoundedIds n k.fileIdsInUse := by
  unfold KernelData.fileIdsInUse
  apply foldBound
  · apply foldBound
    · apply foldBound
      · apply foldBound _ refs.tree.ids
        intro kv mem s prior
        exact ins prior (refs.cwd kv mem)
      · intro kv mem s prior
        have small := refs.opened kv mem
        cases eq : kv.2.target <;> simp only [eq] at small ⊢ <;>
          first | exact prior | exact ins prior small | exact opt prior small
    · intro kv mem s prior
      obtain ⟨exe,interp,regions⟩ := refs.spaces kv mem
      apply foldBound _ (opt (opt prior exe) interp)
      intro r member s prior
      have small := regions r member
      cases eq : r.2.kind <;> simp only [eq] at small ⊢ <;> first | exact prior | exact ins prior small
  · intro kv mem s prior
    exact listBound prior (refs.execs kv mem)

theorem BoundedReferences.fresh {k} (refs : BoundedReferences k.fileSystem.nextFile k) :
    k.freshFile = k.fileSystem.nextFile := by
  apply fresh_at_cursor
  cases h : k.fileIdInUse k.fileSystem.nextFile with
  | false => rfl
  | true => exact (Nat.lt_irrefl _ (refs.ids _ h)).elim

end ProvableZdr.Gate.Proof.Files
