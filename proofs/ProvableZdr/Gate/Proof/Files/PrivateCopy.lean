import ProvableZdr.Gate.Proof.PrivateWrites
import LinuxUserProofs.VM.UserCopy

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser LinuxUserProofs

/-- Writable mappings of address space 0 are anonymous and cannot name a protected
physical page. The protected set can stay fixed while inode 7 grows. -/
structure PrivatePages (protectedPage : BackingStore.PageId → Prop) (k : KernelData) : Prop where
  anonymous : ∀ sp, k.space? ⟨0⟩ = some sp → ∀ a m, sp.mappingAt? a = some m →
    m.permissions.write = true → m.kind = .privateAnonymous
  disjoint : ∀ sp, k.space? ⟨0⟩ = some sp → ∀ a m page, sp.mappingAt? a = some m →
    m.permissions.write = true → m.backing = some page → ¬ protectedPage page

theorem PrivatePages.of_files {k : KernelData} (priv : Control.PrivateWrites k) :
    PrivatePages (· ∈ k.fileSystem.pages) k := ⟨priv.anonymous,priv.disjoint⟩

/-- PID 1 has no writable private file mapping. A kernel copy therefore never
replaces a page in its page table, even when the copy encounters a read-only page. -/
private theorem copy_pages_self {k protectedPage} (priv : PrivatePages protectedPage k) {sp : AddressSpace}
    (vm : k.space? ⟨0⟩ = some sp) (a n : Nat) : k.copyFilePages ⟨0⟩ a n = k := by
  unfold KernelData.copyFilePages
  split <;> try rfl
  generalize BackingStore.pagesSpanned a n = fuel
  generalize a / KernelData.pageSize = first
  induction fuel generalizing first with
  | zero => rfl
  | succ fuel ih =>
    simp only [KernelData.copyFilePages.go,vm,Option.bind_some]
    split <;> try rfl
    split <;> try rfl
    rename_i m found
    cases allowed : m.kernelAllows .write with
    | false => rfl
    | true =>
      have write : m.permissions.write = true := by
        have h : m.permissions.write = true ∧ m.present = true := by simpa only [AddressSpace.Mapping.kernelAllows,AddressSpace.Permissions.allows,Bool.and_eq_true] using allowed
        exact h.1
      have lookup : sp.mappingAt? (first * BackingStore.pageSize) = some m := by
        simpa [AddressSpace.mappingAt?,BackingStore.pageSize] using found
      have anon := priv.anonymous sp vm _ m lookup write
      have no := VM.copyFilePage_none vm (page := first) (fun m' pos => by
        cases Option.some.inj (found.symm.trans pos)
        simp [AddressSpace.Mapping.showsFile,anon])
      simpa only [Bool.not_true,Bool.false_eq_true,ite_false,no,Option.getD_none] using ih (first+1)

private theorem writable_of_prefix (sp : AddressSpace) (b : BackingStore) (a n pos : Nat)
    (full : sp.accessiblePrefix b .write a n = n) (inRange : a ≤ pos ∧ pos < a+n) :
    ∃ m, sp.mappingAt? pos = some m ∧ m.permissions.write = true := by
  have visit (fuel front : Nat) (before : front ≤ pos)
      (reached : pos < AddressSpace.accessiblePrefix.go sp b .write a n front fuel) :
      ∃ m, sp.mappingAt? pos = some m ∧ m.permissions.write = true := by
    induction fuel generalizing front with
    | zero => change pos < front at reached; omega
    | succ fuel ih =>
      simp only [AddressSpace.accessiblePrefix.go] at reached
      split at reached <;> try omega
      rename_i m found
      split at reached <;> try omega
      rename_i available
      have write : m.permissions.write = true := by
        simp only [AddressSpace.Mapping.kernelAllows,AddressSpace.Permissions.allows,Bool.and_eq_true] at available
        exact available.1.1
      by_cases past : min (a+n) ((front / BackingStore.pageSize + 1) * BackingStore.pageSize) ≤ pos
      · exact ih _ past reached
      · have same : pos / BackingStore.pageSize = front / BackingStore.pageSize := by
          simp only [BackingStore.pageSize] at past ⊢; omega
        exact ⟨m,by simpa only [AddressSpace.mappingAt?,same] using found,write⟩
  unfold AddressSpace.accessiblePrefix at full
  split at full <;> try omega
  exact visit (BackingStore.pagesSpanned a n) a inRange.1 (by omega)

/-- All protected bytes survive a successful copy into the gate's address
space, including copies that cross a page boundary. -/
theorem private_copy_memory {k u : KernelData} {protectedPage} (priv : PrivatePages protectedPage k)
    {t : Task} (task : k.currentTask? = some t) (space : t.space = ⟨0⟩)
    {a bytes} (copied : k.copyToUser a bytes = some u) :
    u = {k with backing := u.backing} ∧ u.backing.nextPage = k.backing.nextPage ∧ ∀ p, protectedPage p → ∀ off < BackingStore.pageSize,
      u.backing.read p off = k.backing.read p off := by
  cases vm : k.space? ⟨0⟩ with
  | none =>
    have untouched : k.copyFilePages ⟨0⟩ a bytes.length = k := by
      unfold KernelData.copyFilePages; split <;> try rfl
      cases BackingStore.pagesSpanned a bytes.length <;>
        simp [KernelData.copyFilePages.go,vm]
    simp [KernelData.copyToUser,task,space,untouched,KernelData.currentSpace?,vm] at copied
  | some sp =>
    have keep := copy_pages_self priv vm a bytes.length
    simp only [KernelData.copyToUser,task,Option.bind_eq_bind,Option.bind_some] at copied
    rw [space,keep] at copied
    have cur : k.currentSpace? = some sp := by simp [KernelData.currentSpace?,task,space,vm]
    simp only [cur,Option.bind_some] at copied
    cases written : sp.writeBytes k.backing a bytes with
    | none => simp [written] at copied
    | some b =>
      simp [written] at copied
      subst u
      refine ⟨rfl,VM.writeBytes_nextPage written,?_⟩
      intro p member off limit
      unfold AddressSpace.writeBytes at written
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at written
      obtain ⟨_,checked,rfl⟩ := written
      have ok : (sp.accessiblePrefix k.backing .write a bytes.length == bytes.length &&
          !sp.showsFileIn a bytes.length) = true := by
        by_cases yes : (sp.accessiblePrefix k.backing .write a bytes.length == bytes.length && !sp.showsFileIn a bytes.length) = true
        · exact yes
        · simp [guard,yes] at checked
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      have full := ok.1
      change (bytes.zipIdx.foldl (fun b pair => sp.writeByte b (a + pair.2) pair.1) k.backing).read p off = _
      apply List.foldlRecOn (motive := fun b : BackingStore => b.read p off = k.backing.read p off)
        bytes.zipIdx (fun b pair => sp.writeByte b (a + pair.2) pair.1) rfl
      rintro prev eq ⟨byte,i⟩ mem
      have below : i < bytes.length := (List.mem_zipIdx' mem).1
      obtain ⟨m,atByte,write⟩ := writable_of_prefix sp k.backing a bytes.length (a+i) full ⟨by omega,by omega⟩
      cases bp : m.backing with
      | none => simpa [AddressSpace.writeByte,AddressSpace.resolve,atByte,bp] using eq
      | some page =>
        have distinct : page ≠ p := fun h => priv.disjoint sp vm _ m page atByte write bp (h ▸ member)
        simpa [AddressSpace.writeByte,AddressSpace.resolve,atByte,bp,Memory.read_write _ _ _ _ _ _
          (Nat.mod_lt _ (by decide)) limit,distinct] using eq

theorem private_copy_on_pages {k u : KernelData} {protectedPage} (priv : PrivatePages protectedPage k)
    {t : Task} (task : k.currentTask? = some t) (space : t.space = ⟨0⟩)
    {a bytes} (copied : k.copyToUser a bytes = some u) :
    u = {k with backing := u.backing} ∧ ∀ p, protectedPage p → ∀ off < BackingStore.pageSize,
      u.backing.read p off = k.backing.read p off := by
  obtain ⟨tables,_,bytes⟩ := private_copy_memory priv task space copied
  exact ⟨tables,bytes⟩

theorem private_copy_files {k u : KernelData} (priv : Control.PrivateWrites k)
    {t : Task} (task : k.currentTask? = some t) (space : t.space = ⟨0⟩)
    {a bytes} (copied : k.copyToUser a bytes = some u) :
    u = {k with backing := u.backing} ∧ ∀ p ∈ k.fileSystem.pages, ∀ off < BackingStore.pageSize,
      u.backing.read p off = k.backing.read p off :=
  private_copy_on_pages (.of_files priv) task space copied

end ProvableZdr.Gate.Proof.Files
