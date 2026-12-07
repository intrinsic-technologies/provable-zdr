import ProvableZdr.Gate.Proof.Sub.ChildExecPath.FileMemory

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentFileMemory
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Frame a native filesystem update before it synchronizes VMAs. -/
theorem storage {k u : KernelData} (tasks : u.tasks = k.tasks) (spaces : u.spaces = k.spaces)
    (cursor : k.backing.nextPage ≤ u.backing.nextPage)
    (files : ∀ pb ∈ u.fileSystem.pages, pb ∈ k.fileSystem.pages ∨ (k.backing.nextPage ≤ pb ∧ pb < u.backing.nextPage))
    (reads : ∀ pb, ChildPage k pb → ∀ off < BackingStore.pageSize, u.backing.read pb off = k.backing.read pb off) :
    ParentFileMemory k u := by
  have V : u.space? = k.space? := funext (fun id => by simp only [KernelData.space?,spaces])
  refine ⟨PageStep.of_frame ⟨cursor,fun i t row => ⟨t,by simpa only [KernelData.task?,tasks] using row,rfl⟩,files,
    fun id sp vm q _ raw => .inl ⟨sp,q,by simpa only [V] using vm,raw⟩,?_⟩,fun _ _ sp vm _ => by simpa only [V] using vm,reads⟩
  rintro a pb ⟨sp,m,vm,hit,back,sel⟩
  exact .inl ⟨a,sp,m,by simpa only [V] using vm,hit,back,sel⟩

private abbrev keepPages_mem {pages : Std.TreeMap Nat BackingStore.PageId compare} {count idx p}
    (h : ((privconst% LinuxUser.FileSystem.Operations LinuxUser.keepPages) pages count).get? idx = some p) :=
  (privconst% ProvableZdr.Gate.Proof.Machine.PrefixCore ProvableZdr.Gate.Proof.BssStep.keepPages_mem) h

/-- Shrinking a regular file may zero the retained file page's tail. All
private child pages lie outside that page. Adapted from the cache arithmetic
in `BssStep.truncateFileContents_step`. -/
theorem truncateContents (k : KernelData) (alloc : PageAlloc k) (file : FileId) (size : Nat) :
    ParentFileMemory k (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  cases hc : k.fileSystem.contents.get? file with
  | none => exact .refl _
  | some contents =>
    dsimp only
    let mid : KernelData :=
      { k with
        backing := (contents.truncate k.backing size).1
        fileSystem := k.fileSystem.setContents file (contents.truncate k.backing size).2 }
    have first : ParentFileMemory k mid := by
      have hsub : ∀ p ∈ mid.fileSystem.pages, p ∈ k.fileSystem.pages := by
        intro p mem
        rw [fs_page] at mem
        obtain ⟨id, c, hgot, hp⟩ := mem
        simp only [mid, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert] at hgot
        split at hgot
        · cases hgot
          cases contents with
          | unknown _ =>
            dsimp only [FileContents.truncate] at hp
            split at hp <;> simp [FileContents.pages] at hp
          | known oldSize pages =>
            dsimp only [FileContents.truncate] at hp
            split at hp
            · exact fs_page.mpr ⟨file, .known oldSize pages, hc, hp⟩
            · dsimp only at hp
              rw [content_page] at hp
              obtain ⟨idx, hidx⟩ := hp
              exact fs_page.mpr ⟨file, .known oldSize pages, hc,
                content_page.mpr ⟨idx, keepPages_mem hidx⟩⟩
        · exact fs_page.mpr ⟨id, c, by simpa [Std.TreeMap.get?_eq_getElem?] using hgot, hp⟩
      have hnext : mid.backing.nextPage = k.backing.nextPage := by
        cases contents with
        | unknown _ => simp [mid, FileContents.truncate]; split <;> rfl
        | known oldSize pages =>
          simp only [mid, FileContents.truncate]
          split
          · rfl
          · dsimp only
            split
            · rfl
            · split
              · rfl
              · rename_i pg _
                suffices ∀ (l : List Nat) (b : BackingStore),
                    (l.foldl (fun b o => b.write pg (size % BackingStore.pageSize + o) 0) b).nextPage = b.nextPage from
                  this _ k.backing
                intro l
                induction l with
                | nil => intro _; rfl
                | cons _ _ ih => intro b; rw [List.foldl_cons, ih]; rfl
      have hread : ∀ pb, ChildPage k pb → ∀ off < BackingStore.pageSize,
          mid.backing.read pb off = k.backing.read pb off := by
        intro pb prot off hoff
        cases contents with
        | unknown _ => simp [mid, FileContents.truncate]; split <;> rfl
        | known oldSize pages =>
          simp only [mid, FileContents.truncate]
          split
          · rfl
          · dsimp only
            split
            · rfl
            · split
              · rfl
              · rename_i pg hpg
                have hne : pg ≠ pb := by
                  intro eq; subst eq
                  exact prot.files (fs_page.mpr ⟨file, .known oldSize pages, hc,
                    content_page.mpr ⟨size / BackingStore.pageSize, keepPages_mem hpg⟩⟩)
                suffices ∀ (l : List Nat),
                    (∀ o ∈ l, size % BackingStore.pageSize + o < BackingStore.pageSize) →
                    ∀ (b : BackingStore),
                    (l.foldl (fun b o => b.write pg (size % BackingStore.pageSize + o) 0) b).read pb off =
                      b.read pb off from
                  this _ (fun o ho => by
                    rw [List.mem_range] at ho
                    have := Nat.mod_lt size (show 0 < BackingStore.pageSize by decide)
                    omega) k.backing
                intro l hl
                induction l with
                | nil => intro _; rfl
                | cons o rest ih =>
                  intro b
                  rw [List.foldl_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
                  have hlt := hl o List.mem_cons_self
                  simpa [hne] using LinuxUserProofs.Memory.read_write b pg
                    (size % BackingStore.pageSize + o) pb off 0 hlt hoff
      exact storage rfl rfl (Nat.le_of_eq hnext.symm) (fun p mem => .inl (hsub p mem)) hread
    exact first.trans (sync mid (alloc.step (first.pages alloc)) file) alloc

/-- Native writes reuse a file page or allocate above the old backing cursor.
The byte and allocation cases follow `BssStep.writeFile_step`. -/
theorem writeFile (k : KernelData) (alloc : PageAlloc k) (file : FileId) (pos : Nat) (bytes : List UInt8) :
    ParentFileMemory k (k.writeFile file pos bytes) := by
  unfold KernelData.writeFile
  split
  · exact .refl _
  · cases hc : k.fileSystem.contents.get? file with
    | none => exact .refl _
    | some contents =>
      cases contents with
      | unknown size =>
        dsimp only
        let newCont : FileContents := .unknown (size.map (max · (pos + bytes.length)))
        let mid : KernelData := { k with fileSystem := k.fileSystem.setContents file newCont }
        have hsub : ∀ p ∈ mid.fileSystem.pages, p ∈ k.fileSystem.pages := by
          intro p mem
          rw [fs_page] at mem
          obtain ⟨id, c, hgot, hp⟩ := mem
          simp only [mid, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_insert] at hgot
          split at hgot
          · cases hgot; simp [newCont, FileContents.pages] at hp
          · exact fs_page.mpr ⟨id, c, by simpa [Std.TreeMap.get?_eq_getElem?] using hgot, hp⟩
        exact storage rfl rfl (Nat.le_refl _) (fun p mem => .inl (hsub p mem)) (fun _ _ _ _ => rfl)
      | known size pages =>
        dsimp only
        let stepFn : BackingStore × Std.TreeMap Nat BackingStore.PageId compare →
            UInt8 × Nat → BackingStore × Std.TreeMap Nat BackingStore.PageId compare :=
          fun (backing, pgs) (byte, offset) =>
            let location := pos + offset
            let index := location / BackingStore.pageSize
            let pageOffset := location % BackingStore.pageSize
            match pgs.get? index with
            | some page => (backing.write page pageOffset byte, pgs)
            | none =>
              let (page, backing) := backing.allocate 1
              let backing := (backing.clearPages page 1).write page pageOffset byte
              (backing, pgs.insert index page)
        let Inv (st : BackingStore × Std.TreeMap Nat BackingStore.PageId compare) : Prop :=
          k.backing.nextPage ≤ st.1.nextPage ∧
          (∀ pb, ChildPage k pb → ∀ off < BackingStore.pageSize, st.1.read pb off = k.backing.read pb off) ∧
          (∀ idx p, st.2.get? idx = some p →
            p ∈ k.fileSystem.pages ∨ (k.backing.nextPage ≤ p ∧ p < st.1.nextPage))
        have hInv0 : Inv (k.backing, pages) :=
          ⟨Nat.le_refl _, fun _ _ _ _ => rfl, fun idx p hp =>
            .inl (fs_page.mpr ⟨file, .known size pages, hc, content_page.mpr ⟨idx, hp⟩⟩)⟩
        have hInvStep : ∀ st item, Inv st → Inv (stepFn st item) := by
          rintro ⟨b, pgs⟩ ⟨byte, offset⟩ ⟨hle, hread, hpgs⟩
          dsimp only [stepFn]
          have hmod : (pos + offset) % BackingStore.pageSize < BackingStore.pageSize :=
            Nat.mod_lt _ (by decide)
          cases hgot : pgs.get? ((pos + offset) / BackingStore.pageSize) with
          | some pg =>
            refine ⟨hle, ?_, hpgs⟩
            intro pb prot off hoff
            have hne : pg ≠ pb := by
              intro eq; subst eq
              rcases hpgs _ _ hgot with mem | ⟨ge, _⟩
              · exact prot.files mem
              · exact Nat.not_le_of_lt prot.allocated ge
            have hw := LinuxUserProofs.Memory.read_write b pg
              ((pos + offset) % BackingStore.pageSize) pb off byte hmod hoff
            simpa [hne] using hw.trans (by simp [hne]; exact hread pb prot off hoff)
          | none =>
            refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
            · intro pb prot off hoff
              have hlt : pb < b.nextPage := Nat.lt_of_lt_of_le prot.allocated hle
              have hne : b.nextPage ≠ pb := Nat.ne_of_gt hlt
              have hw := LinuxUserProofs.Memory.read_write
                ((b.allocate 1).2.clearPages b.nextPage 1) b.nextPage
                ((pos + offset) % BackingStore.pageSize) pb off byte hmod hoff
              have hw' : (((b.allocate 1).2.clearPages b.nextPage 1).write b.nextPage
                  ((pos + offset) % BackingStore.pageSize) byte).read pb off =
                  ((b.allocate 1).2.clearPages b.nextPage 1).read pb off := by
                simpa [hne] using hw
              have hclr := VM.read_clearPages_outside (b.allocate 1).2 b.nextPage 1 pb off hoff (by omega)
              exact hw'.trans (hclr.trans (hread pb prot off hoff))
            · intro idx p hp
              simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hp
              split at hp
              · cases hp
                exact .inr ⟨hle, Nat.lt_succ_self _⟩
              · rcases hpgs idx p (by simpa [Std.TreeMap.get?_eq_getElem?] using hp) with mem | ⟨lo, hi⟩
                · exact .inl mem
                · exact .inr ⟨lo, Nat.lt_succ_of_lt hi⟩
        have hres : Inv (bytes.zipIdx.foldl stepFn (k.backing, pages)) :=
          List.foldlRecOn _ _ hInv0 (fun st h item _ => hInvStep st item h)
        let res := bytes.zipIdx.foldl stepFn (k.backing, pages)
        let mid : KernelData := { k with
          backing := res.1
          fileSystem := k.fileSystem.setContents file (.known (max size (pos + bytes.length)) res.2) }
        have first : ParentFileMemory k mid := by
          refine storage rfl rfl hres.1 ?_ hres.2.1
          intro p mem
          rw [fs_page] at mem
          obtain ⟨id, c, hgot, hp⟩ := mem
          simp only [mid, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_insert] at hgot
          split at hgot
          · cases hgot
            rw [content_page] at hp
            obtain ⟨idx, hidx⟩ := hp
            exact hres.2.2 idx p hidx
          · exact .inl (fs_page.mpr ⟨id, c, by simpa [Std.TreeMap.get?_eq_getElem?] using hgot, hp⟩)
        exact first.trans (sync mid (alloc.step (first.pages alloc)) file) alloc

theorem truncateFile (k : KernelData) (alloc : PageAlloc k) (file : FileId) (size : Nat) (cred : Credentials) :
    ParentFileMemory k (k.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  cases k.fileSystem.contents.get? file with
  | none => exact .refl _
  | some _ =>
    dsimp only
    exact (truncateContents k alloc file size).trans
      (storage rfl rfl (Nat.le_refl _) (fun _ h => .inl h) (fun _ _ _ _ => rfl)) alloc

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentFileMemory
