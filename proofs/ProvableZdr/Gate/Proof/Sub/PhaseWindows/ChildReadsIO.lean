import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIODispatch
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.FileWrites
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerReply

/-! # A child's `read`, `write`, `readv` and `writev` keep PID 1's readable bytes

Why a page walk instead of reusing rows and frames: the catalog frames
(`Machine/Quiet/HandlerFrame.lean`, `Sub.CatalogFrames.catalogHandlerFrames`) state only `TtyKept`
and the handler tables: no frame states a `PageFrame`, PID 1's address space or the bytes of its
backing pages. `AvoidRel` and `BssStep` keep only the measured BSS. So the bytes of PID 1 outside the
BSS need a page frame of the actual handler.

The walk is the copied I/O walk (`ExactIODispatch.lean`, `ExactIO.dispatch_with`) run with the
property `ChildReads base`: `ParentReads` from the call's source, the selection off
PID 1, and PID 1's address space without file regions (so file synchronization and copy-on-write
repair never touch it). Stack growth uses the certified target of the actual boundary
(`ParentReads.grow`). The file-write byte cases are adapted from
`Sub/ChildExecPath/FileWrites.lean` and `FileMemory.lean`, with `IsolatedPage` (below
the cursor, outside the file cache) in place of `ChildPage`. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildReadsIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Sub.ChildExecPath

/-- PID 1's address space exists and has no file regions. -/
def Space0Plain (k : KernelData) : Prop := ∃ sp, k.space? ⟨0⟩ = some sp ∧ NoFileRegions sp

theorem Space0Plain.of_eq {k u : KernelData} (h : Space0Plain k) (same : u.space? ⟨0⟩ = k.space? ⟨0⟩) :
    Space0Plain u := by
  obtain ⟨sp, vm, nf⟩ := h
  exact ⟨sp, same.trans vm, nf⟩

theorem Space0Plain.of_prefix {k : KernelData} (pk : PrefixData k) : Space0Plain k := by
  obtain ⟨sp, _, _, vm, _⟩ := pk.bssValid.bssMapping 0x408000 (by unfold Pid1BssAddress; omega)
  exact ⟨sp, vm, pk.bssValid.noFileRegions sp vm⟩

/-- The property carried by the walk. -/
structure ChildReads (base k : KernelData) : Prop where
  reads : ParentReads base k
  other : k.current ≠ some pid1
  plain : Space0Plain k

/-! ## Page frames of the primitive edits -/

/-- Adapted from `Sub/ChildExecPath/FileWrites.lean:7-17` (`ParentFileMemory.storage`), for PID 1's
isolated pages. -/
theorem reads_of_storage {k u : KernelData} (tasks : u.tasks = k.tasks) (spaces : u.spaces = k.spaces)
    (cursor : k.backing.nextPage ≤ u.backing.nextPage)
    (files : ∀ pb ∈ u.fileSystem.pages, pb ∈ k.fileSystem.pages ∨ (k.backing.nextPage ≤ pb ∧ pb < u.backing.nextPage))
    (bytes : ∀ pb, pb < k.backing.nextPage → pb ∉ k.fileSystem.pages →
      ∀ off < BackingStore.pageSize, u.backing.read pb off = k.backing.read pb off) :
    ParentReads k u :=
  ParentReads.of_pageStep (ParentFileMemory.storage tasks spaces cursor files
      (fun pb page off bound => bytes pb page.allocated page.files off bound)).pages
    (fun _ _ hit _ => by simpa only [KernelData.space?, spaces] using hit)
    (fun pb safe off bound => bytes pb safe.2.1 safe.2.2 off bound)

theorem reads_of_contents {k u : KernelData} (tasks : u.tasks = k.tasks) (spaces : u.spaces = k.spaces)
    (store : u.backing = k.backing) (contents : u.fileSystem.contents = k.fileSystem.contents) :
    ParentReads k u :=
  reads_of_storage tasks spaces (Nat.le_of_eq (congrArg BackingStore.nextPage store).symm)
    (fun pb mem => by
      obtain ⟨id, c, got, hp⟩ := ParentFileMemory.fs_page.mp mem
      exact .inl (ParentFileMemory.fs_page.mpr ⟨id, c, contents ▸ got, hp⟩))
    (fun _ _ _ _ _ => by rw [store])

/-- Copy-on-write repair never reaches an address space without file regions. Adapted from
`Machine/KernelFrame/PeerStore.lean:44-71` (`ParentReads.copyFilePage`). -/
theorem copyFilePage_space0 {k u : KernelData} {id n} (plain : Space0Plain k)
    (copied : k.copyFilePage id n = some u) : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
  obtain ⟨sp0, vm0, nf⟩ := plain
  unfold KernelData.copyFilePage at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨sp, vm, ⟨replacement, store⟩, fixed, rfl⟩ := copied
  by_cases parent : id = ⟨0⟩
  · subst id
    cases Option.some.inj (vm.symm.trans vm0)
    exfalso
    unfold AddressSpace.copyFilePage at fixed
    cases hit : sp0.mapping? n with
    | none => rw [hit] at fixed; cases fixed
    | some m =>
      have kind := ParentBssValid.mapping_noFile nf hit
      rw [hit] at fixed
      cases perm : m.kind <;> simp [perm, AddressSpace.BackingKind.filePage?] at kind fixed <;>
        cases b : m.backing <;> simp_all
  · exact TwoProcessFrame.modifySpace_peer _ parent _

theorem stores_space0 {k u : KernelData} (plain : Space0Plain k) (trace : StoreEdits k u) :
    u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
  induction trace with
  | refl => rfl
  | page copied => exact copyFilePage_space0 plain copied
  | backing => rfl
  | trans _ _ ih1 ih2 =>
    have first := ih1 plain
    exact (ih2 (plain.of_eq first)).trans first

/-- Adapted from `Sub/ChildExecPath/FileMemory.lean:32-70` (`ParentFileMemory.holes`, byte part). -/
theorem fillHoles_read (k : KernelData) (file : FileId) (indices : List Nat) {pb off : Nat}
    (low : pb < k.backing.nextPage) (bound : off < BackingStore.pageSize) :
    (k.fillHoles file indices).backing.read pb off = k.backing.read pb off := by
  suffices h : k.backing.nextPage ≤ (k.fillHoles file indices).backing.nextPage ∧
      (k.fillHoles file indices).backing.read pb off = k.backing.read pb off from h.2
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u : KernelData =>
    k.backing.nextPage ≤ u.backing.nextPage ∧ u.backing.read pb off = k.backing.read pb off) _ _
    ⟨Nat.le_refl _, rfl⟩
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
      · have lt := Nat.lt_of_lt_of_le low prior.1
        exact ⟨Nat.le_trans prior.1 (Nat.le_succ _),
          (VM.read_clearPages_outside {u.backing with nextPage := u.backing.nextPage + 1}
            u.backing.nextPage 1 pb off bound (by omega)).trans prior.2⟩

theorem syncFile_read (k : KernelData) (file : FileId) {pb off : Nat}
    (low : pb < k.backing.nextPage) (bound : off < BackingStore.pageSize) :
    (k.syncFile file).backing.read pb off = k.backing.read pb off := by
  unfold KernelData.syncFile
  dsimp only
  split
  · rfl
  · rw [← fillHoles_read k file _ low bound]
    split <;> rfl

/-- File synchronization keeps PID 1's file-free address space and its isolated bytes. -/
theorem sync_reads {k : KernelData} (plain : Space0Plain k) (file : FileId) :
    ParentReads k (k.syncFile file) ∧ (k.syncFile file).space? ⟨0⟩ = k.space? ⟨0⟩ := by
  obtain ⟨sp, vm, nf⟩ := plain
  have same : (k.syncFile file).space? ⟨0⟩ = k.space? ⟨0⟩ := (sync_private_space vm nf file).trans vm.symm
  refine ⟨ParentReads.of_pageStep (fun alloc => (ParentFileMemory.sync k alloc file).pages alloc)
    (fun _ _ hit _ => by rw [same]; exact hit) (fun pb safe off bound => syncFile_read k file safe.2.1 bound), same⟩

/-- Native writes reuse a file page or allocate above the cursor. Adapted from
`Sub/ChildExecPath/FileWrites.lean:121-224` (`ParentFileMemory.writeFile`), for PID 1's isolated
pages. -/
theorem writeFile_reads {k : KernelData} (plain : Space0Plain k) (file : FileId) (pos : Nat)
    (bytes : List UInt8) :
    ParentReads k (k.writeFile file pos bytes) ∧ (k.writeFile file pos bytes).space? ⟨0⟩ = k.space? ⟨0⟩ := by
  unfold KernelData.writeFile
  split
  · exact ⟨.refl _, rfl⟩
  · cases hc : k.fileSystem.contents.get? file with
    | none => exact ⟨.refl _, rfl⟩
    | some contents =>
      cases contents with
      | unknown size =>
        dsimp only
        let newCont : FileContents := .unknown (size.map (max · (pos + bytes.length)))
        let mid : KernelData := { k with fileSystem := k.fileSystem.setContents file newCont }
        have hsub : ∀ p ∈ mid.fileSystem.pages, p ∈ k.fileSystem.pages := by
          intro p mem
          rw [ParentFileMemory.fs_page] at mem
          obtain ⟨id, c, hgot, hp⟩ := mem
          simp only [mid, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_insert] at hgot
          split at hgot
          · cases hgot; simp [newCont, FileContents.pages] at hp
          · exact ParentFileMemory.fs_page.mpr ⟨id, c, by simpa [Std.TreeMap.get?_eq_getElem?] using hgot, hp⟩
        exact ⟨reads_of_storage rfl rfl (Nat.le_refl _) (fun p mem => .inl (hsub p mem)) (fun _ _ _ _ _ => rfl), rfl⟩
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
          (∀ pb, pb < k.backing.nextPage → pb ∉ k.fileSystem.pages →
            ∀ off < BackingStore.pageSize, st.1.read pb off = k.backing.read pb off) ∧
          (∀ idx p, st.2.get? idx = some p →
            p ∈ k.fileSystem.pages ∨ (k.backing.nextPage ≤ p ∧ p < st.1.nextPage))
        have hInv0 : Inv (k.backing, pages) :=
          ⟨Nat.le_refl _, fun _ _ _ _ _ => rfl, fun idx p hp =>
            .inl (ParentFileMemory.fs_page.mpr ⟨file, .known size pages, hc,
              ParentFileMemory.content_page.mpr ⟨idx, hp⟩⟩)⟩
        have hInvStep : ∀ st item, Inv st → Inv (stepFn st item) := by
          rintro ⟨b, pgs⟩ ⟨byte, offset⟩ ⟨hle, hread, hpgs⟩
          dsimp only [stepFn]
          have hmod : (pos + offset) % BackingStore.pageSize < BackingStore.pageSize :=
            Nat.mod_lt _ (by decide)
          cases hgot : pgs.get? ((pos + offset) / BackingStore.pageSize) with
          | some pg =>
            refine ⟨hle, ?_, hpgs⟩
            intro pb low notFile off hoff
            have hne : pg ≠ pb := by
              intro eq; subst eq
              rcases hpgs _ _ hgot with mem | ⟨ge, _⟩
              · exact notFile mem
              · exact Nat.not_le_of_lt low ge
            have hw := LinuxUserProofs.Memory.read_write b pg
              ((pos + offset) % BackingStore.pageSize) pb off byte hmod hoff
            simpa [hne] using hw.trans (by simp [hne]; exact hread pb low notFile off hoff)
          | none =>
            refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
            · intro pb low notFile off hoff
              have hlt : pb < b.nextPage := Nat.lt_of_lt_of_le low hle
              have hne : b.nextPage ≠ pb := Nat.ne_of_gt hlt
              have hw := LinuxUserProofs.Memory.read_write
                ((b.allocate 1).2.clearPages b.nextPage 1) b.nextPage
                ((pos + offset) % BackingStore.pageSize) pb off byte hmod hoff
              have hw' : (((b.allocate 1).2.clearPages b.nextPage 1).write b.nextPage
                  ((pos + offset) % BackingStore.pageSize) byte).read pb off =
                  ((b.allocate 1).2.clearPages b.nextPage 1).read pb off := by
                simpa [hne] using hw
              have hclr := VM.read_clearPages_outside (b.allocate 1).2 b.nextPage 1 pb off hoff
                (fun ⟨ge, _⟩ => Nat.not_le_of_lt hlt ge)
              exact hw'.trans (hclr.trans (hread pb low notFile off hoff))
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
        have first : ParentReads k mid := by
          refine reads_of_storage rfl rfl hres.1 ?_ hres.2.1
          intro p mem
          rw [ParentFileMemory.fs_page] at mem
          obtain ⟨id, c, hgot, hp⟩ := mem
          simp only [mid, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_insert] at hgot
          split at hgot
          · cases hgot
            rw [ParentFileMemory.content_page] at hp
            obtain ⟨idx, hidx⟩ := hp
            exact hres.2.2 idx p hidx
          · exact .inl (ParentFileMemory.fs_page.mpr ⟨id, c, by simpa [Std.TreeMap.get?_eq_getElem?] using hgot, hp⟩)
        have last := sync_reads (k := mid) (plain.of_eq rfl) file
        exact ⟨first.trans last.1, last.2⟩

/-! ## The walk's instances -/

instance childReadsBody (base : KernelData) : ExactWalk.BodyCore (ChildReads base) where
  tables h tasks spaces fs backing _ _ _ current :=
    ⟨h.reads.trans (.of_tables tasks spaces fs backing), fun eq => h.other (current.symm.trans eq),
      h.plain.of_eq (by simp only [KernelData.space?, spaces])⟩
  task {k i t a} h row _ space _ _ :=
    ⟨h.reads.trans (.of_same (PageStep.setTask _ _ _ row space.symm)), h.other, h.plain⟩
  stores {k u} h st := by
    have cur : u.current = k.current := by cases Procs.MemoryFrame.of_stores st; rfl
    have reads : ParentReads k u := by
      cases hc : k.current with
      | none => exact ParentReads.of_stores (actor := ⟨0⟩) st (by decide) (fun i e => by rw [hc] at e; cases e)
      | some i =>
        exact ParentReads.of_stores st (fun eq => h.other (by rw [hc, eq]))
          (fun j e => Option.some.inj (e.symm.trans hc))
    exact ⟨h.reads.trans reads, fun eq => h.other (cur.symm.trans eq), h.plain.of_eq (stores_space0 h.plain st)⟩
  queue id info h :=
    ⟨h.reads.trans (.of_same (PageStep.modifyTask _ _ _ (fun _ => rfl))), h.other, h.plain⟩
  fatal {k} pid proc status h _ _ _ := by
    have view := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExit_view)
      k pid proc status (k.threadsInOrder pid)
    have orig : TaskSpaceOrigins k k := fun i t row => ⟨t, row, rfl⟩
    have origins := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)
      orig pid proc status (k.threadsInOrder pid)
    have stored := Stored.groupExit k pid proc status (k.threadsInOrder pid)
    have fs : (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)).fileSystem = k.fileSystem := by
      have same := congrArg KernelData.fileSystem stored.fields
      exact same
    have page : PageStep k _ := .of_frame (.of_tables (congrArg Prod.fst view) fs origins
      (Nat.le_of_eq (congrArg Prod.snd view).symm))
    have space : (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)).space? ⟨0⟩ = k.space? ⟨0⟩ := by
      simp only [KernelData.space?, stored.spaces]
    exact ⟨h.reads.trans (.of_same page space stored.backing), (fun eq => by cases eq), h.plain.of_eq space⟩

instance childReadsEdits (base : KernelData) : ExactIO.RegularEdits (ChildReads base) where
  tables h tasks spaces current _ store contents :=
    ⟨h.reads.trans (reads_of_contents tasks spaces store contents), fun eq => h.other (current.symm.trans eq),
      h.plain.of_eq (by simp only [KernelData.space?, spaces])⟩
  sync {k} file h :=
    have s := sync_reads h.plain file
    ⟨h.reads.trans s.1, fun eq => h.other ((Handlers.syncFile k file).current.symm.trans eq), h.plain.of_eq s.2⟩
  written {k} file pos bytes h :=
    have w := writeFile_reads h.plain file pos bytes
    ⟨h.reads.trans w.1, fun eq => h.other ((ExactIO.writeFile_tables k file pos bytes).2.symm.trans eq),
      h.plain.of_eq w.2⟩

/-! ## The four rows -/

/-- A child's `read`, `write`, `readv` or `writev` keeps every isolated non-file mapping of PID 1,
its isolation and its bytes, through the actual stack-growth retries. -/
theorem io_reads {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentReads s.external r.kernel := by
  have cur := (pendingSyscall_lookup call).1
  have start : ChildReads s.external s.external :=
    ⟨.refl _, fun eq => child (Option.some.inj (cur.symm.trans eq)), .of_prefix pk⟩
  refine (ExactIO.dispatch_with mi pk start call child member ?_ ran).reads
  intro k id begin count stack pre valid boundary h
  refine ⟨h.reads.trans (ParentReads.grow valid boundary), ?_, .of_prefix (prefix_at_growth pre valid boundary)⟩
  unfold StackGrowth.grow
  split <;> exact h.other

/-- PID 1's task keeps its address space through a child's `read`, `write`, `readv` or `writev`
(`AvoidRel`'s BSS step, `Machine/PrefixTransfers.lean`). -/
theorem io_pid1Space {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    (r.kernel.task? pid1).map Task.space = (s.external.task? pid1).map Task.space := by
  have cur := (pendingSyscall_lookup call).1
  have peer : s.external.current ≠ some pid1 := fun eq => child (Option.some.inj (cur.symm.trans eq))
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have targets := callerTargets mi call
  have avoid : AvoidRel (fun _ => True) s.external r.kernel := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with n | n | n | n
    · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
      exact (PrefixTransfers.read pk ready targets (.inl peer) ran).1
    · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
      exact (PrefixTransfers.write pk ready targets ran).1
    · rw [show Engine.syscallNumber call.entry.context = 19 from BitVec.eq_of_toNat_eq n] at ran
      exact (PrefixTransfers.readv pk ready targets peer ran).1
    · rw [show Engine.syscallNumber call.entry.context = 20 from BitVec.eq_of_toNat_eq n] at ran
      exact (PrefixTransfers.writev pk ready targets ran).1
  exact (avoid.bssAll (fun _ => trivial) pk mi.peerPages.2).pid1Space

/-- Kernel-frame's `HandlerReadOn` for rows 0, 1, 19 and 20: a child's I/O keeps every readable
byte of PID 1 (writable pages are isolated by the machine invariant, read-only ones by `readonly`). -/
theorem io_readOn {h s w answers a b} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (read : Control.gateByte s a = some b)
    (readonly : ReadOnlyIsolatedAt s.external a) : HandlerReadOn [0,1,19,20] s answers a b := by
  intro tid r call child _ member ran
  exact (io_reads mi pk call child member ran).readable (u := {s with external := r.kernel}) inv mi
    pk.bssValid (io_pid1Space mi pk call child member ran) read readonly

end ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildReadsIO
