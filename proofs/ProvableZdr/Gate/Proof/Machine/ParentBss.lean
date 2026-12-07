import LinuxUserProofs.Memory.Location
import ProvableZdr.Gate.Proof.Machine.GeneratedOmit
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.Proof.CrossTaskWalk
import ProvableZdr.Gate.Proof.CrossTaskMachinePeerPages
import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import ProvableZdr.Gate.Proof.Files.FatalStep
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import LinuxUserProofs.Process.MappingFrame
import LinuxUserProofs.VM.SyscallCommon

/-!
# Preservation of PID 1's BSS and live return slots across non-writing kernel steps

`ProtectedPage k pb` holds for every backing page behind PID 1's writable private-anonymous BSS
(`[0x408000, 0x554728)`): peers omit it, it lies below the allocation cursor, and no file inode
references it.

`BssStep k u` is a transitive relation (parameterized by `PageAlloc k`) expressing that a kernel
transition preserves PID 1's BSS mappings, PID 1's address-space identity, every byte of every
`ProtectedPage`, and `PageFrame` (hence `peerPages` and `ProtectedPage` itself).

This module establishes `BssStep` for:
* table updates, `killProcessStep`, default signal delivery, and `.schedule`;
* peer `copyFilePage`, `copyToUser`, `StackGrowth.grow`, and every peer `.run` (using
  `GeneratedOmit.generated_omit_page`);
* `.network` and `.reapExternal`;
and proves `copyToUser_parent_outside` for PID 1's own memory-writing syscalls outside the target
byte range.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup
open ProvableZdr.Gate.Proof.GeneratedOmit

/-- A backing page protected against every peer and file write: peers omit it, it is already
allocated, it does not belong to any filesystem inode, and it backs a PID 1 BSS address (so
`KernelData.retainBacking` retains it). -/
def ProtectedPage (k : KernelData) (pb : Nat) : Prop :=
  PeerPagesOmit k pb ∧ pb < k.backing.nextPage ∧ pb ∉ k.fileSystem.pages ∧
    ∃ a pm, Pid1BssAddress a ∧ (k.space? ⟨0⟩).bind (·.mappingAt? a) = some pm ∧ pm.backing = some pb

/-- No task has a pending rseq notification (implied by `NoRseq` + `tasksValid`, or preserved directly
along any prefix where no task calls `rseq`). -/
def NoRseqNotify (k : KernelData) : Prop :=
  ∀ tid task, k.task? tid = some task → task.rseqNotify = false

theorem ProtectedPage.of_bss {h s w addr} (inv : Invariant installed h s w)
    (peers : peerPages s.external) (range : Pid1BssAddress addr) :
    ∃ parent pm pb, s.external.space? ⟨0⟩ = some parent ∧
      parent.mappingAt? addr = some pm ∧ pm.backing = some pb ∧
      pm.kind = .privateAnonymous ∧ pm.permissions.write = true ∧
      ProtectedPage s.external pb := by
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have machine := inv.endpoint.refined.machine
  obtain ⟨parent, pm, pb, space, mapped, back, perms, bound, _⟩ :=
    machine.images.segment member range.2
  rw [show bss.vaddr + (addr - 0x408000) = addr from Nat.add_sub_of_le range.1] at mapped
  have writable : pm.permissions.write = true := by rw [perms]; decide
  have anon : pm.kind = .privateAnonymous :=
    machine.privateWrites.anonymous parent space addr pm mapped writable
  have disj : pb ∉ s.external.fileSystem.pages :=
    machine.privateWrites.disjoint parent space addr pm pb mapped writable back
  obtain ⟨homit, _⟩ := peers.1 parent addr pm pb space mapped anon writable back
  exact ⟨parent, pm, pb, space, mapped, back, anon, writable, homit, bound, disj,
    addr, pm, range, by simp [space, mapped], back⟩

/-- A physical page outside peer spaces and the filesystem remains isolated across any
transition whose page and task origins are known. -/
def IsolatedPage (k : KernelData) (pb : Nat) : Prop :=
  PeerPagesOmit k pb ∧ pb < k.backing.nextPage ∧ pb ∉ k.fileSystem.pages

theorem IsolatedPage.of_pageFrame {k u : KernelData} {pb : Nat}
    (safe : IsolatedPage k pb) (frame : PageFrame k u) : IsolatedPage u pb := by
  obtain ⟨homit, low, noFile⟩ := safe
  refine ⟨⟨fun tid t other found => ?_⟩, Nat.lt_of_lt_of_le low frame.cursor, ?_⟩
  · obtain ⟨old, was, same⟩ := frame.tasks tid t found
    obtain ⟨nz, safe⟩ := homit.peer tid old other was
    refine ⟨same ▸ nz, fun sp' seen q hit => ?_⟩
    rcases frame.raw t.space sp' seen q pb hit with ⟨sp, q', oldSp, oldHit⟩ | inFile | ⟨fresh, _⟩
    · exact safe sp (by rw [same]; exact oldSp) q' oldHit
    · exact noFile inFile
    · exact Nat.not_le_of_lt low fresh
  · intro mem
    rcases frame.files pb mem with was | ⟨fresh, _⟩
    · exact noFile was
    · exact Nat.not_le_of_lt low fresh

theorem ProtectedPage.of_pageFrame {k u : KernelData} {pb : Nat}
    (bssMap : ∀ addr, Pid1BssAddress addr →
      (u.space? ⟨0⟩).bind (·.mappingAt? addr) = (k.space? ⟨0⟩).bind (·.mappingAt? addr))
    (frame : PageFrame k u) (prot : ProtectedPage k pb) : ProtectedPage u pb := by
  obtain ⟨homit, low, noFile, a, pm, range, hmap, hback⟩ := prot
  obtain ⟨apart, bound, noFile'⟩ := IsolatedPage.of_pageFrame ⟨homit,low,noFile⟩ frame
  exact ⟨apart, bound, noFile', a, pm, range, (bssMap a range).trans hmap, hback⟩

/-- What a non-BSS-writing kernel transition preserves for PID 1's BSS bytes and page isolation. -/
structure BssFrame (k u : KernelData) : Prop where
  bssMap : ∀ addr, Pid1BssAddress addr →
    (u.space? ⟨0⟩).bind (·.mappingAt? addr) = (k.space? ⟨0⟩).bind (·.mappingAt? addr)
  pid1Space : (u.task? pid1).map Task.space = (k.task? pid1).map Task.space
  pages : ∀ pb, ProtectedPage k pb → ∀ off < BackingStore.pageSize,
    u.backing.read pb off = k.backing.read pb off
  cursor : k.backing.nextPage ≤ u.backing.nextPage
  protectedKept : ∀ pb, ProtectedPage k pb → ProtectedPage u pb
  allocKept : PageAlloc u
  peerOmitKept : peerOmit k → peerOmit u

theorem BssFrame.of_pageFrame {k u : KernelData} (alloc : PageAlloc k)
    (bssMap : ∀ addr, Pid1BssAddress addr →
      (u.space? ⟨0⟩).bind (·.mappingAt? addr) = (k.space? ⟨0⟩).bind (·.mappingAt? addr))
    (pid1Space : (u.task? pid1).map Task.space = (k.task? pid1).map Task.space)
    (pages : ∀ pb, ProtectedPage k pb → ∀ off < BackingStore.pageSize,
      u.backing.read pb off = k.backing.read pb off)
    (pf : PageFrame k u) : BssFrame k u :=
  ⟨bssMap, pid1Space, pages, pf.cursor, fun pb prot => prot.of_pageFrame bssMap pf,
    alloc.step pf, fun ho => (peerPages_step ⟨ho, alloc⟩ (fun _ => pf)).1⟩

/-- Parameterized by `PageAlloc k` so it composes transitively just like `PageStep`. -/
def BssStep (k u : KernelData) : Prop := PageAlloc k → BssFrame k u

namespace BssStep

theorem refl (k : KernelData) : BssStep k k :=
  fun alloc => ⟨fun _ _ => rfl, rfl, fun _ _ _ _ => rfl, Nat.le_refl _, fun _ p => p, alloc, id⟩

theorem of_frame {k u : KernelData} (f : BssFrame k u) : BssStep k u := fun _ => f

theorem trans {a b c : KernelData} (ab : BssStep a b) (bc : BssStep b c) : BssStep a c := by
  intro alloc
  have fab := ab alloc
  have fbc := bc fab.allocKept
  refine ⟨fun addr h => (fbc.bssMap addr h).trans (fab.bssMap addr h),
    fbc.pid1Space.trans fab.pid1Space,
    fun pb prot off hoff =>
      (fbc.pages pb (fab.protectedKept pb prot) off hoff).trans (fab.pages pb prot off hoff),
    Nat.le_trans fab.cursor fbc.cursor,
    fun pb prot => fbc.protectedKept pb (fab.protectedKept pb prot),
    fbc.allocKept,
    fun ho => fbc.peerOmitKept (fab.peerOmitKept ho)⟩

theorem of_tables {k u : KernelData}
    (spaces : u.spaces = k.spaces)
    (backing : u.backing = k.backing)
    (files : u.fileSystem = k.fileSystem)
    (tasks : TaskSpaceOrigins k u)
    (pid1Sp : (u.task? pid1).map Task.space = (k.task? pid1).map Task.space) : BssStep k u :=
  fun alloc => BssFrame.of_pageFrame alloc (fun _ _ => by simp only [KernelData.space?, spaces])
    pid1Sp (fun _ _ _ _ => by rw [backing])
    (PageFrame.of_tables spaces files tasks (by rw [backing]; exact Nat.le_refl _))

/-- A `BssStep` preserves `Control.gateByte` at every PID-1 BSS address. -/
theorem gateByte {h s w u addr} (inv : Invariant installed h s w) (peers : peerPages s.external)
    (step : BssStep s.external u.external) (range : Pid1BssAddress addr) :
    Control.gateByte u addr = Control.gateByte s addr := by
  have frame := step peers.2
  obtain ⟨parent, pm, pb, hsp, hmap, hback, _, _, prot⟩ := ProtectedPage.of_bss inv peers range
  have huser : AddressSpace.isUserAddress addr = true :=
    decide_eq_true (show addr < 2^47 - 4096 by unfold Pid1BssAddress at range; omega)
  unfold Control.gateByte
  cases ht : s.external.task? pid1 with
  | none =>
    have htu : u.external.task? pid1 = none := by
      have eq := frame.pid1Space
      rw [ht, Option.map_none] at eq
      cases hu : u.external.task? pid1 with
      | none => rfl
      | some _ => rw [hu] at eq; cases eq
    simp [htu]
  | some t =>
    have tsp : t.space = ⟨0⟩ := inv.endpoint.refined.machine.images.taskSpace t ht
    have htu : ∃ tu, u.external.task? pid1 = some tu ∧ tu.space = ⟨0⟩ := by
      have eq := frame.pid1Space
      rw [ht, Option.map_some, tsp] at eq
      cases hu : u.external.task? pid1 with
      | none => rw [hu] at eq; cases eq
      | some tu =>
        rw [hu, Option.map_some] at eq
        exact ⟨tu, rfl, Option.some.inj eq⟩
    obtain ⟨tu, htu, tusp⟩ := htu
    have hmapu : (u.external.space? ⟨0⟩).bind (·.mappingAt? addr) = some pm := by
      rw [frame.bssMap addr range, hsp, Option.bind_some, hmap]
    cases hspu : u.external.space? ⟨0⟩ with
    | none => rw [hspu] at hmapu; cases hmapu
    | some parentu =>
      rw [hspu, Option.bind_some] at hmapu
      simp only [bind, Option.bind, htu, tsp, tusp, hsp, hspu, huser, ite_true]
      by_cases ok : pm.permissions.allows .read = true
      · simp only [AddressSpace.readByte?, AddressSpace.resolve, bind, Option.bind,
          hmap, hmapu, hback, Option.map_some, ok, ite_true]
        exact congrArg some (frame.pages pb prot (addr % BackingStore.pageSize) (Nat.mod_lt _ (by decide)))
      · simp [AddressSpace.readByte?, AddressSpace.resolve, bind, Option.bind,
          hmap, hmapu, hback, Option.map_some, ok]

/-! ## Table updates -/

theorem setTask (k : KernelData) (tid : Tid) (t : Task) {old : Task}
    (found : k.task? tid = some old) (same : old.space = t.space) : BssStep k (k.setTask tid t) :=
  of_tables rfl rfl rfl
    (fun i v seen => by
      rw [task?_setTask] at seen
      split at seen
      · rename_i eq; subst eq; cases seen; exact ⟨old, found, same⟩
      · exact ⟨v, seen, rfl⟩)
    (by
      rw [task?_setTask]
      split
      · rename_i eq; subst eq; rw [found]; simp [same]
      · rfl)

theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (keeps : ∀ t, (f t).space = t.space) : BssStep k (k.modifyTask tid f) :=
  of_tables rfl rfl rfl
    (fun i v seen => by
      rw [task?_modifyTask] at seen
      split at seen
      · rename_i eq; subst eq; obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp seen
        exact ⟨o, was, (keeps o).symm⟩
      · exact ⟨v, seen, rfl⟩)
    (by
      rw [task?_modifyTask]
      split
      · rename_i eq; subst eq; cases h : k.task? pid1 <;> simp [h, keeps]
      · rfl)

theorem modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process) :
    BssStep k (k.modifyProcess pid f) :=
  of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl

theorem current (k : KernelData) (c : Option Tid) : BssStep k {k with current := c} :=
  of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl

/-! ## Fatal exit (`killProcessStep`) -/

private theorem retarget_preserved (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    let u := k.retargetSignals tid task mask
    u.spaces = k.spaces ∧ u.backing = k.backing ∧ u.fileSystem = k.fileSystem ∧
    u.tasks.size = k.tasks.size ∧
    (∀ i, (u.task? i).map Task.space = (k.task? i).map Task.space) ∧
    (NoRseqNotify k → NoRseqNotify u) := by
  have loop {α : Type} (xs : List α) (p : BitVec 64 × KernelData)
      (f : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
      (each : ∀ x v, match f x v with
        | .done w | .yield w =>
            w.2.spaces = v.2.spaces ∧ w.2.backing = v.2.backing ∧ w.2.fileSystem = v.2.fileSystem ∧
            w.2.tasks.size = v.2.tasks.size ∧
            (∀ i, (w.2.task? i).map Task.space = (v.2.task? i).map Task.space) ∧
            (NoRseqNotify v.2 → NoRseqNotify w.2)) :
      let r := (forIn xs p f).2
      r.spaces = p.2.spaces ∧ r.backing = p.2.backing ∧ r.fileSystem = p.2.fileSystem ∧
      r.tasks.size = p.2.tasks.size ∧
      (∀ i, (r.task? i).map Task.space = (p.2.task? i).map Task.space) ∧
      (NoRseqNotify p.2 → NoRseqNotify r) := by
    induction xs generalizing p with
    | nil => exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, id⟩
    | cons x xs ih =>
      rw [List.forIn_cons]
      have kept := each x p
      cases eq : f x p with
      | done v => rw [eq] at kept; exact kept
      | yield v =>
        rw [eq] at kept
        have tail := ih v
        exact ⟨tail.1.trans kept.1, tail.2.1.trans kept.2.1, tail.2.2.1.trans kept.2.2.1,
          tail.2.2.2.1.trans kept.2.2.2.1,
          fun i => (tail.2.2.2.2.1 i).trans (kept.2.2.2.2.1 i),
          fun h => tail.2.2.2.2.2 (kept.2.2.2.2.2 h)⟩
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, id⟩
  · apply loop
    rintro ⟨id, other⟩ ⟨bits, kernel⟩
    dsimp only
    by_cases noBits : (bits == 0) = true <;>
      simp only [noBits, ite_true, ite_false, Bool.false_eq_true]
    · simp
    · by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
        simp only [wakes, ite_true, ite_false, Bool.false_eq_true]
      · refine ⟨rfl, rfl, rfl, Std.TreeMap.size_modify, fun i => ?_, fun h i t ht => ?_⟩
        · rw [task?_modifyTask]; split
          · rename_i eq; subst eq; cases hh : kernel.task? id <;> simp [hh]
          · rfl
        · rw [task?_modifyTask] at ht
          split at ht
          · rename_i eq; subst eq; obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp ht; exact h id m hm
          · exact h i t ht
      · simp

private theorem beginThread_preserved (k : KernelData) (tid : Tid) (task : Task)
    (status : ExitStatus) (pf : Bool) :
    let u := Syscalls.Exit.beginThread k tid task status pf
    BssStep k u ∧ u.tasks.size = k.tasks.size ∧ (NoRseqNotify k → NoRseqNotify u) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact ⟨.refl k, rfl, id⟩
  · have h := retarget_preserved k tid task (~~~task.blockedSignals)
    have step1 : BssStep k (k.retargetSignals tid task (~~~task.blockedSignals)) :=
      of_tables h.1 h.2.1 h.2.2.1 (fun i t seen => by
        have eq := h.2.2.2.2.1 i
        rw [seen, Option.map_some] at eq
        cases was : k.task? i with
        | none => rw [was] at eq; cases eq
        | some old => rw [was, Option.map_some] at eq; exact ⟨old, rfl, (Option.some.inj eq).symm⟩)
        (h.2.2.2.2.1 pid1)
    have finish (f : Task → Task) (hsp : ∀ t, (f t).space = t.space)
        (hrn : ∀ t, t.rseqNotify = false → (f t).rseqNotify = false) :
        let mid := (k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid f
        let out := if !mid.onlyLiveThread tid task.process then mid
          else mid.modifyProcess task.process fun group => {group with groupExit := group.groupExit <|> some status}
        BssStep k out ∧ out.tasks.size = k.tasks.size ∧ (NoRseqNotify k → NoRseqNotify out) := by
      dsimp only
      have bMid : BssStep k ((k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid f) :=
        step1.trans (modifyTask _ tid f hsp)
      have szMid : ((k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid f).tasks.size =
          k.tasks.size := Std.TreeMap.size_modify.trans h.2.2.2.1
      have hnMid : NoRseqNotify k →
          NoRseqNotify ((k.retargetSignals tid task (~~~task.blockedSignals)).modifyTask tid f) := by
        intro hn i t ht
        rw [task?_modifyTask] at ht
        split at ht
        · rename_i eq; subst eq
          obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp ht
          exact hrn o (h.2.2.2.2.2 hn tid o ho)
        · exact h.2.2.2.2.2 hn i t ht
      split
      · exact ⟨bMid, szMid, hnMid⟩
      · exact ⟨bMid.trans (modifyProcess _ _ _), szMid, hnMid⟩
    split
    · exact finish _ (fun _ => rfl) (fun _ _ => rfl)
    · exact finish _ (fun _ => rfl) (fun _ _ => rfl)

private theorem commitGroup_preserved {ctx last : Syscalls.Context} {pid : ProcessId}
    {status : ExitStatus} {members : List (Tid × Task)}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) :
    BssStep ctx.kernel last.kernel ∧ last.kernel.tasks.size = ctx.kernel.tasks.size ∧
      (NoRseqNotify ctx.kernel → NoRseqNotify last.kernel) := by
  have fold (k : KernelData) (threads : List (Tid × Task)) (st : ExitStatus) :
      let u := threads.foldl (fun k (id, t) => Syscalls.Exit.beginThread k id t st false) k
      BssStep k u ∧ u.tasks.size = k.tasks.size ∧ (NoRseqNotify k → NoRseqNotify u) := by
    induction threads generalizing k with
    | nil => exact ⟨.refl k, rfl, id⟩
    | cons p tail ih =>
      have s1 := beginThread_preserved k p.1 p.2 st false
      have s2 := ih (Syscalls.Exit.beginThread k p.1 p.2 st false)
      exact ⟨s1.1.trans s2.1, s2.2.1.trans s1.2.1, fun hn => s2.2.2 (s1.2.2 hn)⟩
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    let k1 : KernelData :=
      {ctx.kernel with
        processes := ctx.kernel.processes.modify pid (fun g => {g with groupExit := some (group.groupExit.getD status)}),
        pendingExecs := ctx.kernel.pendingExecs.filter (fun id _ => !(ctx.kernel.task? id).any (·.process == pid))}
    have pre : BssStep ctx.kernel k1 :=
      of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl
    have rest := fold k1 (ctx.kernel.threadsInOrder pid) (group.groupExit.getD status)
    exact ⟨pre.trans rest.1, rest.2.1, rest.2.2⟩

private theorem fatal_with_init_preserved {ctx last : Syscalls.Context} {pid : ProcessId}
    {status : ExitStatus} {value : Syscalls.Outcome}
    (root : ctx.kernel.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.process = .namespaceInit)
    (ran : (Syscalls.Exit.fatal pid status).run ctx = .ok (value, last)) :
    BssStep ctx.kernel last.kernel ∧ (NoRseqNotify ctx.kernel → NoRseqNotify last.kernel) := by
  by_cases same : pid = .namespaceInit
  · subst pid
    unfold Syscalls.Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rw [Files.check_init_exit_eq] at ran
    simp only [root] at ran
    contradiction
  · obtain ⟨task, found, process⟩ := init
    have other : task.process ≠ pid := fun eq => same (eq.symm.trans process)
    unfold Syscalls.Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rw [Files.check_init_exit_eq] at ran
    cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
    | error err => rw [allowed] at ran; contradiction
    | ok x =>
      cases x
      simp only [allowed, Syscalls.liftRequire, StateT.run_pure, pure_bind] at ran
      cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
      | error err => rw [commit] at ran; contradiction
      | ok pair =>
        obtain ⟨members, mid⟩ := pair
        obtain ⟨bss, sz, hn⟩ := commitGroup_preserved commit
        obtain ⟨listed, _⟩ := Files.commit_group_frame commit
        have noFast : (members.length == mid.kernel.tasks.size) = false := by
          rw [listed, sz]
          have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
          have lt : (ctx.kernel.threadsInOrder pid).length < ctx.kernel.tasks.size := by
            unfold KernelData.threadsInOrder
            rw [List.length_mergeSort, ← Std.TreeMap.length_toList]
            exact List.length_filter_lt_length_iff_exists.mpr ⟨(pid1, task), mem, by simp [other]⟩
          exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt lt)
        rw [commit] at ran
        dsimp only [bind, Except.bind] at ran
        simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
        cases ran
        exact ⟨bss.trans (current _ none), hn⟩

theorem kill_preserved {s u : KernelState} {pid status es emitted forced}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) :
    BssStep s.external u.external ∧ (NoRseqNotify s.external → NoRseqNotify u.external) := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  have pre : BssStep s.external k ∧ k.hostFacts = s.external.hostFacts ∧ k.tasks = s.external.tasks := by
    unfold k KernelData.clearUnkillable
    split
    · split
      · exact ⟨of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl, rfl, rfl⟩
      · exact ⟨.refl _, rfl, rfl⟩
    · exact ⟨.refl _, rfl, rfl⟩
  have root' : k.hostFacts.nestedPidNamespace = .known false := by rw [pre.2.1]; exact root
  have init' : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit := by
    simpa only [KernelData.task?, pre.2.2] using init
  rw [Files.fatal_delivery_eq] at step
  change (match Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    rw [result] at step
    cases step
    unfold Syscalls.runOutcome at result
    dsimp only [bind, Except.bind] at result
    split at result <;> try contradiction
    rename_i pair executed
    obtain ⟨value, last⟩ := pair
    split at result <;> try contradiction
    cases result
    obtain ⟨bss, hn⟩ := fatal_with_init_preserved root' init' executed
    exact ⟨pre.1.trans bss, fun h => hn (fun i t ht => h i t (by simpa only [KernelData.task?, pre.2.2] using ht))⟩

theorem kill {s u : KernelState} {pid status es emitted forced}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : BssStep s.external u.external :=
  (kill_preserved root init step).1

/-! ## Peer page-table and user-copy operations -/

theorem copyFilePage_read_below {k u : KernelData} {slot : AddressSpaceId} {page pb off : Nat}
    (got : k.copyFilePage slot page = some u) (low : pb < k.backing.nextPage)
    (hoff : off < BackingStore.pageSize) :
    u.backing.read pb off = k.backing.read pb off := by
  unfold KernelData.copyFilePage at got
  cases source : k.space? slot with
  | none => simp [source] at got
  | some sp =>
    simp only [source, Option.bind_eq_bind, Option.bind_some] at got
    unfold AddressSpace.copyFilePage at got
    split at got <;> try contradiction
    split at got <;> try contradiction
    rename_i bp fp _ _ _
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at got
    subst u
    change ((k.backing.allocate 1).2.copyPage bp k.backing.nextPage).read pb off = _
    rw [LinuxUserProofs.Memory.read_copyPage]
    have h : (pb * BackingStore.pageSize + off) / BackingStore.pageSize = pb :=
      LinuxUserProofs.Memory.pageOf_eq_of_lt _ _ hoff
    rw [h, ite_eq_right (Nat.ne_of_lt low)]
    rfl

theorem copyFilePage_peer {k u : KernelData} {slot : AddressSpaceId} {page : Nat}
    (peer : slot ≠ ⟨0⟩) (got : k.copyFilePage slot page = some u) : BssStep k u := by
  intro alloc
  have pf := PageStep.copyFilePage got alloc
  have hsp : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
    unfold KernelData.copyFilePage at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got
    exact TwoProcessFrame.modifySpace_peer _ peer _
  have htasks : u.tasks = k.tasks := by
    unfold KernelData.copyFilePage at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got
    rfl
  exact BssFrame.of_pageFrame alloc (fun _ _ => by rw [hsp]) (by simp only [KernelData.task?, htasks])
    (fun pb prot off hoff => copyFilePage_read_below got prot.2.1 hoff) pf

theorem copyFilePages_peer (k : KernelData) {slot : AddressSpaceId} (peer : slot ≠ ⟨0⟩)
    (addr len : Nat) : BssStep k (k.copyFilePages slot addr len) := by
  have loop (n page : Nat) (s : KernelData) :
      BssStep s (KernelData.copyFilePages.go slot s page n) := by
    induction n generalizing s page with
    | zero => exact .refl _
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try exact .refl _
      split <;> try exact .refl _
      split <;> try exact .refl _
      cases got : s.copyFilePage slot page with
      | none => exact ih _ _
      | some changed => exact (copyFilePage_peer peer got).trans (ih _ _)
  unfold KernelData.copyFilePages
  split
  · exact .refl _
  · exact loop _ _ k

private theorem writeByte_read_omit_page {sp : AddressSpace} {b : BackingStore} {x pb off : Nat}
    {v : UInt8} (homit : OmitsBacking sp pb) (hoff : off < BackingStore.pageSize) :
    (sp.writeByte b x v).read pb off = b.read pb off := by
  unfold AddressSpace.writeByte
  cases res : sp.resolve x with
  | none => rfl
  | some tup =>
    rcases tup with ⟨m, p, o⟩
    unfold AddressSpace.resolve at res
    cases mapped : sp.mappingAt? x with
    | none => simp [mapped] at res
    | some mapping =>
      cases backed : mapping.backing with
      | none => simp [mapped, backed] at res
      | some bp =>
        simp only [mapped, backed, Option.bind_some] at res
        obtain ⟨_, rfl, rfl⟩ := res
        have hne : p ≠ pb := fun eq => homit.mapping mapped (eq ▸ backed)
        have ho : x % BackingStore.pageSize < BackingStore.pageSize := Nat.mod_lt _ (by decide)
        simpa [hne] using LinuxUserProofs.Memory.read_write b p (x % BackingStore.pageSize) pb off v ho hoff

theorem writeBytes_read_omit_page {sp : AddressSpace} {b b' : BackingStore}
    {addr pb off : Nat} {bytes : List UInt8}
    (homit : OmitsBacking sp pb) (hoff : off < BackingStore.pageSize)
    (hw : sp.writeBytes b addr bytes = some b') :
    b'.read pb off = b.read pb off := by
  unfold AddressSpace.writeBytes at hw
  simp only [Option.bind_eq_bind, guard] at hw
  split at hw
  · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hw
    subst hw
    have fold : ∀ (l : List (UInt8 × Nat)) (acc : BackingStore),
        (l.foldl (fun acc (byte, i) => sp.writeByte acc (addr + i) byte) acc).read pb off = acc.read pb off := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons e rest ih =>
        intro acc
        rw [List.foldl_cons, ih]
        exact writeByte_read_omit_page homit hoff
    exact fold _ b
  · simp [failure] at hw

/-- A `copyToUser` executed while a peer task (`tid ≠ pid1`) is current preserves every protected
parent backing page and PID 1's BSS mappings. -/
theorem copyToUser_peer {k u : KernelData} {tid : Tid} {addr : Nat} {bytes : List UInt8}
    (cur : k.current = some tid) (other : tid ≠ pid1)
    (written : k.copyToUser addr bytes = some u) : BssStep k u := by
  unfold KernelData.copyToUser at written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
  obtain ⟨task, foundTask, sp, foundSp, b', hw, rfl⟩ := written
  have taskFound : k.task? tid = some task := by
    simpa [KernelData.currentTask?, cur] using foundTask
  intro alloc
  let mid := k.copyFilePages task.space addr bytes.length
  have hmidMeta : mid.tasks = k.tasks ∧ mid.current = k.current := by
    have hgo (n page : Nat) (s : KernelData) :
        (KernelData.copyFilePages.go task.space s page n).tasks = s.tasks ∧
        (KernelData.copyFilePages.go task.space s page n).current = s.current := by
      induction n generalizing s page with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        simp only [KernelData.copyFilePages.go]
        split <;> try exact ⟨rfl, rfl⟩
        split <;> try exact ⟨rfl, rfl⟩
        split <;> try exact ⟨rfl, rfl⟩
        cases got : s.copyFilePage task.space page with
        | none => exact ih _ _
        | some ch =>
          have hch : ch.tasks = s.tasks ∧ ch.current = s.current := by
            unfold KernelData.copyFilePage at got
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
            obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got; exact ⟨rfl, rfl⟩
          exact ⟨(ih _ _).1.trans hch.1, (ih _ _).2.trans hch.2⟩
    unfold mid KernelData.copyFilePages
    split <;> first | exact ⟨rfl, rfl⟩ | exact hgo _ _ k
  have step1 : PageFrame k mid := PageStep.copyFilePages k task.space addr bytes.length alloc
  have step2 : PageFrame mid {mid with backing := b'} :=
    PageFrame.of_tables rfl rfl (fun _ t h => ⟨t, h, rfl⟩)
      (Nat.le_of_eq (VM.writeBytes_nextPage hw).symm)
  have pf := step1.trans (alloc.step step1) step2
  have peer : task.space ≠ ⟨0⟩ := (alloc.peers tid task other taskFound).1
  have bss1 := copyFilePages_peer k peer addr bytes.length alloc
  refine BssFrame.of_pageFrame alloc bss1.bssMap bss1.pid1Space (fun pb prot off hoff => ?_) pf
  have protMid : ProtectedPage mid pb := bss1.protectedKept pb prot
  have taskMid : mid.task? tid = some task := by simpa only [KernelData.task?, hmidMeta.1] using taskFound
  have spMid : mid.space? task.space = some sp := by
    change mid.currentSpace? = some sp at foundSp
    unfold KernelData.currentSpace? KernelData.currentTask? at foundSp
    rw [hmidMeta.2, cur, Option.bind_some, taskMid, Option.bind_some] at foundSp
    exact foundSp
  have omitSp : OmitsBacking sp pb := (protMid.1.peer tid task other taskMid).2 sp spMid
  exact (writeBytes_read_omit_page omitSp hoff hw).trans (bss1.pages pb prot off hoff)

/-- Stack growth in any peer address space (`slot ≠ ⟨0⟩`) preserves PID 1's BSS. -/
theorem grow_peer (k : KernelData) {slot : AddressSpaceId} (peer : slot ≠ ⟨0⟩)
    (start count : Nat) (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    BssStep k (StackGrowth.grow k slot start count perm kind) := by
  intro alloc
  have pf := PageStep.grow k slot start count perm kind (fun eq => (peer eq).elim) alloc
  have hsp : (StackGrowth.grow k slot start count perm kind).space? ⟨0⟩ = k.space? ⟨0⟩ := by
    unfold StackGrowth.grow
    split
    · rfl
    · rw [TwoProcessFrame.modifySpace_peer _ peer _]
      exact TwoProcessFrame.modifySpace_peer _ peer _
  have htasks : (StackGrowth.grow k slot start count perm kind).tasks = k.tasks := by
    unfold StackGrowth.grow; split <;> rfl
  exact BssFrame.of_pageFrame alloc (fun _ _ => by rw [hsp]) (by simp only [KernelData.task?, htasks])
    (fun pb prot off hoff => VM.stackGrowth_read_below k slot start count pb off perm kind prot.2.1 hoff)
    pf

/-! ## Signal delivery and scheduling -/

/-! ## Peer `.run` decision (any x86 instruction of a non-PID-1 task) -/

private theorem generated_peer_bss {s u : KernelState} {tid : Tid} {tsc : BitVec 64} {fault : Bool}
    (cur : s.external.current = some tid) (other : tid ≠ pid1)
    (step : (letI : X86.Machine.Bindings := attemptBindings Machine.Profile.platform tsc
      X86.Machine.step s (Attempt.translation fault) Attempt.delivery) = some (.next u)) :
    BssStep s.external u.external := by
  intro alloc
  have gen := LinuxUserProofs.Generated.generated_platform_frame s u tsc fault step
  have pf : PageFrame s.external u.external :=
    PageStep.generated ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s u tsc fault step alloc
  have hsp : u.external.spaces = s.external.spaces := by
    obtain ⟨⟨b, hc⟩, _⟩ := gen
    rcases hc with h | ⟨_, _, _, _, _, _, h⟩
    · rw [h]
    · rw [h]; rfl
  have hpid1Sp : (u.external.task? pid1).map Task.space = (s.external.task? pid1).map Task.space := by
    obtain ⟨⟨b, hc⟩, _⟩ := gen
    rcases hc with h | ⟨tid', t', trap, _, hfound, _, h⟩
    · rw [h]; rfl
    · rw [h, task?_setTask]
      split
      · rename_i eq; subst eq
        have hf : s.external.task? pid1 = some t' := hfound
        rw [hf]; rfl
      · rfl
  refine BssFrame.of_pageFrame alloc (fun _ _ => by simp only [KernelData.space?, hsp]) hpid1Sp (fun pb prot off hoff => ?_) pf
  have homit : ∀ sp, s.external.currentSpace? = some sp → OmitsPage sp pb := by
    intro sp hcurSp
    unfold KernelData.currentSpace? KernelData.currentTask? at hcurSp
    rw [cur, Option.bind_some] at hcurSp
    cases ht : s.external.task? tid with
    | none => simp [ht] at hcurSp
    | some task =>
      rw [ht, Option.bind_some] at hcurSp
      exact (prot.1.peer tid task other ht).2 sp hcurSp
  exact (generated_omit_page s u tsc fault pb homit step).page off hoff

private theorem repairWrite_peer {k u : KernelData} {tid : Tid} {trap : Trap}
    (other : tid ≠ pid1) (repair : Attempt.repairWrite? k tid trap = some u) : BssStep k u := by
  intro alloc
  unfold Attempt.repairWrite? at repair
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at repair
  obtain ⟨_, _, task, found, _, _, _, _, _, got, eq⟩ := repair
  cases eq
  have peer : task.space ≠ ⟨0⟩ := (alloc.peers tid task other found).1
  exact ((copyFilePage_peer peer got).trans (modifyTask _ tid (fun t => {t with phase := .user}) (fun _ => rfl))) alloc

private theorem growStack_peer {k u : KernelData} {tid : Tid} {trap : Trap} {fails : Bool}
    (other : tid ≠ pid1) (growth : Attempt.growStack? k tid trap fails = some u) : BssStep k u := by
  intro alloc
  unfold Attempt.growStack? at growth
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at growth
  obtain ⟨_, _, task, found, outcome⟩ := growth
  split at outcome <;> try contradiction
  rename_i start count perm kind _
  cases outcome
  have peer : task.space ≠ ⟨0⟩ := (alloc.peers tid task other found).1
  exact ((grow_peer k peer start count perm kind).trans (modifyTask _ tid (fun t => {t with phase := .user}) (fun _ => rfl))) alloc

private theorem trapped_bss {s u : KernelState} {p t trap failing events}
    (ref : KernelData.TaskAt s.external t)
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ task, s.external.task? pid1 = some task ∧ task.process = .namespaceInit)
    (defaulted : ∀ proc, s.external.process? ref.task.process = some proc →
      ∀ signal, Engine.forcedHandler proc ref.task signal = none)
    (step : Engine.trapped p s ref trap failing = .next u events) : BssStep s.external u.external := by
  unfold Engine.trapped at step
  dsimp only [Id.run, bind, pure] at step
  split at step <;> try contradiction
  rename_i proc present
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i signal chosen
  rw [defaulted proc present signal] at step
  exact kill root init step

/-- Every accepted `.run` decision when PID 1 is not running user code preserves PID 1's BSS. -/
theorem run_peer {s u : KernelState} {i es} (idle : ¬ Control.selected s)
    (process : Pid1ProcessFacts s.external) (actions : Files.defaultActions s.external)
    (step : Engine.step P s (.run i) = .next u es) : BssStep s.external u.external := by
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      have other : tid ≠ pid1 := by
        rintro rfl
        refine idle ⟨curr, ?_⟩
        rw [TaskAt.lookup task.toTaskAt]
        simpa using task.user
      -- Walk `Attempt.runRestarting` directly for fixed `tid ≠ pid1`, maintaining `current = some tid` and `BssStep`
      let R (a b : KernelData) : Prop := (a.current = some tid → b.current = some tid ∧ BssStep a b)
      have hR_trans : ∀ {a b c}, R a b → R b c → R a c := fun ab bc hc =>
        let ⟨c1, b1⟩ := ab hc
        let ⟨c2, b2⟩ := bc c1
        ⟨c2, b1.trans b2⟩
      have hR_gen : ∀ (s0 u0 : KernelState) (tsc : BitVec 64) (fault : Bool),
          (letI : X86.Machine.Bindings := attemptBindings Machine.Profile.platform tsc;
            X86.Machine.step s0 (Attempt.translation fault) Attempt.delivery) = some (.next u0) →
          R s0.external u0.external := by
        intro s0 u0 tsc fault hstep hc
        have gen := LinuxUserProofs.Generated.generated_platform_frame s0 u0 tsc fault hstep
        have hc' : u0.external.current = some tid := by
          obtain ⟨⟨b, hch⟩, _⟩ := gen
          rcases hch with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h]
          · exact hc
          · rw [setTask_current]; exact hc
        exact ⟨hc', generated_peer_bss hc other hstep⟩
      have hR_rep : ∀ {k u0 : KernelData} {trap : Trap},
          Attempt.repairWrite? k tid trap = some u0 → R k u0 := by
        intro k u0 trap hrep hc
        have hc' : u0.current = some tid := by
          unfold Attempt.repairWrite? at hrep
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hrep
          obtain ⟨_, _, _, _, _, _, _, _, _, got, eq⟩ := hrep; cases eq
          unfold KernelData.copyFilePage at got
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
          obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got; exact hc
        exact ⟨hc', repairWrite_peer other hrep⟩
      have hR_grow : ∀ {k u0 : KernelData} {trap : Trap} {fails : Bool},
          Attempt.growStack? k tid trap fails = some u0 → R k u0 := by
        intro k u0 trap fails hgr hc
        have hc' : u0.current = some tid := by
          unfold Attempt.growStack? at hgr
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hgr
          obtain ⟨_, _, _, _, outcome⟩ := hgr
          split at outcome <;> try contradiction
          cases outcome
          unfold StackGrowth.grow; split <;> exact hc
        exact ⟨hc', growStack_peer other hgr⟩
      let attState : LinuxUser.Attempt.Result → Option KernelState
        | .completed u0 | .syscall u0 | .trap _ u0 => some u0
        | _ => none
      have hAtt : ∀ {u0 : KernelState},
          (Attempt.run P s task i = .completed u0 ∨ Attempt.run P s task i = .syscall u0 ∨
            ∃ trap, Attempt.run P s task i = .trap trap u0) → R s.external u0.external := by
        intro u0 hfound
        have hdone : attState (Attempt.run P s task i) = some u0 := by
          rcases hfound with h | h | ⟨trap, h⟩ <;> simp [h, attState]
        unfold Attempt.run at hdone
        split at hdone <;> try contradiction
        have hcl : ∀ {s0 u1 : KernelState}, attState (Attempt.classify tid s0) = some u1 → s0 = u1 := by
          intro s0 u1 hf
          unfold Attempt.classify at hf
          repeat' first | exact Option.some.inj hf | contradiction | split at hf
        have hloop : ∀ (fuel : Nat) (s0 : KernelState) (fail : Option Nat) (bits : List Bool),
            attState (Attempt.runRestarting P tid i.tsc i.pageFaultPresent fail (fun _ _ => {}) fuel bits s0) =
              some u0 → R s0.external u0.external := by
          intro fuel
          induction fuel with
          | zero => intro _ _ _ h; simp [Attempt.runRestarting, attState] at h
          | succ fuel ih =>
            intro s0 fail bits h
            rw [Attempt.runRestarting] at h
            split at h <;> try contradiction
            split at h <;> try contradiction
            rename_i after executed
            have first : R s0.external after.external :=
              hR_gen (attemptState s0 bits) after i.tsc i.pageFaultPresent executed
            cases kc : Attempt.classify tid after with
            | reject => simp [kc, attState] at h
            | gap g => simp [kc, attState] at h
            | completed v =>
              have eq := hcl (s0 := after) (u1 := v) (by simp [kc, attState])
              simp only [kc, attState, Option.some.injEq] at h
              exact h ▸ eq ▸ first
            | syscall v =>
              have eq := hcl (s0 := after) (u1 := v) (by simp [kc, attState])
              simp only [kc, attState, Option.some.injEq] at h
              exact h ▸ eq ▸ first
            | trap trap stopped =>
              have eq := hcl (s0 := after) (u1 := stopped) (by simp [kc, attState])
              subst stopped
              rw [kc] at h; dsimp only at h
              split at h
              · rename_i fixed repaired
                exact hR_trans first (hR_trans (hR_rep repaired) (ih _ _ _ h))
              · split at h
                · rename_i fixed grown
                  exact hR_trans first (hR_trans (hR_grow grown) (ih _ _ _ h))
                · exact Option.some.inj h ▸ first
        exact hloop _ s i.failingStackGrowth i.bits hdone
      simp only [user] at step
      cases ran : Attempt.run P s task i with
      | completed next =>
        simp only [ran] at step; cases step
        exact (hAtt (.inl ran) curr).2
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          exact (hAtt (.inr (.inl ran)) curr).2.trans (setTask _ tid _ (Option.get_mem caller.present) rfl)
      | trap fault next =>
        simp only [ran] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          obtain ⟨root, groups, threads⟩ :=
            Files.attempt_processes ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i task (.inr (.inr ⟨fault, ran⟩))
          apply (hAtt (.inr (.inr ⟨fault, ran⟩)) curr).2.trans
          apply trapped_bss ref (root.trans process.rootNamespace) _ _ step
          · obtain ⟨t0, found0, group0, _, _⟩ := process.task
            apply Option.map_eq_some_iff.mp
            rw [threads, found0, Option.map_some, group0]
          · intro p present sig
            have before : s.external.process? ref.task.process = some p := by
              simpa only [KernelData.process?, groups] using present
            rcases actions _ _ before sig with default | ignored
            · simp [Engine.forcedHandler, default]
            · simp [Engine.forcedHandler, ignored]
      | reject | gap => rw [ran] at step; contradiction

/-! ## Network and external reap -/

theorem network {s u : KernelState} {id event es}
    (step : Engine.step P s (.network id event) = .next u es) : BssStep s.external u.external := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  have hsp : u.external.spaces = s.external.spaces := congrArg (fun k => k.external.spaces) view
  have hbk : u.external.backing = s.external.backing := congrArg (fun k => k.external.backing) view
  have hfs : u.external.fileSystem = s.external.fileSystem := congrArg (fun k => k.external.fileSystem) view
  have htk : u.external.tasks = s.external.tasks := congrArg (fun k => k.external.tasks) view
  exact of_tables hsp hbk hfs (fun _ t h => ⟨t, by simpa only [KernelData.task?, htk] using h, rfl⟩)
    (by simp only [KernelData.task?, htk])

/-! ## PID 1's own `copyToUser` outside the written byte range -/

/-- A `copyToUser` executed by PID 1 preserves `Control.gateByte` at every PID-1 BSS address
outside `[addr, addr + bytes.length)` and preserves `PageStep`. -/
theorem copyToUser_parent_outside {h s w} {u : KernelData} {addr a : Nat} {bytes : List UInt8}
    (inv : Invariant installed h s w) (cur : s.external.current = some pid1)
    (written : s.external.copyToUser addr bytes = some u)
    (range : Pid1BssAddress a) (away : ∀ i < bytes.length, a ≠ addr + i) :
    Control.gateByte {s with external := u} a = Control.gateByte s a ∧
      PageStep s.external u := by
  have hpage : PageStep s.external u := PageStep.copyToUser written
  refine ⟨?_, hpage⟩
  have mach := inv.endpoint.refined.machine
  unfold KernelData.copyToUser at written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
  obtain ⟨task, foundTask, spMid, foundSpMid, b', hw, rfl⟩ := written
  have ht : s.external.task? pid1 = some task := by
    simpa [KernelData.currentTask?, cur] using foundTask
  have tsp : task.space = ⟨0⟩ := mach.images.taskSpace task ht
  rw [tsp] at foundSpMid hw
  obtain ⟨sp0, pm0, pb0, hsp0, hmap0, hback0, hkind0, hlow0, _⟩ := bssBacking inv range
  have huniq0 : ∀ q, q ≠ a / BackingStore.pageSize → (sp0.pages[q]?).bind (·.backing) ≠ some pb0 := by
    intro q hne hit
    have atA : (sp0.pages[a / BackingStore.pageSize]?).bind (·.backing) = some pb0 := by
      unfold AddressSpace.mappingAt? AddressSpace.mapping? at hmap0
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmap0
      obtain ⟨d, hd, ⟨_, _, _, rfl⟩⟩ := hmap0
      rw [Std.TreeMap.get?_eq_getElem?] at hd
      rw [hd]; exact hback0
    exact hne ((mach.backingPages sp0 hsp0).unique q (a / BackingStore.pageSize) pb0 hit atA)
  -- Invariant carried across `copyFilePages` on space 0:
  let Inv (k : KernelData) : Prop :=
    ∃ sp, k.space? ⟨0⟩ = some sp ∧ sp.mappingAt? a = some pm0 ∧
      k.tasks = s.external.tasks ∧ k.current = s.external.current ∧ pb0 < k.backing.nextPage ∧
      (∀ off < BackingStore.pageSize, k.backing.read pb0 off = s.external.backing.read pb0 off) ∧
      (∀ q, q ≠ a / BackingStore.pageSize → (sp.pages[q]?).bind (·.backing) ≠ some pb0)
  have hInv0 : Inv s.external := ⟨sp0, hsp0, hmap0, rfl, rfl, hlow0, fun _ _ => rfl, huniq0⟩
  have hInvStep : ∀ {k0 k1 : KernelData} {pg : Nat},
      Inv k0 → k0.copyFilePage ⟨0⟩ pg = some k1 → Inv k1 := by
    intro k0 k1 pg ⟨spA, hspA, hmapA, htkA, hcurA, hlowA, hreadA, huniqA⟩ hgot
    have hread : ∀ off < BackingStore.pageSize, k1.backing.read pb0 off = k0.backing.read pb0 off :=
      fun off hoff => copyFilePage_read_below hgot hlowA hoff
    unfold KernelData.copyFilePage at hgot
    simp only [hspA, Option.bind_eq_bind, Option.bind_some] at hgot
    unfold AddressSpace.copyFilePage at hgot
    split at hgot <;> try contradiction
    rename_i mp hmp
    split at hgot <;> try contradiction
    rename_i bp fp hbp hkindF hstateF
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hgot
    subst k1
    have hnePg : a / BackingStore.pageSize ≠ pg := by
      intro eq
      unfold AddressSpace.mappingAt? at hmapA
      rw [eq] at hmapA
      rw [hmapA] at hmp
      cases Option.some.inj hmp
      rw [hkind0] at hkindF
      cases hkindF
    let spB := spA.setPage pg (AddressSpace.Page.ofMapping {mp with backing := some k0.backing.nextPage, fileState := .copy})
    have hspA' : k0.spaces[(⟨0⟩ : AddressSpaceId)]? = some spA := hspA
    have hspB : ({k0 with backing := (k0.backing.allocate 1).2.copyPage bp k0.backing.nextPage}.modifySpace ⟨0⟩
        (fun sp => sp.setPage pg (AddressSpace.Page.ofMapping {mp with backing := some k0.backing.nextPage, fileState := .copy}))).space? ⟨0⟩ =
        some spB := by
      simp [spB, KernelData.space?, KernelData.modifySpace, Std.TreeMap.getElem?_modify_self, hspA']
    refine ⟨spB, hspB, ?_, htkA, hcurA, Nat.lt_succ_of_lt hlowA,
      fun off hoff => (hread off hoff).trans (hreadA off hoff), ?_⟩
    · simp only [spB, AddressSpace.mappingAt?, AddressSpace.mapping?, AddressSpace.setPage,
        AddressSpace.region?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify]
      rw [ite_eq_right (by simpa using Ne.symm hnePg)]
      exact hmapA
    · intro q hq hit
      change ((spA.pages.modify pg _)[q]?).bind (·.backing) = some pb0 at hit
      rw [Std.TreeMap.getElem?_modify] at hit
      split at hit
      · cases hpg : spA.pages[pg]? with
        | none => simp [hpg] at hit
        | some _ =>
          simp only [hpg, Option.map_some, Option.bind_some] at hit
          exact Nat.ne_of_lt hlowA (Option.some.inj hit).symm
      · exact huniqA q hq hit
  have hInvMid : Inv (s.external.copyFilePages ⟨0⟩ addr bytes.length) := by
    have hgo (n page : Nat) (k : KernelData) (hk : Inv k) :
        Inv (KernelData.copyFilePages.go ⟨0⟩ k page n) := by
      induction n generalizing k page with
      | zero => exact hk
      | succ n ih =>
        simp only [KernelData.copyFilePages.go]
        split <;> try exact hk
        split <;> try exact hk
        split <;> try exact hk
        cases got : k.copyFilePage ⟨0⟩ page with
        | none => exact ih _ _ hk
        | some ch => exact ih _ _ (hInvStep hk got)
    unfold KernelData.copyFilePages
    split
    · exact hInv0
    · exact hgo _ _ s.external hInv0
  obtain ⟨spM, hspM, hmapM, htkM, hcurM, _, hreadM, huniqM⟩ := hInvMid
  have htMid : (s.external.copyFilePages ⟨0⟩ addr bytes.length).task? pid1 = some task := by
    simpa only [KernelData.task?, htkM] using ht
  have foundSpMid' : (s.external.copyFilePages ⟨0⟩ addr bytes.length).space? ⟨0⟩ = some spMid := by
    unfold KernelData.currentSpace? KernelData.currentTask? at foundSpMid
    rw [hcurM, cur, Option.bind_some, htMid, Option.bind_some, tsp] at foundSpMid
    exact foundSpMid
  cases Option.some.inj (hspM.symm.trans foundSpMid')
  -- Now `spMid.writeBytes mid.backing addr bytes = some b'` preserves the byte at `a`!
  have hlocA : LinuxUserProofs.Memory.location spMid a = some (pb0, a % BackingStore.pageSize) :=
    LinuxUserProofs.Memory.location_of_mapping spMid a pm0 pb0 hmapM hback0
  have hbyte : LinuxUserProofs.Memory.byte spMid b' a =
      LinuxUserProofs.Memory.byte spMid (s.external.copyFilePages ⟨0⟩ addr bytes.length).backing a := by
    apply VM.byte_writeBytes_other hw
    intro i hi place hlocX hlocEq
    rw [hlocA] at hlocEq
    obtain rfl : place = (pb0, a % BackingStore.pageSize) := (Option.some.inj hlocEq).symm
    have hne : a ≠ addr + i := away i hi
    unfold LinuxUserProofs.Memory.location AddressSpace.resolve at hlocX
    cases hmX : spMid.mappingAt? (addr + i) with
    | none => simp [hmX] at hlocX
    | some mX =>
      cases hbX : mX.backing with
      | none => simp [hmX, hbX] at hlocX
      | some bpX =>
        simp only [hmX, hbX, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlocX
        obtain ⟨rfl, hmod⟩ := hlocX
        by_cases hdiv : (addr + i) / BackingStore.pageSize = a / BackingStore.pageSize
        · have : addr + i = a := by unfold BackingStore.pageSize at hdiv hmod; omega
          exact hne this.symm
        · unfold AddressSpace.mappingAt? AddressSpace.mapping? at hmX
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmX
          obtain ⟨dX, hdX, ⟨_, _, _, rfl⟩⟩ := hmX
          have hdX' : spMid.pages[(addr + i) / BackingStore.pageSize]? = some dX := by
            simpa [Std.TreeMap.get?_eq_getElem?] using hdX
          exact huniqM _ hdiv (by rw [hdX']; exact hbX)
  have huser : AddressSpace.isUserAddress a = true :=
    decide_eq_true (show a < 2^47 - 4096 by unfold Pid1BssAddress at range; omega)
  have hreadB : b'.read pb0 (a % BackingStore.pageSize) =
      s.external.backing.read pb0 (a % BackingStore.pageSize) := by
    have h1 : b'.read pb0 (a % BackingStore.pageSize) =
        (s.external.copyFilePages ⟨0⟩ addr bytes.length).backing.read pb0 (a % BackingStore.pageSize) := by
      simpa [LinuxUserProofs.Memory.byte, hlocA] using hbyte
    exact h1.trans (hreadM (a % BackingStore.pageSize) (Nat.mod_lt _ (by decide)))
  have htU : ({s.external.copyFilePages ⟨0⟩ addr bytes.length with backing := b'} : KernelData).task? pid1 = some task := htMid
  have hspU : ({s.external.copyFilePages ⟨0⟩ addr bytes.length with backing := b'} : KernelData).space? ⟨0⟩ = some spMid := foundSpMid'
  unfold Control.gateByte
  simp only [bind, Option.bind, ht, htU, tsp, hsp0, hspU, huser, ite_true]
  by_cases ok : pm0.permissions.allows .read = true
  · simp only [AddressSpace.readByte?, AddressSpace.resolve, bind, Option.bind,
      hmap0, hmapM, hback0, Option.map_some, ok, ite_true]
    exact congrArg some hreadB
  · simp [AddressSpace.readByte?, AddressSpace.resolve, bind, Option.bind,
      hmap0, hmapM, hback0, Option.map_some, ok]

/-! ## Additional `BssStep` primitives for syscalls -/

theorem trigger {s u : KernelState} {file answers es}
    (step : Engine.step P s (.trigger file answers) = .next u es) :
    BssStep s.external u.external := by
  rcases VM.engine_trigger_every P s file answers with rej | ⟨_, _, _, _, _, _, _, ran, _⟩
  · rw [rej] at step; contradiction
  · obtain ⟨rfl, _⟩ := Step.Result.next.inj (step.symm.trans ran)
    exact of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl

theorem reapExternal {s u : KernelState} {pid es}
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    BssStep s.external u.external := by
  simp only [Engine.step] at step
  split at step
  · contradiction
  · cases got : s.external.reapExternal pid with
    | none => simp [got] at step
    | some next =>
      simp only [got] at step
      cases step
      unfold KernelData.reapExternal at got
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
      obtain ⟨_, _, _, _, rfl⟩ := got
      have htasks : TaskSpaceOrigins s.external (s.external.reapProcess pid) := by
        intro tid t found
        simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_map] at found
        obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
        refine ⟨old, was, ?_⟩
        split <;> first | rfl | split <;> rfl
      have hpid1 : ((s.external.reapProcess pid).task? pid1).map Task.space =
          (s.external.task? pid1).map Task.space := by
        simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_map]
        cases s.external.tasks[pid1]? with
        | none => rfl
        | some old =>
          simp only [Option.map_some, Option.some.injEq]
          split <;> first | rfl | split <;> rfl
      exact of_tables rfl rfl rfl htasks hpid1

/-- `copyFilePage` on ANY space (including space 0) preserves `BssStep` whenever PID 1's BSS
mappings are `.privateAnonymous`. -/
theorem copyFilePage_any {k u : KernelData} {slot : AddressSpaceId} {page : Nat}
    (bssAnon : ∀ sp addr m, k.space? ⟨0⟩ = some sp → Pid1BssAddress addr →
      sp.mappingAt? addr = some m → m.kind = .privateAnonymous)
    (got : k.copyFilePage slot page = some u) : BssStep k u := by
  by_cases peer : slot ≠ ⟨0⟩
  · exact copyFilePage_peer peer got
  · have hzero : slot = ⟨0⟩ := Classical.not_not.mp peer
    subst hzero
    intro alloc
    have pf := PageStep.copyFilePage got alloc
    have hread : ∀ pb, ProtectedPage k pb → ∀ off < BackingStore.pageSize,
        u.backing.read pb off = k.backing.read pb off :=
      fun pb prot off hoff => copyFilePage_read_below got prot.2.1 hoff
    unfold KernelData.copyFilePage at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
    obtain ⟨sp0, hsp0, ⟨mp, b1⟩, hrep, rfl⟩ := got
    unfold AddressSpace.copyFilePage at hrep
    split at hrep <;> try contradiction
    rename_i mapping hmap
    split at hrep <;> try contradiction
    rename_i bp fp _ hkindF _
    cases hrep
    have hsp0' : k.spaces[(⟨0⟩ : AddressSpaceId)]? = some sp0 := hsp0
    refine BssFrame.of_pageFrame alloc ?_ rfl hread pf
    intro addr range
    simp only [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify_self, hsp0', Option.map_some, Option.bind_some]
    have hne : addr / BackingStore.pageSize ≠ page := by
      intro eq
      cases hm : sp0.mappingAt? addr with
      | none =>
        unfold AddressSpace.mappingAt? at hm
        rw [eq, hmap] at hm; cases hm
      | some m =>
        have hk := bssAnon sp0 addr m hsp0 range hm
        unfold AddressSpace.mappingAt? at hm
        rw [eq, hmap] at hm
        cases Option.some.inj hm
        rw [hkindF] at hk; cases hk
    simp only [AddressSpace.mappingAt?, AddressSpace.mapping?, AddressSpace.setPage,
      AddressSpace.region?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify]
    rw [ite_eq_right (by simpa using Ne.symm hne)]

private theorem space_modify {k : KernelData} {slot id : AddressSpaceId}
    {f : AddressSpace → AddressSpace} {sp' : AddressSpace}
    (found : (k.modifySpace slot f).space? id = some sp') :
    (slot = id ∧ ∃ sp, k.space? id = some sp ∧ sp' = f sp) ∨ (slot ≠ id ∧ k.space? id = some sp') := by
  change (k.spaces.modify slot f)[id]? = some sp' at found
  rw [Std.TreeMap.getElem?_modify] at found
  split at found
  · rename_i equal
    have eq : slot = id := by simpa using equal
    subst eq
    obtain ⟨prior, hp, rfl⟩ := Option.map_eq_some_iff.mp found
    exact .inl ⟨rfl, prior, hp, rfl⟩
  · rename_i differs
    exact .inr ⟨fun eq => differs (by simp [eq]), found⟩

/-- `failedStore` on any task preserves `BssStep` whenever PID 1's BSS mappings are
`.privateAnonymous`. -/
theorem failedStore_any (k : KernelData) (addr n : Nat)
    (bssAnon : ∀ sp a m, k.space? ⟨0⟩ = some sp → Pid1BssAddress a →
      sp.mappingAt? a = some m → m.kind = .privateAnonymous) :
    BssStep k (k.failedStore addr n) := by
  unfold KernelData.failedStore
  cases htask : k.currentTask? with
  | none => exact .refl _
  | some task =>
    dsimp only
    split
    · exact .refl _
    · split
      · exact .refl _
      · intro alloc
        suffices h : ∀ (l : List Nat) (cur : KernelData),
            BssStep k cur →
            (∀ sp' a m, cur.space? ⟨0⟩ = some sp' → Pid1BssAddress a →
              sp'.mappingAt? a = some m → m.kind = .privateAnonymous) →
            BssFrame k (l.foldl (fun state page => (state.copyFilePage task.space page).getD state) cur) from
          h _ k (.refl k) bssAnon
        intro l
        induction l with
        | nil => intro cur hstep _; exact hstep alloc
        | cons pg rest ih =>
          intro cur hstep hanon
          rw [List.foldl_cons]
          cases hcf : cur.copyFilePage task.space pg with
          | none => exact ih cur hstep hanon
          | some nxt =>
            have step1 : BssStep cur nxt := copyFilePage_any hanon hcf
            refine ih nxt (hstep.trans step1) ?_
            intro sp' a m hsp' range hm'
            have eq := (step1 (hstep alloc).allocKept).bssMap a range
            rw [hsp', Option.bind_some, hm'] at eq
            cases hcur : cur.space? ⟨0⟩ with
            | none => rw [hcur, Option.bind_none] at eq; cases eq
            | some spCur =>
              rw [hcur, Option.bind_some] at eq
              exact hanon spCur a m hcur range eq.symm

theorem unmapPages_peer (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (start count : Nat) : BssStep k (k.unmapPages id start count) := by
  intro alloc
  have hsp0 : (k.unmapPages id start count).space? ⟨0⟩ = k.space? ⟨0⟩ :=
    TwoProcessFrame.modifySpace_peer k peer _
  refine BssFrame.of_pageFrame alloc (fun _ _ => by rw [hsp0]) rfl (fun _ _ _ _ => rfl) ?_
  refine ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem, ?_, ?_⟩
  · intro sid sp' found q p hit
    rcases space_modify found with ⟨rfl, sp, hsp, rfl⟩ | ⟨_, hsp⟩
    · by_cases hzero : count = 0
      · simp [AddressSpace.unmapPages, hzero] at hit
        exact .inl ⟨sp, q, hsp, hit⟩
      · simp only [AddressSpace.unmapPages, beq_iff_eq, hzero, ite_false,
          Std.TreeMap.getElem?_filter'] at hit
        cases hq : sp.pages[q]? with
        | none => simp [hq] at hit
        | some d =>
          simp only [hq, Option.filter_some] at hit
          split at hit <;> try simp at hit
          exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
    · exact .inl ⟨sp', q, hsp, hit⟩
  · intro addr pb page
    exact .inl ⟨addr, page.of_parent_space hsp0.symm⟩

theorem splitRange_peer (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (start count : Nat) : BssStep k (k.modifySpace id (·.splitRange start count)) := by
  intro alloc
  have hsp0 : (k.modifySpace id (·.splitRange start count)).space? ⟨0⟩ = k.space? ⟨0⟩ :=
    TwoProcessFrame.modifySpace_peer k peer _
  refine BssFrame.of_pageFrame alloc (fun _ _ => by rw [hsp0]) rfl (fun _ _ _ _ => rfl) ?_
  refine ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem, ?_, ?_⟩
  · intro sid sp' found q p hit
    rcases space_modify found with ⟨rfl, sp, hsp, rfl⟩ | ⟨_, hsp⟩
    · have hp : (sp.splitRange start count).pages = sp.pages := by
        unfold AddressSpace.splitRange AddressSpace.splitAt
        repeat' first | rfl | split
      rw [hp] at hit
      exact .inl ⟨sp, q, hsp, hit⟩
    · exact .inl ⟨sp', q, hsp, hit⟩
  · intro addr pb page
    exact .inl ⟨addr, page.of_parent_space hsp0.symm⟩

theorem protectPages_peer (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (start count : Nat) (perm : AddressSpace.Permissions) :
    BssStep k (k.modifySpace id (·.protectPages start count perm)) := by
  intro alloc
  have hsp0 : (k.modifySpace id (·.protectPages start count perm)).space? ⟨0⟩ = k.space? ⟨0⟩ :=
    TwoProcessFrame.modifySpace_peer k peer _
  refine BssFrame.of_pageFrame alloc (fun _ _ => by rw [hsp0]) rfl (fun _ _ _ _ => rfl) ?_
  refine ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem, ?_, ?_⟩
  · intro sid sp' found q p hit
    rcases space_modify found with ⟨rfl, sp, hsp, rfl⟩ | ⟨_, hsp⟩
    · have hp : (sp.protectPages start count perm).pages = sp.pages := by
        unfold AddressSpace.protectPages AddressSpace.modifyRegions AddressSpace.splitAt
        dsimp only
        repeat' first | rfl | split
      rw [hp] at hit
      exact .inl ⟨sp, q, hsp, hit⟩
    · exact .inl ⟨sp', q, hsp, hit⟩
  · intro addr pb page
    exact .inl ⟨addr, page.of_parent_space hsp0.symm⟩

theorem programBreak_peer (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (brk : AddressSpace.ProgramBreak) :
    BssStep k (k.modifySpace id fun sp => {sp with programBreak := brk}) := by
  intro alloc
  have hsp0 : (k.modifySpace id fun sp => {sp with programBreak := brk}).space? ⟨0⟩ = k.space? ⟨0⟩ :=
    TwoProcessFrame.modifySpace_peer k peer _
  refine BssFrame.of_pageFrame alloc (fun _ _ => by rw [hsp0]) rfl (fun _ _ _ _ => rfl) ?_
  refine ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem, ?_, ?_⟩
  · intro sid sp' found q p hit
    rcases space_modify found with ⟨rfl, sp, hsp, rfl⟩ | ⟨_, hsp⟩
    · exact .inl ⟨sp, q, hsp, hit⟩
    · exact .inl ⟨sp', q, hsp, hit⟩
  · intro addr pb page
    exact .inl ⟨addr, page.of_parent_space hsp0.symm⟩

theorem mapFreshPages_peer (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (start count : Nat) (perm : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind := .privateAnonymous) (down : Bool := false) :
    BssStep k (k.mapFreshPages id start count perm kind down) := by
  intro alloc
  have hsp0 : (k.mapFreshPages id start count perm kind down).space? ⟨0⟩ = k.space? ⟨0⟩ := by
    unfold KernelData.mapFreshPages
    exact TwoProcessFrame.modifySpace_peer _ peer _
  have hread : ∀ pb, ProtectedPage k pb → ∀ off < BackingStore.pageSize,
      (k.mapFreshPages id start count perm kind down).backing.read pb off = k.backing.read pb off := by
    intro pb prot off hoff
    unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate
      BackingStore.allocate KernelData.modifySpace
    dsimp only
    exact VM.read_clearPages_outside {k.backing with nextPage := k.backing.nextPage + count}
      k.backing.nextPage count pb off hoff (by have := prot.2.1; omega)
  refine BssFrame.of_pageFrame alloc (fun _ _ => by rw [hsp0]) rfl hread ?_
  have hnext : (k.mapFreshPages id start count perm kind down).backing.nextPage =
      k.backing.nextPage + count := by
    unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate
      BackingStore.allocate KernelData.modifySpace
    rfl
  refine ⟨by rw [hnext]; exact Nat.le_add_right _ _, fun _ t h => ⟨t, h, rfl⟩,
    fun _ mem => .inl mem, ?_, ?_⟩
  · intro sid sp' found q p hit
    unfold KernelData.mapFreshPages at found
    rcases space_modify found with ⟨rfl, sp, hsp, rfl⟩ | ⟨_, hsp⟩
    · by_cases hzero : count = 0
      · subst hzero
        simp [AddressSpace.mapPages, AddressSpace.mapRegion] at hit
        exact .inl ⟨sp, q, hsp, hit⟩
      · unfold AddressSpace.mapPages at hit
        rw [VM.mapRegion_pages _ _ _ _ hzero] at hit
        split at hit
        · rename_i inside
          have fresh : k.backing.nextPage + (q - start) = p := Option.some.inj hit
          have width : q - start < count := by
            have := inside.2; change q < start + count at this; omega
          exact .inr (.inr ⟨by rw [← fresh]; exact Nat.le_add_right _ _,
            by rw [← fresh, hnext]; exact Nat.add_lt_add_left width _⟩)
        · exact .inl ⟨sp, q, hsp, hit⟩
    · exact .inl ⟨sp', q, hsp, hit⟩
  · intro addr pb page
    exact .inl ⟨addr, page.of_parent_space hsp0.symm⟩

end BssStep

end ProvableZdr.Gate.Proof
