import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerGrowth
import ProvableZdr.Gate.Proof.Machine.ProcessExitCleanup
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Retain
import ProvableZdr.Gate.Proof.Machine.PrefixTransfers
import ProvableZdr.Gate.Proof.Machine.ChildExecve
import ProvableZdr.Gate.Proof.Machine.ChildReply
import ProvableZdr.Gate.LinuxLemmas.ExecveGrowth
import ProvableZdr.Gate.LinuxLemmas.LayoutImage

/-!
# `AvoidRel` and `BssStep` for `exit_group`, `execve`, `advanceExit`, and `Decision.reply`

Completes the kernel-level preservation suite across all 30 syscalls in `childReplyNumbers` plus
`advanceExit`, `notifyParent`, and `completeSyscall`:
* `BssStep.retainBacking` and `releaseDeparted_peer` (using the BSS-mapped witness in `ProtectedPage`);
* `layout_image_spec` for `Loader.Layout.image`;
* `PrefixSyscalls.advanceExit`, `PrefixSyscalls.exit_group` (231), and `PrefixSyscalls.execve` (59);
* `AvoidRel.notifyParent`, `AvoidRel.completeSyscall`, `AvoidRel.reply`, and **`BssStep.reply_peer`**.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls CallSetup
open KCur PrefixTransfers

/-! ## `PrefixData.peer_space_ne_zero` and `KernelData.retainBacking` -/

theorem PrefixData.peer_space_ne_zero {k : KernelData} (pk : PrefixData k)
    {tid : Tid} {task : Task} (hne : tid ≠ pid1) (found : k.task? tid = some task) :
    task.space ≠ ⟨0⟩ := by
  obtain ⟨sp0, pm0, pb0, hsp0, hmap0, hback0, hkind0, hwr0, _, _⟩ :=
    pk.bssValid.bssMapping 0x408000 (by unfold Pid1BssAddress; omega)
  obtain ⟨homit, _⟩ := pk.peerPages.1 sp0 0x408000 pm0 pb0 hsp0 hmap0 hkind0 hwr0 hback0
  exact (homit.peer tid task hne found).1

namespace PrefixExitExec

private abbrev exitRetain : KernelData → KernelData :=
  privconst% LinuxUser.ProcessExit LinuxUser.KernelData.retainBacking

theorem bssStep_retainBacking (k : KernelData) : BssStep k (exitRetain k) := by
  have hfields : (exitRetain k).spaces = k.spaces ∧ (exitRetain k).fileSystem = k.fileSystem ∧
      (exitRetain k).tasks = k.tasks ∧ (exitRetain k).backing.nextPage = k.backing.nextPage := by
    unfold exitRetain
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.ProcessExit `LinuxUser.KernelData.retainBacking))))
    exact ⟨rfl, rfl, rfl, rfl⟩
  intro alloc
  refine BssFrame.of_pageFrame alloc (fun _ _ => by simp only [KernelData.space?, hfields.1])
    (by simp only [KernelData.task?, hfields.2.2.1]) ?_
    (PageFrame.of_tables hfields.1 hfields.2.1
      (fun _ t h => ⟨t, by simpa only [KernelData.task?, hfields.2.2.1] using h, rfl⟩)
      (by rw [hfields.2.2.2]; exact Nat.le_refl _))
  intro pb prot off hoff
  obtain ⟨_, _, _, a, pm, _, hmap0, hback0⟩ := prot
  obtain ⟨sp, hsp, hmap⟩ := Option.bind_eq_some_iff.mp hmap0
  exact KernelFrame.retain_referenced_read (.of_mapping hsp hmap hback0) hoff

theorem avoid_retainBacking (P : Nat → Prop) (k : KernelData) :
    AvoidRel P k (exitRetain k) ∧ Space0Layout k (exitRetain k) ∧ SideKept k (exitRetain k) := by
  have hf : (exitRetain k).spaces = k.spaces ∧ (exitRetain k).tasks = k.tasks ∧
      (exitRetain k).processes = k.processes ∧ (exitRetain k).openFiles = k.openFiles ∧
      (exitRetain k).sockets = k.sockets ∧ (exitRetain k).drivers.kvm = k.drivers.kvm ∧
      (exitRetain k).pendingExecs = k.pendingExecs ∧ (exitRetain k).fileSystem = k.fileSystem ∧
      (exitRetain k).hostFacts = k.hostFacts ∧ (exitRetain k).backing.nextPage = k.backing.nextPage := by
    unfold exitRetain
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.ProcessExit `LinuxUser.KernelData.retainBacking))))
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨AvoidRel.of_bss (fun _ => bssStep_retainBacking k)
      (fun pk pid p h => pk.defaultActions pid p (by simpa only [KernelData.process?, hf.2.2.1] using h))
      (fun pk i t h => pk.seccomp i t (by simpa only [KernelData.task?, hf.2.1] using h))
      (fun pk i t h => pk.rseq i t (by simpa only [KernelData.task?, hf.2.1] using h))
      (fun pk i t h => pk.noNotify i t (by simpa only [KernelData.task?, hf.2.1] using h))
      (fun pk => hf.2.2.2.2.2.2.1 ▸ pk.noPendingExecs)
      (fun pk i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, hf.2.1] using h))
      (fun pk i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, hf.2.1] using h))
      (fun pk i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, hf.2.1] using h))
      (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, hf.2.1] using h))
      (fun pk id s h => pk.sockets id s (by simpa only [KernelData.socket?, hf.2.2.2.2.1] using h))
      (fun pk => ⟨fun i f h => pk.noKvm.files i f (by simpa only [hf.2.2.2.1] using h),
        by rw [hf.2.2.2.2.2.1]; exact pk.noKvm.vms⟩)
      (fun pk => pk.bssValid.of_sameSpace0 (by simp only [KernelData.space?, hf.1])
        (fun t h => pk.bssValid.pid1Space t (by simpa only [KernelData.task?, hf.2.1] using h))
        (by rw [hf.2.2.2.2.2.2.2.2.2]; exact Nat.le_refl _)),
    Space0Layout.of_sameSpace0 (by simp only [KernelData.space?, hf.1]),
    SideKept.of_same (congrArg FileSystem.metadata hf.2.2.2.2.2.2.2.1) hf.2.1 hf.2.2.1 hf.2.2.2.2.2.2.2.2.1⟩

/-! ## `releaseDeparted` for a peer task (`task.space ≠ ⟨0⟩`) -/

private theorem eraseSpace_peer (P : Nat → Prop) (k : KernelData) {id : AddressSpaceId}
    (hpeer : id ≠ ⟨0⟩) :
    AvoidRel P k { k with spaces := k.spaces.erase id } ∧
    Space0Layout k { k with spaces := k.spaces.erase id } ∧
    SideKept k { k with spaces := k.spaces.erase id } := by
  have hsp0 : ({ k with spaces := k.spaces.erase id } : KernelData).space? ⟨0⟩ = k.space? ⟨0⟩ := by
    simp only [KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
    rw [ite_eq_right (fun eq => hpeer (Std.LawfulEqCmp.eq_of_compare eq))]
  refine ⟨AvoidRel.of_bss (fun _ => fun alloc =>
      BssFrame.of_pageFrame alloc (fun _ _ => by rw [hsp0]) rfl (fun _ _ _ _ => rfl)
        ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem,
          fun sid sp found q _ hit => by
            change (k.spaces.erase id)[sid]? = some sp at found
            rw [Std.TreeMap.getElem?_erase] at found
            split at found
            · cases found
            · exact .inl ⟨sp, q, found, hit⟩,
          fun addr _ pg => .inl ⟨addr, pg.of_parent_space hsp0.symm⟩⟩)
      (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
      (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
      (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
      (fun pk => pk.sockets) (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
      (fun pk => pk.bssValid.of_sameSpace0 hsp0 pk.bssValid.pid1Space (Nat.le_refl _)),
    Space0Layout.of_sameSpace0 hsp0,
    SideKept.of_same⟩

private structure RelKeep (P : Nat → Prop) (k g : KernelData) : Prop where
  avoid : AvoidRel P k g
  side : SideKept k g
  layout : Space0Layout k g
  tasks : g.tasks = k.tasks
  processes : g.processes = k.processes
  current : g.current = k.current

private theorem RelKeep.of_plain {P : Nat → Prop} {k g : KernelData} (h : RelKeep P k g)
    (u : KernelData)
    (sp : u.spaces = g.spaces := by rfl) (bk : u.backing = g.backing := by rfl)
    (fs : u.fileSystem = g.fileSystem := by rfl) (tk : u.tasks = g.tasks := by rfl)
    (pr : u.processes = g.processes := by rfl) (cu : u.current = g.current := by rfl)
    (of : u.openFiles = g.openFiles := by rfl) (sk : u.sockets = g.sockets := by rfl)
    (kv : u.drivers.kvm = g.drivers.kvm := by rfl) (pe : u.pendingExecs = g.pendingExecs := by rfl)
    (hf : u.hostFacts = g.hostFacts := by rfl) : RelKeep P k u :=
  ⟨h.avoid.trans (AvoidRel.of_same sp bk fs tk pr pe sk of kv),
   h.side.trans (SideKept.of_same (congrArg FileSystem.metadata fs) tk pr hf),
   h.layout.trans (Space0Layout.of_sameSpace0 (by simp only [KernelData.space?, sp])),
   tk.trans h.tasks, pr.trans h.processes, cu.trans h.current⟩

private theorem RelKeep.eraseSpace {P : Nat → Prop} {k g : KernelData} (h : RelKeep P k g)
    {id : AddressSpaceId} (hpeer : id ≠ ⟨0⟩) :
    RelKeep P k { g with spaces := g.spaces.erase id } :=
  let ⟨av, ly, sd⟩ := eraseSpace_peer P g hpeer
  ⟨h.avoid.trans av, h.side.trans sd, h.layout.trans ly, h.tasks, h.processes, h.current⟩

private theorem RelKeep.retain {P : Nat → Prop} {k g : KernelData} (h : RelKeep P k g) :
    RelKeep P k (exitRetain g) := by
  obtain ⟨av, ly, sd⟩ := avoid_retainBacking P g
  have hf : (exitRetain g).tasks = g.tasks ∧ (exitRetain g).processes = g.processes ∧
      (exitRetain g).current = g.current := by
    unfold exitRetain
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.ProcessExit `LinuxUser.KernelData.retainBacking))))
    exact ⟨rfl, rfl, rfl⟩
  exact ⟨h.avoid.trans av, h.side.trans sd, h.layout.trans ly,
    hf.1.trans h.tasks, hf.2.1.trans h.processes, hf.2.2.trans h.current⟩

/-- The release of one description on lean-x86, a pure `KernelData` function
(`KernelData.releaseOpenFile_eq`): `releasedFileResources`, then the erase of the released
description's socket. -/
private theorem RelKeep.release {P : Nat → Prop} {k g : KernelData} (pk : PrefixData k)
    (h : RelKeep P k g) (file : OpenFileId) : RelKeep P k (g.releaseOpenFile file) := by
  have pg := h.avoid.prefixData pk
  have kept := KernelData.releaseOpenFile_kept pg.noKvm file
  have hx : (g.releaseOpenFile file).pendingExecs = g.pendingExecs ∧
      (g.releaseOpenFile file).hostFacts = g.hostFacts := by
    have base : (VM.releasedFileResources g file).pendingExecs = g.pendingExecs ∧
        (VM.releasedFileResources g file).hostFacts = g.hostFacts := by
      simp only [VM.releasedFileResources, VM.releaseDriver_noKvm pg.noKvm file]
      unfold KernelData.dropUnopenedPipes; dsimp only
      repeat' split
      all_goals first
        | exact ⟨rfl, rfl⟩
        | simp [KernelData.notifyPipeReaders, KernelData.notifyPipeWriters, KernelData.notifyReady]
    rw [KernelData.releaseOpenFile_eq]
    split
    · exact ⟨rfl, rfl⟩
    · split <;> exact base
  refine ⟨h.avoid.trans (AvoidRel.of_bss (fun _ => BssStep.of_tables kept.spaces kept.backing
        kept.fileSystem
        (fun _ t ht => ⟨t, by simpa only [KernelData.task?, kept.tasks] using ht, rfl⟩)
        (by simp only [KernelData.task?, kept.tasks]))
      (fun pk' pid p hp => pk'.defaultActions pid p (by simpa only [KernelData.process?, kept.processes] using hp))
      (fun pk' i t ht => pk'.seccomp i t (by simpa only [KernelData.task?, kept.tasks] using ht))
      (fun pk' i t ht => pk'.rseq i t (by simpa only [KernelData.task?, kept.tasks] using ht))
      (fun pk' i t ht => pk'.noNotify i t (by simpa only [KernelData.task?, kept.tasks] using ht))
      (fun pk' => hx.1 ▸ pk'.noPendingExecs)
      (fun pk' i t ht => pk'.noExecPhase i t (by simpa only [KernelData.task?, kept.tasks] using ht))
      (fun pk' i t c a' ht => pk'.noStarting i t c a' (by simpa only [KernelData.task?, kept.tasks] using ht))
      (fun pk' i t e w ht => pk'.waits i t e w (by simpa only [KernelData.task?, kept.tasks] using ht))
      (fun pk' t ht => pk'.pid1Settled t (by simpa only [KernelData.task?, kept.tasks] using ht))
      (fun pk' id sk hsk => pk'.sockets id sk (KernelData.releaseOpenFile_socket? hsk))
      (fun _ => kept.noKvm)
      (fun pk' => pk'.bssValid.of_sameSpace0 (by simp only [KernelData.space?, kept.spaces])
        (fun t ht => pk'.bssValid.pid1Space t (by simpa only [KernelData.task?, kept.tasks] using ht))
        (by rw [kept.backing]; exact Nat.le_refl _))),
    h.side.trans (SideKept.of_same (congrArg FileSystem.metadata kept.fileSystem) kept.tasks
      kept.processes hx.2),
    h.layout.trans (Space0Layout.of_sameSpace0 (by simp only [KernelData.space?, kept.spaces])),
    kept.tasks.trans h.tasks, kept.processes.trans h.processes, kept.current.trans h.current⟩

set_option maxHeartbeats 1600000 in
/-- `KernelData.releaseDeparted_one_rec` with the final backing update as exit's
`retainBacking` itself (`AvoidRel` holds for that update, not for any backing pages). -/
private theorem releaseDeparted_retain_rec (Q : KernelData → Prop) {s u : KernelData} {task : Task}
    (start : Q s)
    (erase : ∀ k sp ft fs, Q k → (sp = k.spaces ∨ sp = k.spaces.erase task.space) →
      Q {k with spaces := sp, fileTables := ft, fsContexts := fs})
    (release : ∀ k file, Q k → Q (k.releaseOpenFile file))
    (time : ∀ k t, Q k → Q {k with time := t})
    (retain : ∀ k, Q k → Q (exitRetain k))
    (ran : s.releaseDeparted [task] = .ok u) : Q u := by
  have checked (k : KernelData) (file : OpenFileId) (h : Q k) :
      KernelData.DepartedFold.Holds Q (k.releaseOpenFileChecked file) := by
    intro v ok
    obtain ⟨-, rfl⟩ := KernelData.releaseOpenFileChecked_ok ok
    exact release k file h
  apply (show KernelData.DepartedFold.Holds Q (s.releaseDeparted [task]) from ?_) u ran
  unfold KernelData.releaseDeparted
  simp only [List.forIn_cons, List.forIn_nil]
  repeat' first
    | assumption
    | (apply checked <;> assumption)
    | exact release _ _ (by assumption)
    | exact erase _ _ _ _ (by assumption) (by first | exact .inl rfl | exact .inr rfl)
    | exact retain _ (time _ _ (by assumption))
    | exact time _ _ (by assumption)
    | apply KernelData.DepartedFold.holdsThrow
    | apply KernelData.DepartedFold.holdsThrowBind
    | (refine KernelData.DepartedFold.holdsLoop _ ?_ (fun item acc h => ?_))
    | (refine KernelData.DepartedFold.holdsBind ?_ (fun result h => ?_))
    | apply KernelData.DepartedFold.holdsPure
    | dsimp only
    | split

/-- `KernelData.releaseDeparted [task]` for a peer task (`task.space ≠ ⟨0⟩`) preserves `AvoidRel P`,
`SideKept`, `Space0Layout`, `tasks`, `processes`, and `current`. -/
theorem releaseDeparted_peer {P : Nat → Prop} {k u : KernelData} {task : Task}
    (pk : PrefixData k) (hspNe : task.space ≠ ⟨0⟩)
    (ran : k.releaseDeparted [task] = .ok u) :
    AvoidRel P k u ∧ SideKept k u ∧ Space0Layout k u ∧
    u.tasks = k.tasks ∧ u.processes = k.processes ∧ u.current = k.current := by
  have kept : RelKeep P k u := releaseDeparted_retain_rec (RelKeep P k)
    ⟨.refl P _, .refl _, .refl _, rfl, rfl, rfl⟩
    (fun g sp ft fs h esp => by
      rcases esp with rfl | rfl
      · exact h.of_plain _
      · exact (h.eraseSpace hspNe).of_plain _)
    (fun g file h => h.release pk file)
    (fun g t h => h.of_plain _)
    (fun g h => h.retain)
    ran
  exact ⟨kept.avoid, kept.side, kept.layout, kept.tasks, kept.processes, kept.current⟩

/-- A lifted release fails only with a gap. -/
private theorem run_liftM_gap_error {α : Type} {x : Except String α} {ctx : Context} {e : Stop}
    (ran : (liftM (Except.mapError Stop.gap x) : SysM α).run ctx = .error e) : ∃ r, e = .gap r := by
  cases x with
  | error r => cases ran; exact ⟨r, rfl⟩
  | ok a => cases ran

/-! ## `Loader.Layout.image` specification and exec image installation -/

private structure ImageInv (orig : BackingStore) (img : Loader.Image) : Prop where
  cursor : orig.nextPage ≤ img.backing.nextPage
  readBelow : ∀ pb off, pb < orig.nextPage → off < BackingStore.pageSize →
    img.backing.read pb off = orig.read pb off
  pagesAbove : ∀ (q p : Nat), Option.bind (img.space.pages[q]?) AddressSpace.Page.backing = some p → orig.nextPage ≤ p
  pagesBelow : ∀ (q p : Nat), Option.bind (img.space.pages[q]?) AddressSpace.Page.backing = some p → p < img.backing.nextPage

/-- lean-x86's image, with or without an interpreter (`LinuxLemmas.Layout.image_backing`). -/
private theorem layout_image_spec (l : Loader.Layout) (exe : Loader.Executable)
    (input : Loader.Input) (choice : Loader.Choice) (backing : BackingStore) (file : Option FileId)
    (interpreter : Option Loader.Interpreter) :
    ImageInv backing (l.image exe input choice backing file interpreter) :=
  let ⟨cursor, readBelow, above, below⟩ :=
    LinuxLemmas.Layout.image_backing l exe input choice backing file interpreter
  ⟨cursor, readBelow, above, below⟩

private theorem installExecImage_avoid {P : Nat → Prop} {k : KernelData}
    {leader : Tid} {pid : ProcessId} {filesId : FileTableId} {spaceId : AddressSpaceId}
    {task : Task} {group : Process} {files : FileTable}
    {l : Loader.Layout} {exe : Loader.Executable} {input : Loader.Input}
    {choice : Loader.Choice} {file : FileId} {interpreter : Option Loader.Interpreter}
    (hnePid1 : leader ≠ pid1) (hneSp0 : spaceId ≠ ⟨0⟩)
    (hph : task.phase = .user) (hsec : task.seccompFilters = [])
    (hrseq : task.rseq = none) (hnot : task.rseqNotify = false)
    (hsp : task.space = spaceId)
    (hact : ∀ sig, (group.action sig).handler = Signal.SIG_DFL ∨
      (group.action sig).handler = Signal.SIG_IGN) :
    let built := l.image exe input choice k.backing (some file) interpreter
    let u : KernelData := { k with
      backing := built.backing
      tasks := k.tasks.insert leader task
      processes := k.processes.insert pid group
      fileTables := k.fileTables.insert filesId files
      spaces := k.spaces.insert spaceId built.space }
    AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  dsimp only
  let built := l.image exe input choice k.backing (some file) interpreter
  let u : KernelData := { k with
    backing := built.backing
    tasks := k.tasks.insert leader task
    processes := k.processes.insert pid group
    fileTables := k.fileTables.insert filesId files
    spaces := k.spaces.insert spaceId built.space }
  have himg := layout_image_spec l exe input choice k.backing (some file) interpreter
  have hsp0 : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
    simp only [u, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    rw [ite_eq_right (fun eq => hneSp0 (Std.LawfulEqCmp.eq_of_compare eq))]
  have htkPid1 : u.task? pid1 = k.task? pid1 := by
    simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq]
    rw [ite_eq_right (fun eq => hnePid1 eq)]
  have hbuiltOmit : ∀ pb, pb < k.backing.nextPage → OmitsBacking built.space pb :=
    fun pb hlt q hit => Nat.not_le_of_lt hlt (himg.pagesAbove q pb hit)
  have hbss : BssStep k u := by
    intro alloc
    have halloc : PageAlloc u := by
      refine ⟨fun sp found q p hit => Nat.lt_of_lt_of_le (alloc.parent sp (hsp0 ▸ found) q p hit) himg.cursor,
        fun tid t hne ht => ⟨?_, fun sp found q p hit => ?_⟩,
        fun p hp => Nat.lt_of_lt_of_le (alloc.files p hp) himg.cursor,
        fun addr pb hpg => alloc.apart addr pb (hpg.of_parent_space hsp0.symm)⟩
      · simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq] at ht
        split at ht
        · cases Option.some.inj ht; exact hsp ▸ hneSp0
        · exact (alloc.peers tid t hne (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht)).1
      · simp only [u, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
        split at found
        · cases Option.some.inj found
          exact himg.pagesBelow q p hit
        · rename_i hneSp
          simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq] at ht
          split at ht
          · cases Option.some.inj ht
            exact (hneSp (by simp [hsp])).elim
          · exact Nat.lt_of_lt_of_le ((alloc.peers tid t hne
              (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht)).2
              sp (by simpa only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] using found) q p hit) himg.cursor
    have hpeerOmit : peerOmit k → peerOmit u := by
      intro ho sp a pm pb hspU hmap hkind hwr hback
      obtain ⟨homit, hlow⟩ := ho sp a pm pb (hsp0 ▸ hspU) hmap hkind hwr hback
      refine ⟨⟨fun tid t hne ht => ?_⟩, Nat.lt_of_lt_of_le hlow himg.cursor⟩
      simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq] at ht
      split at ht
      · cases Option.some.inj ht
        refine ⟨hsp ▸ hneSp0, fun sp1 hsp1 => ?_⟩
        simp only [u, KernelData.space?, hsp, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self] at hsp1
        cases Option.some.inj hsp1
        exact hbuiltOmit pb hlow
      · obtain ⟨hspNe, hsafe⟩ := homit.peer tid t hne (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht)
        refine ⟨hspNe, fun sp1 hsp1 => ?_⟩
        simp only [u, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hsp1
        split at hsp1
        · cases Option.some.inj hsp1; exact hbuiltOmit pb hlow
        · exact hsafe sp1 (by simpa only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] using hsp1)
    refine ⟨fun _ _ => by rw [hsp0], by rw [htkPid1], fun pb prot off hoff => himg.readBelow pb off prot.2.1 hoff,
      himg.cursor, ?_, halloc, hpeerOmit⟩
    intro pb prot
    refine ⟨⟨fun tid t hne ht => ?_⟩, Nat.lt_of_lt_of_le prot.2.1 himg.cursor, prot.2.2.1,
      let ⟨a, pm, hr, hm, hb⟩ := prot.2.2.2; ⟨a, pm, hr, by rw [hsp0]; exact hm, hb⟩⟩
    simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq] at ht
    split at ht
    · cases Option.some.inj ht
      refine ⟨hsp ▸ hneSp0, fun sp1 hsp1 => ?_⟩
      simp only [u, KernelData.space?, hsp, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self] at hsp1
      cases Option.some.inj hsp1
      exact hbuiltOmit pb prot.2.1
    · obtain ⟨hspNe, hsafe⟩ := prot.1.peer tid t hne (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht)
      refine ⟨hspNe, fun sp1 hsp1 => ?_⟩
      simp only [u, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hsp1
      split at hsp1
      · cases Option.some.inj hsp1; exact hbuiltOmit pb prot.2.1
      · exact hsafe sp1 (by simpa only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] using hsp1)
  refine ⟨AvoidRel.of_bss (fun _ => hbss) ?_ ?_ ?_ ?_ (fun pk => pk.noPendingExecs) ?_ ?_ ?_
      (fun pk t ht => pk.pid1Settled t (htkPid1 ▸ ht)) (fun pk => pk.sockets)
      (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
      (fun pk => pk.bssValid.of_sameSpace0 hsp0 (fun t ht => pk.bssValid.pid1Space t (htkPid1 ▸ ht)) himg.cursor),
    Space0Layout.of_sameSpace0 hsp0,
    ⟨id, fun ready => ⟨ready.root, by rw [htkPid1]; exact ready.init, fun id p hp sig => ?_⟩⟩⟩
  · intro pk id p hp sig
    simp only [u, KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hp
    split at hp
    · cases Option.some.inj hp; exact hact sig
    · exact pk.defaultActions id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using hp) sig
  · intro pk tid t ht
    simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq] at ht
    split at ht
    · cases Option.some.inj ht; exact hsec
    · exact pk.seccomp tid t (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht)
  · intro pk tid t ht
    simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq] at ht
    split at ht
    · cases Option.some.inj ht; exact hrseq
    · exact pk.rseq tid t (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht)
  · intro pk tid t ht
    simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq] at ht
    split at ht
    · cases Option.some.inj ht; exact hnot
    · exact pk.noNotify tid t (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht)
  · intro pk tid t ht
    simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq] at ht
    split at ht
    · cases Option.some.inj ht; rw [hph]; nofun
    · exact pk.noExecPhase tid t (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht)
  · intro pk tid t c a ht
    simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq] at ht
    split at ht
    · cases Option.some.inj ht; rw [hph]; nofun
    · exact pk.noStarting tid t c a (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht)
  · intro pk tid t e w ht hw
    simp only [u, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq] at ht
    split at ht
    · cases Option.some.inj ht; rw [hph] at hw; cases hw
    · exact pk.waits tid t e w (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht) hw
  · simp only [u, KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hp
    split at hp
    · cases Option.some.inj hp; exact hact sig
    · exact ready.actions id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using hp) sig

/-! ## `Futex.wakeAt`, `Exit.cleanup`, `Exit.reparent`, `Exit.advance`, `Exit.group` (231) -/

private theorem copyFilePage_peer_full {P : Nat → Prop} {k u : KernelData}
    {slot : AddressSpaceId} {page : Nat} (hpeer : slot ≠ ⟨0⟩)
    (got : k.copyFilePage slot page = some u) :
    u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  have hmeta : u.current = k.current ∧ u.tasks = k.tasks ∧ u.processes = k.processes ∧
      u.openFiles = k.openFiles ∧ u.sockets = k.sockets ∧ u.drivers.kvm = k.drivers.kvm ∧
      u.pendingExecs = k.pendingExecs ∧ u.fileSystem = k.fileSystem ∧ u.hostFacts = k.hostFacts ∧
      u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
    unfold KernelData.copyFilePage at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, TwoProcessFrame.modifySpace_peer _ hpeer _⟩
  refine ⟨hmeta.1,
    AvoidRel.of_bss (fun _ => BssStep.copyFilePage_peer hpeer got)
      (fun pk pid p h => pk.defaultActions pid p (by simpa only [KernelData.process?, hmeta.2.2.1] using h))
      (fun pk i t h => pk.seccomp i t (by simpa only [KernelData.task?, hmeta.2.1] using h))
      (fun pk i t h => pk.rseq i t (by simpa only [KernelData.task?, hmeta.2.1] using h))
      (fun pk i t h => pk.noNotify i t (by simpa only [KernelData.task?, hmeta.2.1] using h))
      (fun pk => hmeta.2.2.2.2.2.2.1 ▸ pk.noPendingExecs)
      (fun pk i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, hmeta.2.1] using h))
      (fun pk i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, hmeta.2.1] using h))
      (fun pk i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, hmeta.2.1] using h))
      (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, hmeta.2.1] using h))
      (fun pk id s h => pk.sockets id s (by simpa only [KernelData.socket?, hmeta.2.2.2.2.1] using h))
      (fun pk => ⟨fun i f h => pk.noKvm.files i f (by simpa only [hmeta.2.2.2.1] using h),
        by rw [hmeta.2.2.2.2.2.1]; exact pk.noKvm.vms⟩)
      (fun pk => pk.bssValid.copyFilePage got),
    Space0Layout.of_sameSpace0 hmeta.2.2.2.2.2.2.2.2.2,
    SideKept.of_same (congrArg FileSystem.metadata hmeta.2.2.2.2.2.2.2.1) hmeta.2.1 hmeta.2.2.1 hmeta.2.2.2.2.2.2.2.2.1⟩

private theorem futexLookup_peer {P : Nat → Prop} {k u : KernelData} {task : Task}
    {addr : BitVec 64} {isPriv : Bool} {key : FutexKey} (hspNe : task.space ≠ ⟨0⟩)
    (got : Futex.lookup? k task addr isPriv = some (key, u)) :
    u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  unfold Futex.lookup? at got
  simp only [Option.bind_eq_bind, guard, Option.pure_def, failure] at got
  split at got
  · simp only [Option.bind_some] at got
    split at got
    · cases got; exact ⟨rfl, .refl P _, .refl _, .refl _⟩
    · simp only [Option.bind_eq_some_iff] at got
      obtain ⟨sp, _, pm, _, bk, _, got⟩ := got
      split at got
      · simp only [Option.bind_some] at got
        obtain ⟨_, _, got⟩ := got
        cases hkind : pm.kind with
        | privateAnonymous =>
          rw [hkind] at got; simp only [Option.bind_eq_some_iff] at got
          obtain ⟨_, _, got⟩ := got; cases got; exact ⟨rfl, .refl P _, .refl _, .refl _⟩
        | sharedAnonymous =>
          rw [hkind] at got; simp only [Option.bind_eq_some_iff] at got
          obtain ⟨_, _, got⟩ := got; cases got; exact ⟨rfl, .refl P _, .refl _, .refl _⟩
        | privateFile page =>
          rw [hkind] at got; dsimp only at got
          split at got
          · split at got
            · obtain ⟨k1, hk1, got⟩ := Option.bind_eq_some_iff.mp got
              cases got
              exact copyFilePage_peer_full hspNe hk1
            · cases got; exact ⟨rfl, .refl P _, .refl _, .refl _⟩
          · simp only [Option.bind_eq_some_iff] at got
            obtain ⟨_, _, got⟩ := got; cases got; exact ⟨rfl, .refl P _, .refl _, .refl _⟩
        | sharedFile page _ =>
          rw [hkind] at got; simp only [Option.bind_eq_some_iff] at got
          obtain ⟨_, _, got⟩ := got; cases got; exact ⟨rfl, .refl P _, .refl _, .refl _⟩
        | elfImage =>
          rw [hkind] at got; simp only [Option.bind_eq_some_iff] at got
          obtain ⟨_, _, got⟩ := got; cases got; exact ⟨rfl, .refl P _, .refl _, .refl _⟩
        | other =>
          rw [hkind] at got; cases got
      · rcases got with ⟨_, ⟨⟩, _⟩
  · simp only [Option.bind_none] at got; cases got

private theorem futexWakeWaiter_avoid (P : Nat → Prop) (k : KernelData) (tid : Tid) :
    ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid).current = k.current ∧
    AvoidRel P k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) ∧
    Space0Layout k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) ∧
    SideKept k ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.wakeWaiter))))
  refine ⟨rfl, AvoidRel.modifyTask P k tid _
      (fun t => by cases t.phase <;> first | rfl | (rename_i _ w; cases w <;> rfl))
      (fun t h => by cases t.phase <;> first | exact h | (rename_i _ w; cases w <;> exact h))
      (fun t h => by cases t.phase <;> first | exact h | (rename_i _ w; cases w <;> exact h))
      (fun t _ h => by cases t.phase <;> first | exact h | (rename_i _ w; cases w <;> exact h))
      (fun t h => by cases hp : t.phase with | blocked _ w => cases w <;> simp [hp] at h ⊢ | _ => simpa [hp] using h)
      (fun t c a h => by cases hp : t.phase with | blocked _ w => cases w <;> simp [hp] at h ⊢ | _ => simpa [hp] using h c a)
      (fun t e w h hw => by
        cases hp : t.phase with
        | blocked e' w' =>
          cases w' with
          | futex _ => simp only [hp] at hw; cases hw
          | _ => simp only [hp] at hw; cases hw; exact h _ _ hp
        | _ => simp only [hp] at hw; cases hw)
      (fun _ t s => by
        cases hp : t.phase with
        | blocked _ w =>
          cases w with
          | futex _ => exact ⟨s.rseq, s.notify, trivial⟩
          | _ => simpa [hp] using s
        | _ => simpa [hp] using s),
    Space0Layout.of_sameSpace0 rfl,
    ⟨id, fun ready => ⟨ready.root, ?_, ready.actions⟩⟩⟩
  have h := ready.init
  rw [task?_modifyTask]; split
  · rename_i eq; subst eq
    cases h0 : k.task? pid1 with
    | none => simp only [h0, Option.map_none] at h; cases h
    | some t =>
      simp only [h0, Option.map_some] at h ⊢
      cases t.phase <;> first | exact h | (rename_i _ w; cases w <;> exact h)
  · exact h

private theorem futexWakeWaiters_avoid (P : Nat → Prop) (selected : List Tid) (k : KernelData) :
    (selected.foldl (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k).current = k.current ∧
    AvoidRel P k (selected.foldl (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k) ∧
    Space0Layout k (selected.foldl (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k) ∧
    SideKept k (selected.foldl (privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k) := by
  induction selected generalizing k with
  | nil => exact ⟨rfl, .refl P _, .refl _, .refl _⟩
  | cons tid rest ih =>
    simp only [List.foldl_cons]
    have h1 := futexWakeWaiter_avoid P k tid
    have h2 := ih ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.wakeWaiter) k tid)
    exact ⟨h2.1.trans h1.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- lean-x86's waiter choice (`Futex.WaiterChoice.read`) reads answers only. -/
private theorem waiterChoice_cur (P : Nat → Prop) (cur : Option Tid) (eligible : List Tid)
    (count : Nat) : Action P cur (Futex.WaiterChoice.read eligible count) := by
  have go : ∀ remaining selected distinct waiting full,
      Action P cur ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.WaiterChoice.readFrom)
        eligible count remaining selected distinct waiting full) := by
    intro remaining
    induction remaining with
    | zero =>
      intro selected distinct waiting full
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.WaiterChoice.readFrom))))
      try dsimp only
      exact Action.ret P cur _
    | succ remaining ih =>
      intro selected distinct waiting full
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.WaiterChoice.readFrom))))
      try dsimp only
      refine Action.bind (Action.answer P cur) (fun a => ?_)
      repeat' first
        | exact ih _ _ _ _
        | exact Action.stop P cur _ (fun _ _ _ _ => by nofun)
        | (try dsimp only) <;> split
  unfold Futex.WaiterChoice.read
  exact go _ _ _ _ _

/-- The kernel wake's key-lookup choice (`Futex.KernelWakeChoice.read`) reads one answer. -/
private theorem kernelWakeChoice_cur (P : Nat → Prop) (cur : Option Tid) :
    Action P cur Futex.KernelWakeChoice.read := by
  unfold Futex.KernelWakeChoice.read
  refine Action.bind (Action.answer P cur) (fun a => ?_)
  repeat' first
    | exact Action.ret P cur _
    | exact Action.stop P cur _ (fun _ _ _ _ => by nofun)
    | (try dsimp only) <;> split

private theorem futexWake_cur (P : Nat → Prop) (cur : Option Tid) (key : FutexKey) (count : Nat)
    (bitset : BitVec 32) : Action P cur (Futex.wake key count bitset) := by
  unfold Futex.wake
  refine Action.bind (Action.getState P cur) (fun _ => ?_)
  refine Action.bind (waiterChoice_cur P cur _ count) (fun choice => ?_)
  obtain ⟨selected, _, _, _⟩ := choice
  dsimp only
  refine Action.bind (Action.update _ (fun k => (futexWakeWaiters_avoid P selected k).1)
    (fun k _ _ => (futexWakeWaiters_avoid P selected k).2.1)
    (fun k _ _ => (futexWakeWaiters_avoid P selected k).2.2.1)
    (fun k => (futexWakeWaiters_avoid P selected k).2.2.2)) (fun _ => Action.ret P cur _)

private theorem checkBacking_cur (P : Nat → Prop) (cur : Option Tid) (sp : AddressSpace) (addr : BitVec 64) :
    Action P cur ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.checkBacking) sp addr) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.checkBacking))))
  repeat' kcur_step

private theorem readUser32_cur (P : Nat → Prop) (cur : Option Tid) (addr : BitVec 64) :
    KCur.Action P cur (readUser32 addr) := by
  unfold readUser32
  exact Action.bind (Action.readBytes P cur addr 4) (fun _ => Action.ret P cur _)

private theorem readUser64_cur (P : Nat → Prop) (cur : Option Tid) (addr : BitVec 64) :
    KCur.Action P cur (readUser64 addr) := by
  unfold readUser64
  exact Action.bind (Action.readBytes P cur addr 8) (fun _ => Action.ret P cur _)

private theorem wakeAt_peer (P : Nat → Prop) {cur : Option Tid} (hpeer : cur ≠ some pid1)
    (addr : BitVec 64) : Action P cur (Futex.wakeAt addr) := by
  apply From.action; intro origin
  unfold Futex.wakeAt
  refine From.seq (From.of_action (kernelWakeChoice_cur P cur)) (fun choice => ?_)
  cases choice with
  | failed => dsimp only; exact From.of_action (Action.ret P cur ())
  | found =>
    dsimp only
    refine From.getContext _ (fun ctx pk0 hc hav hl hs => ?_)
    refine From.getPeerTask hpeer (fun task hspNe => ?_)
    have goTail : From P cur origin (do
        let some (key, next) := Futex.lookup? ctx.kernel task addr false | throw (.input .invalid)
        setKernel next
        let _ ← Futex.wake key 1 Futex.FUTEX_BITSET_MATCH_ANY
        return ()) := by
      cases hlk : Futex.lookup? ctx.kernel task addr false with
      | none => exact From.of_action (Action.stop P cur _ (fun _ _ _ _ => by nofun))
      | some pair =>
        rcases pair with ⟨key, nextK⟩
        dsimp only
        obtain ⟨hc1, hav1, hl1, hs1⟩ := futexLookup_peer (P := P) hspNe hlk
        refine From.seq (From.set (hc1.trans hc) (hav.trans hav1) (hl.trans hl1) (hs.trans hs1))
          (fun _ => From.seq (From.of_action (futexWake_cur P cur key 1 Futex.FUTEX_BITSET_MATCH_ANY))
            (fun _ => From.of_action (Action.ret P cur ())))
    cases ctx.kernel.space? task.space with
    | none => exact goTail
    | some sp => exact From.seq (From.of_action (checkBacking_cur P cur sp addr)) (fun _ => goTail)

private theorem handleDeath_peer (P : Nat → Prop) {cur : Option Tid} (hpeer : cur ≠ some pid1)
    (caller : Tid) (addr : BitVec 64) (pi pending : Bool) :
    Action P cur ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.handleDeath)
      caller addr pi pending) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.handleDeath))))
  repeat' first
    | with_reducible apply wakeAt_peer P hpeer
    | with_reducible apply Action.write32 P cur _ _ (.inl hpeer)
    | with_reducible apply readUser32_cur
    | kcur_step

private theorem walk_peer (P : Nat → Prop) {cur : Option Tid} (hpeer : cur ≠ some pid1)
    (caller : Tid) (head offset pending : BitVec 64) (fuel : Nat) (tagged : BitVec 64) :
    Action P cur ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.walk)
      caller head offset pending fuel tagged) := by
  induction fuel generalizing tagged with
  | zero =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    exact Action.ret P cur true
  | succ fuel ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.walk))))
    repeat' first
      | with_reducible apply ih
      | with_reducible apply handleDeath_peer P hpeer
      | with_reducible apply readUser64_cur
      | kcur_step

theorem exitCleanup_peer (P : Nat → Prop) {cur : Option Tid} (hpeer : cur ≠ some pid1)
    (tid : Tid) (task : Task) (shared : Bool) : Action P cur (Exit.cleanup tid task shared) := by
  unfold Exit.cleanup Exit.robustCleanup Exit.clearChildTid
  repeat' first
    | with_reducible apply walk_peer P hpeer
    | with_reducible apply handleDeath_peer P hpeer
    | with_reducible apply wakeAt_peer P hpeer
    | with_reducible apply Action.write32 P cur _ _ (.inl hpeer)
    | with_reducible apply readUser64_cur
    | kcur_step

/-! ### `Exit.reparent` and `KernelData.finishProcess` -/

private theorem reparentChildren_avoid (P : Nat → Prop) (k : KernelData) (children : List ProcessId)
    (parent : Option Tid) (ext : ExternalParent) :
    (k.reparentChildren children parent ext).current = k.current ∧
    AvoidRel P k (k.reparentChildren children parent ext) ∧
    Space0Layout k (k.reparentChildren children parent ext) ∧
    SideKept k (k.reparentChildren children parent ext) := by
  unfold KernelData.reparentChildren
  induction children generalizing k with
  | nil => exact ⟨rfl, .refl P _, .refl _, .refl _⟩
  | cons pid rest ih =>
    simp only [List.foldl_cons]
    let f : Process → Process := fun child =>
      { child with parentThread := parent, externalParent := if parent.isSome then none else some ext }
    have h1 : AvoidRel P k (k.modifyProcess pid f) := AvoidRel.modifyProcess P k pid f (fun _ => rfl)
    have hs1 : SideKept k (k.modifyProcess pid f) := ⟨id, ReadyKept.modifyProcess k pid f (fun _ => rfl)⟩
    have h2 := ih (k.modifyProcess pid f)
    exact ⟨h2.1, h1.trans h2.2.1, (Space0Layout.of_sameSpace0 rfl).trans h2.2.2.1, hs1.trans h2.2.2.2⟩

private theorem reapProcess_full (P : Nat → Prop) (k : KernelData) (pid : ProcessId) :
    (k.reapProcess pid).current = k.current ∧
    AvoidRel P k (k.reapProcess pid) ∧
    Space0Layout k (k.reapProcess pid) ∧
    SideKept k (k.reapProcess pid) :=
  ⟨rfl, AvoidRel.reapProcess P k pid, Space0Layout.of_sameSpace0 rfl,
   ⟨id, (Handled.reap k pid).ready⟩⟩

private theorem eraseProcess_full (P : Nat → Prop) (k : KernelData) (pid : ProcessId) :
    AvoidRel P k { k with processes := k.processes.erase pid } ∧
    Space0Layout k { k with processes := k.processes.erase pid } ∧
    SideKept k { k with processes := k.processes.erase pid } := by
  refine ⟨AvoidRel.of_bss (fun _ => BssStep.of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl)
      (fun pk id p hp => by
        simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at hp
        split at hp <;> try cases hp
        exact pk.defaultActions id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using hp))
      (fun pk => pk.seccomp) (fun pk => pk.rseq) (fun pk => pk.noNotify)
      (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase) (fun pk => pk.noStarting)
      (fun pk => pk.waits) (fun pk => pk.pid1Settled) (fun pk => pk.sockets)
      (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
      (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _)),
    Space0Layout.of_sameSpace0 rfl,
    ⟨id, fun ready => ⟨ready.root, ready.init, fun id p hp => by
      simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at hp
      split at hp <;> try cases hp
      exact ready.actions id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using hp)⟩⟩⟩

private theorem prepareParentNotification_full {P : Nat → Prop} {k u : KernelData} {pid : ProcessId}
    {q : Bool} (got : k.prepareParentNotification pid = .ok (u, q)) :
    u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  unfold KernelData.prepareParentNotification at got
  simp only [bind, pure, Except.bind, Except.pure] at got
  cases hch : k.process? pid <;> simp only [hch] at got <;> try cases got
  rename_i child
  cases how : child.parentThread with
  | none =>
    simp only [how] at got
    split at got <;> cases got
    · have he := eraseProcess_full P k pid
      exact ⟨rfl, he.1, he.2.1, he.2.2⟩
    · exact ⟨rfl, .refl P _, .refl _, .refl _⟩
  | some owner =>
    simp only [how] at got
    cases hrec : k.task? owner with
    | none => simp only [hrec] at got; cases got
    | some recTask =>
      simp only [hrec] at got
      cases hpar : k.process? recTask.process with
      | none => simp only [hpar] at got; cases got
      | some par =>
        simp only [hpar] at got
        split at got
        · split at got <;> cases got
          · exact reapProcess_full P k pid
          · exact ⟨rfl, .refl P _, .refl _, .refl _⟩
        · split at got
          · cases got; exact ⟨rfl, .refl P _, .refl _, .refl _⟩
          · split at got <;> cases got
            · exact reapProcess_full P k pid
            · exact ⟨rfl, .refl P _, .refl _, .refl _⟩

theorem queueParentNotification_full {P : Nat → Prop} {k u : KernelData} {pid : ProcessId}
    {alloc : Bool} {ans rem : List Answer}
    (got : k.queueParentNotification pid alloc ans = some (u, rem)) :
    u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  unfold KernelData.queueParentNotification at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at got
  obtain ⟨child, _, status, _, owner, _, task, _, parent, _, leader, _, packet⟩ := got
  have done (info : Signal.Info) (dumped : Option Bool) (rest : List Answer) :
      let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
      let p := w.modifyProcess task.process fun g => { g with sharedPending := g.sharedPending ++ [info] }
      let n := p.modifyProcess pid fun g => { g with coreDumped := dumped }
      (if (parent.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0 then n.reapProcess pid else n, rest) =
        (u, rem) → u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
    dsimp only
    intro eq
    have first := congrArg Prod.fst eq; dsimp only at first
    let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
    let p := w.modifyProcess task.process fun g => { g with sharedPending := g.sharedPending ++ [info] }
    have hwCur : w.current = k.current := AvoidRel.wakeForSignal_current k task.process owner Signal.SIGCHLD
    have hwAv : AvoidRel P k w := AvoidRel.wakeForSignal P k task.process owner Signal.SIGCHLD
    have hwSp : w.spaces = k.spaces := by
      unfold w KernelData.wakeForSignal; dsimp only [Id.run, pure, bind]
      cases k.process? task.process
      · rfl
      · dsimp only; split
        · rfl
        · cases List.find? _ _ <;> rfl
    have hwLy : Space0Layout k w :=
      Space0Layout.of_sameSpace0 (by simp only [KernelData.space?, hwSp])
    have hwSd : SideKept k w :=
      ⟨NoKvmDevice.of_sameMetadata (AvoidRel.wakeForSignal_meta ..),
       (Handled.wake k task.process owner Signal.SIGCHLD).ready⟩
    have hm1 : AvoidRel P w p := AvoidRel.modifyProcess P w task.process
      (fun g => { g with sharedPending := g.sharedPending ++ [info] }) (fun _ => rfl)
    have hm2 : AvoidRel P p (p.modifyProcess pid fun g => { g with coreDumped := dumped }) :=
      AvoidRel.modifyProcess P p pid (fun g => { g with coreDumped := dumped }) (fun _ => rfl)
    have hs1 : SideKept w p := ⟨id, ReadyKept.modifyProcess w task.process
      (fun g => { g with sharedPending := g.sharedPending ++ [info] }) (fun _ => rfl)⟩
    have hs2 : SideKept p (p.modifyProcess pid fun g => { g with coreDumped := dumped }) :=
      ⟨id, ReadyKept.modifyProcess p pid (fun g => { g with coreDumped := dumped }) (fun _ => rfl)⟩
    split at first <;> rw [← first]
    · have hr := reapProcess_full P (p.modifyProcess pid fun g => { g with coreDumped := dumped }) pid
      exact ⟨hr.1.trans hwCur, ((hwAv.trans hm1).trans hm2).trans hr.2.1,
        hwLy.trans hr.2.2.1, ((hwSd.trans hs1).trans hs2).trans hr.2.2.2⟩
    · exact ⟨hwCur, (hwAv.trans hm1).trans hm2, hwLy, (hwSd.trans hs1).trans hs2⟩
  split at packet <;> try simp only [Option.bind_some, Option.some.injEq] at packet
  all_goals first | exact done _ _ _ packet | contradiction | skip
  obtain ⟨_, _, report⟩ := Option.bind_eq_some_iff.mp packet
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | skip
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | contradiction

private theorem finishProcess_full {P : Nat → Prop} {k u : KernelData} {pid : ProcessId}
    {st nst : ExitStatus} {es : List Event}
    (got : k.finishProcess pid st nst = .ok (u, es)) :
    u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  unfold KernelData.finishProcess at got
  simp only [bind, pure, Except.bind, Except.pure] at got
  cases hp : (k.modifyProcess pid fun p => { p with groupExit := some st, leaderExitStatus := some nst }).prepareParentNotification pid with
  | error _ => rw [hp] at got; cases got
  | ok pair =>
    rw [hp] at got
    have hm : AvoidRel P k (k.modifyProcess pid fun p => { p with groupExit := some st, leaderExitStatus := some nst }) :=
      AvoidRel.modifyProcess P k pid _ (fun _ => rfl)
    have hs : SideKept k (k.modifyProcess pid fun p => { p with groupExit := some st, leaderExitStatus := some nst }) :=
      ⟨id, ReadyKept.modifyProcess k pid _ (fun _ => rfl)⟩
    obtain ⟨hc, hav, hly, hsd⟩ := prepareParentNotification_full (P := P) hp
    cases hb : pair.2 <;> simp only [hb, ite_true, Bool.false_eq_true, ite_false] at got <;> cases got
    · exact ⟨hc, hm.trans hav, hly, hs.trans hsd⟩
    · exact ⟨hc, (hm.trans hav).trans AvoidRel.of_same, hly, (hs.trans hsd).trans SideKept.of_same⟩

private theorem passOverAncestors_full {P : Nat → Prop} {k u : KernelData} {inter : List ProcessId}
    {ctx mid : Context}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) k inter).run ctx = .ok (u, mid)) :
    mid.kernel = ctx.kernel ∧ u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.passOverAncestors))))
  intro ran
  dsimp only at ran
  obtain ⟨res, m0, rloop, rfin⟩ := run_bind_ok ran; cases rfin; clear ran
  induction inter generalizing k ctx with
  | nil => cases rloop; exact ⟨rfl, rfl, .refl P _, .refl _, .refl _⟩
  | cons a rest ih =>
    rw [List.forIn_cons] at rloop
    obtain ⟨st, m, r1, r2⟩ := run_bind_ok rloop
    split at r1
    · cases hopt : (k.process? a).bind (·.childSubreaper.toOption) with
      | none =>
        rw [hopt] at r1; cases r1; dsimp only at r2
        have ih' := ih r2
        have hm : AvoidRel P k (k.modifyProcess a fun p => { p with childSubreaper := .known false }) :=
          AvoidRel.modifyProcess P k a _ (fun _ => rfl)
        have hs : SideKept k (k.modifyProcess a fun p => { p with childSubreaper := .known false }) :=
          ⟨id, ReadyKept.modifyProcess k a _ (fun _ => rfl)⟩
        exact ⟨ih'.1, ih'.2.1, hm.trans ih'.2.2.1, ih'.2.2.2.1, hs.trans ih'.2.2.2.2⟩
      | some b =>
        rw [hopt] at r1
        cases b with
        | true =>
          dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run_bind, StateT.run, bind, Except.bind] at r1
          cases r1
        | false => cases r1; dsimp only at r2; exact ih r2
    · cases r1; dsimp only at r2; exact ih r2

private theorem passOverAncestors_no_grew {k : KernelData} {inter : List ProcessId}
    {ctx : Context} {sp start count rem : Nat}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) k inter).run ctx =
      .error (.input (.grewStack sp start count rem))) : False := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.passOverAncestors))))
  intro ran
  dsimp only at ran
  rcases KWalk.run_bind_error ran with rloop | ⟨_, _, _, rfin⟩
  · clear ran
    induction inter generalizing k ctx with
    | nil => cases rloop
    | cons a rest ih =>
      rw [List.forIn_cons] at rloop
      rcases KWalk.run_bind_error rloop with h1 | ⟨st, m, r1, r2⟩
      · split at h1
        · cases hopt : (k.process? a).bind (·.childSubreaper.toOption) with
          | none => rw [hopt] at h1; cases h1
          | some b =>
            rw [hopt] at h1
            cases b with
            | true =>
              dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run_bind, StateT.run, bind, Except.bind] at h1
              cases h1
            | false => cases h1
        · cases h1
      · split at r1
        · cases hopt : (k.process? a).bind (·.childSubreaper.toOption) with
          | none => rw [hopt] at r1; cases r1; dsimp only at r2; exact ih r2
          | some b =>
            rw [hopt] at r1
            cases b with
            | true =>
              dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run_bind, StateT.run, bind, Except.bind] at r1
              cases r1
            | false => cases r1; dsimp only at r2; exact ih r2
        · cases r1; dsimp only at r2; exact ih r2
  · cases rfin

/-! ### Reply choices of exit (lean-x86) -/

private theorem reads_dite {α : Type} (c : Prop) [Decidable c] (yes : c → SysM α) (no : ¬c → SysM α)
    (left : ∀ h, Walk.Reads (yes h)) (right : ∀ h, Walk.Reads (no h)) : Walk.Reads (dite c yes no) := by
  by_cases h : c
  · rw [dif_pos h]; exact left h
  · rw [dif_neg h]; exact right h

private theorem quiet_dite {α : Type} (c : Prop) [Decidable c] (yes : c → SysM α) (no : ¬c → SysM α)
    (left : ∀ h, LinuxLemmas.Execve.Growth.Quiet (yes h)) (right : ∀ h, LinuxLemmas.Execve.Growth.Quiet (no h)) :
    LinuxLemmas.Execve.Growth.Quiet (dite c yes no) := by
  by_cases h : c
  · rw [dif_pos h]; exact left h
  · rw [dif_neg h]; exact right h

private theorem reads_discard {α : Type} {op : SysM α} (h : Walk.Reads op) : Walk.Reads (discard op) := by
  intro ctx last v ran
  have mapped : ((fun _ => ()) <$> op).run ctx = .ok (v, last) := ran
  rw [StateT.run_map] at mapped
  cases inner : op.run ctx with
  | error _ => rw [inner] at mapped; cases mapped
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at mapped
    cases mapped
    exact h inner

local macro "qx_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact LinuxLemmas.Execve.Growth.Quiet.getState
  | with_reducible exact LinuxLemmas.Execve.Growth.Quiet.answer
  | with_reducible exact LinuxLemmas.Execve.Growth.Quiet.modifyState _
  | with_reducible exact LinuxLemmas.Execve.Growth.Quiet.discard LinuxLemmas.Execve.Growth.Quiet.answer
  | with_reducible apply LinuxLemmas.Execve.Growth.Quiet.ret
  | ((with_reducible refine LinuxLemmas.Execve.Growth.Quiet.stop _ ?_); intro _ _ _ _ h; cases h)
  | with_reducible refine quiet_dite _ _ _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine LinuxLemmas.Execve.Growth.Quiet.bind ?_ (fun _ => ?_)
  | with_reducible apply LinuxLemmas.Execve.Growth.Quiet.branch
  | split)

local macro "rx_step" : tactic => `(tactic| first
  | with_reducible exact reads_discard Walk.Reads.answer
  | with_reducible refine reads_dite _ _ _ (fun _ => ?_) (fun _ => ?_)
  | reads_step)

private theorem reads_subreaperChoice : Walk.Reads Exit.SubreaperChoice.read := by
  unfold Exit.SubreaperChoice.read; repeat' rx_step

private theorem quiet_subreaperChoice : LinuxLemmas.Execve.Growth.Quiet Exit.SubreaperChoice.read := by
  unfold Exit.SubreaperChoice.read; repeat' qx_step

private theorem reads_reaperChoice (tid : Tid) : Walk.Reads (Exit.ReaperChoice.read tid) := by
  unfold Exit.ReaperChoice.read; repeat' rx_step

private theorem quiet_reaperChoice (tid : Tid) : LinuxLemmas.Execve.Growth.Quiet (Exit.ReaperChoice.read tid) := by
  unfold Exit.ReaperChoice.read; repeat' qx_step

private theorem reads_yieldChoice : Walk.Reads Exit.YieldChoice.read := by
  unfold Exit.YieldChoice.read readIfNext peekAnswer?; repeat' rx_step

private theorem quiet_yieldChoice : LinuxLemmas.Execve.Growth.Quiet Exit.YieldChoice.read := by
  unfold Exit.YieldChoice.read readIfNext peekAnswer?; repeat' qx_step

private theorem reads_lastHolderChoice (external : Bool) (holders : List Tid) :
    Walk.Reads (Exit.LastHolderChoice.read external holders) := by
  unfold Exit.LastHolderChoice.read; repeat' rx_step

private theorem quiet_lastHolderChoice (external : Bool) (holders : List Tid) :
    LinuxLemmas.Execve.Growth.Quiet (Exit.LastHolderChoice.read external holders) := by
  unfold Exit.LastHolderChoice.read; repeat' qx_step

private theorem quiet_readWith {α : Type} (reader : List Answer → Option (α × List Answer)) :
    LinuxLemmas.Execve.Growth.Quiet (readWith reader) := by
  unfold readWith; repeat' qx_step

private theorem readWith_ok {α : Type} {reader : List Answer → Option (α × List Answer)}
    {c l : Context} {v : α} (ran : (readWith reader).run c = .ok (v, l)) :
    ∃ rest, reader c.answers = some (v, rest) ∧ l = { c with answers := rest } := by
  unfold readWith at ran
  have ran := Transfers.run_get_bind ran
  split at ran
  · next value rest heq =>
    obtain ⟨_, m1, rm, rfin⟩ := run_bind_ok ran
    cases rm; cases rfin
    exact ⟨rest, heq, rfl⟩
  · cases ran

private theorem initAdopter_full {P : Nat → Prop} {k u : KernelData} {tid : Tid}
    {ctx mid : Context}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.initAdopter) k).run ctx = .ok ((u, tid), mid)) :
    mid.kernel = ctx.kernel ∧ u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.initAdopter))))
  intro ran
  cases h1 : k.aliveThread? .namespaceInit with
  | none => rw [h1] at ran; cases ran; exact ⟨rfl, rfl, .refl P _, .refl _, .refl _⟩
  | some alive =>
    rw [h1] at ran; dsimp only at ran; split at ran
    · cases ran; exact ⟨rfl, rfl, .refl P _, .refl _, .refl _⟩
    · cases h2 : k.process? .namespaceInit with
      | none => rw [h2] at ran; cases ran; exact ⟨rfl, rfl, .refl P _, .refl _, .refl _⟩
      | some init =>
        rw [h2] at ran; dsimp only at ran
        cases h3 : init.childSubreaper.toOption with
        | some b => rw [h3] at ran; cases b <;> (cases ran; exact ⟨rfl, rfl, .refl P _, .refl _, .refl _⟩)
        | none =>
          rw [h3] at ran
          obtain ⟨ch, m1, r1, r2⟩ := run_bind_ok ran
          have hsame := reads_subreaperChoice r1
          cases r2
          exact ⟨hsame, rfl, AvoidRel.modifyProcess P k .namespaceInit _ (fun _ => rfl),
            Space0Layout.of_sameSpace0 rfl, ⟨id, ReadyKept.modifyProcess k .namespaceInit _ (fun _ => rfl)⟩⟩

private theorem initAdopter_no_grew {k : KernelData} {ctx : Context} {sp start count rem : Nat}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.initAdopter) k).run ctx =
      .error (.input (.grewStack sp start count rem))) : False := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.initAdopter))))
  intro ran
  cases h1 : k.aliveThread? .namespaceInit with
  | none => rw [h1] at ran; cases ran
  | some alive =>
    rw [h1] at ran; dsimp only at ran; split at ran
    · cases ran
    · cases h2 : k.process? .namespaceInit with
      | none => rw [h2] at ran; cases ran
      | some init =>
        rw [h2] at ran; dsimp only at ran
        cases h3 : init.childSubreaper.toOption with
        | some b => rw [h3] at ran; cases b <;> cases ran
        | none =>
          rw [h3] at ran
          rcases KWalk.run_bind_error ran with h1' | ⟨_, _, _, h2'⟩
          · exact quiet_subreaperChoice _ _ _ _ _ h1'
          · cases h2'

private theorem adoptChildren_full {P : Nat → Prop} {k u : KernelData} {children : List ProcessId}
    {adopter : Tid} {ctx mid : Context}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.adoptChildren) k children adopter).run ctx = .ok (u, mid)) :
    mid.kernel = ctx.kernel ∧ u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.adoptChildren))))
  intro ran
  have hrep := reparentChildren_avoid P k children (some adopter) .unknown
  have hloop : ∀ (xs : List ProcessId) (acc : KernelData) (c l : Context) (res : KernelData),
      ((forIn xs acc fun pid kernel => do
        let (prepared, _) ← liftM ((kernel.prepareParentNotification pid).mapError Stop.gap)
        pure (ForInStep.yield prepared)) : SysM KernelData).run c = .ok (res, l) →
      l.kernel = c.kernel ∧ res.current = acc.current ∧ AvoidRel P acc res ∧ Space0Layout acc res ∧ SideKept acc res := by
    intro xs
    induction xs with
    | nil => intro acc c l res h; cases h; exact ⟨rfl, rfl, .refl P _, .refl _, .refl _⟩
    | cons x rest ih =>
      intro acc c l res h
      rw [List.forIn_cons] at h
      obtain ⟨st, m, r1, r2⟩ := run_bind_ok h
      obtain ⟨pair, m1, rp, r1'⟩ := run_bind_ok r1
      have hprep := Walk.run_liftM_gap rp
      have hsame1 : m1.kernel = c.kernel := by
        cases h0 : acc.prepareParentNotification x <;> rw [h0] at rp <;> cases rp; rfl
      cases r1'
      obtain ⟨hc1, hav1, hly1, hsd1⟩ := prepareParentNotification_full (P := P) hprep
      obtain ⟨hcm, hc2, hav2, hly2, hsd2⟩ := ih pair.1 m l res r2
      exact ⟨hcm.trans hsame1, hc2.trans hc1, hav1.trans hav2, hly1.trans hly2, hsd1.trans hsd2⟩
  cases hzs : children.filter (fun pid => ((k.reparentChildren children (some adopter)).process? pid).any (·.exitStatus.isSome)) with
  | nil => simp only [hzs] at ran; cases ran; exact ⟨rfl, hrep⟩
  | cons first others =>
    simp only [hzs] at ran
    obtain ⟨⟨prepared, queue⟩, c1, r1, ran⟩ := run_bind_ok ran
    have hprep1 := Walk.run_liftM_gap r1
    have hsame1 : c1.kernel = ctx.kernel := by
      cases h0 : (k.reparentChildren children (some adopter)).prepareParentNotification first <;> rw [h0] at r1 <;> cases r1; rfl
    obtain ⟨hc1, hav1, hly1, hsd1⟩ := prepareParentNotification_full (P := P) hprep1
    dsimp only at ran
    cases queue with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨res', m', rlp, rfin⟩ := run_bind_ok ran; cases rfin
      obtain ⟨hcm, hc2, hav2, hly2, hsd2⟩ := hloop others prepared c1 mid u rlp
      exact ⟨hcm.trans hsame1, hc2.trans (hc1.trans hrep.1),
        (hrep.2.1.trans hav1).trans hav2, (hrep.2.2.1.trans hly1).trans hly2, (hrep.2.2.2.trans hsd1).trans hsd2⟩
    | true =>
      simp only [↓reduceIte] at ran
      obtain ⟨allocated, c2, r2, ran⟩ := run_bind_ok ran
      have hsame2 := (Walk.Reads.succeeds _ r2).trans hsame1
      cases allocated with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        obtain ⟨pid, c3, r3, ran⟩ := run_bind_ok ran; cases r3
        obtain ⟨kq, cq, rq, ran⟩ := run_bind_ok ran
        obtain ⟨rest, hq, rfl⟩ := readWith_ok rq
        try dsimp only at ran
        obtain ⟨_, _, rlp, rfin⟩ := run_bind_ok ran; cases rfin
        obtain ⟨hcq, havq, hlyq, hsdq⟩ := queueParentNotification_full (P := P) hq
        obtain ⟨hcm, hc2, hav2, hly2, hsd2⟩ := hloop _ kq { c2 with answers := rest } mid u rlp
        exact ⟨hcm.trans hsame2, hc2.trans (hcq.trans hrep.1),
          (hrep.2.1.trans havq).trans hav2, (hrep.2.2.1.trans hlyq).trans hly2, (hrep.2.2.2.trans hsdq).trans hsd2⟩
      | true =>
        simp only [↓reduceIte] at ran
        obtain ⟨pid, c3, r3, ran⟩ := run_bind_ok ran
        have hsel : Walk.Reads (selectChild id first others) := by
          unfold selectChild; repeat' reads_step
        have hsame3 := (hsel r3).trans hsame2
        obtain ⟨kq, cq, rq, ran⟩ := run_bind_ok ran
        obtain ⟨rest, hq, rfl⟩ := readWith_ok rq
        try dsimp only at ran
        obtain ⟨_, _, rlp, rfin⟩ := run_bind_ok ran; cases rfin
        obtain ⟨hcq, havq, hlyq, hsdq⟩ := queueParentNotification_full (P := P) hq
        obtain ⟨hcm, hc2, hav2, hly2, hsd2⟩ := hloop _ kq { c3 with answers := rest } mid u rlp
        exact ⟨hcm.trans hsame3, hc2.trans (hcq.trans hrep.1),
          (hrep.2.1.trans havq).trans hav2, (hrep.2.2.1.trans hlyq).trans hly2, (hrep.2.2.2.trans hsdq).trans hsd2⟩

private theorem adoptChildren_no_grew {k : KernelData} {children : List ProcessId} {adopter : Tid}
    {ctx : Context} {sp start count rem : Nat}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.adoptChildren) k children adopter).run ctx =
      .error (.input (.grewStack sp start count rem))) : False := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.adoptChildren))))
  intro ran
  have hloop : ∀ (xs : List ProcessId) (acc : KernelData) (c : Context),
      ((forIn xs acc fun pid kernel => do
        let (prepared, _) ← liftM ((kernel.prepareParentNotification pid).mapError Stop.gap)
        pure (ForInStep.yield prepared)) : SysM KernelData).run c = .error (.input (.grewStack sp start count rem)) → False := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons x rest ih =>
      intro acc c h
      rw [List.forIn_cons] at h
      rcases KWalk.run_bind_error h with h1 | ⟨st, m, r1, r2⟩
      · rcases KWalk.run_bind_error h1 with h1a | ⟨_, _, _, h1b⟩
        · cases h0 : acc.prepareParentNotification x <;> rw [h0] at h1a <;> cases h1a
        · cases h1b
      · obtain ⟨pair, m1, rp, r1'⟩ := run_bind_ok r1; cases r1'
        exact ih pair.1 m r2
  cases hzs : children.filter (fun pid => ((k.reparentChildren children (some adopter)).process? pid).any (·.exitStatus.isSome)) with
  | nil => simp only [hzs] at ran; cases ran
  | cons first others =>
    simp only [hzs] at ran
    rcases KWalk.run_bind_error ran with h1 | ⟨⟨prepared, queue⟩, c1, _, ran⟩
    · cases h0 : (k.reparentChildren children (some adopter)).prepareParentNotification first <;> rw [h0] at h1 <;> cases h1
    dsimp only at ran
    cases queue with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      rcases KWalk.run_bind_error ran with hlp | ⟨_, _, _, hfin⟩
      · exact hloop others prepared c1 hlp
      · cases hfin
    | true =>
      simp only [↓reduceIte] at ran
      rcases KWalk.run_bind_error ran with h2 | ⟨allocated, c2, _, ran⟩
      · unfold readSucceedsOr at h2
        rcases KWalk.run_bind_error h2 with h2a | ⟨ans, _, _, h2b⟩
        · unfold readAnswer at h2a; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h2a
          cases h : c1.answers <;> rw [h] at h2a <;> cases h2a
        · cases ans <;> first | cases h2b | (split at h2b <;> cases h2b)
      cases allocated with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        rcases KWalk.run_bind_error ran with h3 | ⟨pid, c3, r3, ran⟩
        · cases h3
        · cases r3
          rcases KWalk.run_bind_error ran with h4 | ⟨kq, c4, _, ran⟩
          · exact quiet_readWith _ _ _ _ _ _ h4
          · try dsimp only at ran
            rcases KWalk.run_bind_error ran with hlp | ⟨_, _, _, hfin⟩
            · exact hloop _ kq _ hlp
            · cases hfin
      | true =>
        simp only [↓reduceIte] at ran
        rcases KWalk.run_bind_error ran with h3 | ⟨pid, c3, _, ran⟩
        · unfold selectChild at h3
          split at h3
          · cases h3
          · rcases KWalk.run_bind_error h3 with h3a | ⟨ans, _, _, h3b⟩
            · unfold readAnswer at h3a; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h3a
              cases h : c2.answers <;> rw [h] at h3a <;> cases h3a
            · cases ans with
              | value idVal =>
                dsimp only [StateT.run] at h3b
                cases hfind : List.find? (fun child => (id child).val == idVal) (first :: others) <;>
                  simp only [hfind, pure, StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
                    StateT.lift, Functor.map, Except.map] at h3b <;> cases h3b
              | _ =>
                dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map, StateT.run] at h3b
                cases h3b
        · rcases KWalk.run_bind_error ran with h4 | ⟨kq, c4, _, ran⟩
          · exact quiet_readWith _ _ _ _ _ _ h4
          · try dsimp only at ran
            rcases KWalk.run_bind_error ran with hlp | ⟨_, _, _, hfin⟩
            · exact hloop _ kq _ hlp
            · cases hfin

private theorem reparent_full {P : Nat → Prop} {k u : KernelData} {tid : Tid} {task : Task}
    {ctx mid : Context} (hnotInit : task.process ≠ .namespaceInit)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.reparent) k tid task).run ctx = .ok (u, mid)) :
    mid.kernel = ctx.kernel ∧ u.current = k.current ∧ AvoidRel P k u ∧ Space0Layout k u ∧ SideKept k u := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent))))
  intro ran
  have hne : (task.process == .namespaceInit) = false := beq_eq_false_iff_ne.mpr hnotInit
  simp only [hne, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ran
  try dsimp only at ran
  cases hc : (k.childrenOf tid).isEmpty
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ran
    cases hs : k.aliveThread? task.process with
    | some id => simp only [hs] at ran; cases ran; exact ⟨rfl, reparentChildren_avoid P k _ _ _⟩
    | none =>
      simp only [hs] at ran
      by_cases hrt : (((k.task? k.namespaceReaper).any (·.process == .namespaceInit) && (k.ancestors task.process).contains .namespaceInit) &&
          !((k.ancestors task.process).takeWhile (· != .namespaceInit)).any (fun pid =>
            (k.aliveThread? pid).isSome && (k.process? pid).any (·.childSubreaper.toOption != some false))) = true
      · simp only [hrt, ↓reduceIte] at ran
        obtain ⟨⟨upd, adopter⟩, c1, r1, r2⟩ := run_bind_ok ran
        obtain ⟨hm1, hc1, hav1, hly1, hsd1⟩ := initAdopter_full (P := P) r1
        obtain ⟨hm2, hc2, hav2, hly2, hsd2⟩ := adoptChildren_full (P := P) r2
        exact ⟨hm2.trans hm1, hc2.trans hc1, hav1.trans hav2, hly1.trans hly2, hsd1.trans hsd2⟩
      · simp only [hrt, ↓reduceIte] at ran
        by_cases hpf : (!k.tasks.toList.any (!·.2.pfExiting)) = true
        · simp only [hpf, ↓reduceIte] at ran; cases ran; exact ⟨rfl, reparentChildren_avoid P k _ _ _⟩
        · simp only [hpf, ↓reduceIte] at ran
          obtain ⟨⟨reaper, _⟩, c1, r1, ran⟩ := run_bind_ok ran
          have hm1 := reads_reaperChoice tid r1
          dsimp only at ran
          split at ran
          · obtain ⟨upd1, c2, r2, ran⟩ := run_bind_ok ran
            obtain ⟨hm2, hc2, hav2, hly2, hsd2⟩ := passOverAncestors_full (P := P) r2
            obtain ⟨⟨upd2, adopter⟩, c3, r3, r4⟩ := run_bind_ok ran
            obtain ⟨hm3, hc3, hav3, hly3, hsd3⟩ := initAdopter_full (P := P) r3
            obtain ⟨hm4, hc4, hav4, hly4, hsd4⟩ := adoptChildren_full (P := P) r4
            exact ⟨hm4.trans (hm3.trans (hm2.trans hm1)), hc4.trans (hc3.trans hc2),
              (hav2.trans hav3).trans hav4, (hly2.trans hly3).trans hly4, (hsd2.trans hsd3).trans hsd4⟩
          split at ran
          · cases hgp : k.process? ⟨reaper⟩ with
            | none => rw [hgp] at ran; dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at ran; cases ran
            | some group =>
              rw [hgp] at ran; try dsimp only at ran
              split at ran
              · cases had : k.aliveThread? ⟨reaper⟩ with
                | none => rw [had] at ran; dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at ran; cases ran
                | some adopter =>
                  rw [had] at ran; try dsimp only at ran
                  obtain ⟨upd1, c2, r2, ran⟩ := run_bind_ok ran
                  obtain ⟨hm2, hc2, hav2, hly2, hsd2⟩ := passOverAncestors_full (P := P) r2
                  obtain ⟨hm3, hc3, hav3, hly3, hsd3⟩ := adoptChildren_full (P := P) ran
                  cases hsub : group.childSubreaper.toOption with
                  | none =>
                    simp only [hsub, Option.isNone_none, ↓reduceIte] at hc3 hav3 hly3 hsd3
                    have hmod : AvoidRel P upd1 (upd1.modifyProcess ⟨reaper⟩ fun p => { p with childSubreaper := .known true }) :=
                      AvoidRel.modifyProcess P upd1 ⟨reaper⟩ _ (fun _ => rfl)
                    have hms : SideKept upd1 (upd1.modifyProcess ⟨reaper⟩ fun p => { p with childSubreaper := .known true }) :=
                      ⟨id, ReadyKept.modifyProcess upd1 ⟨reaper⟩ _ (fun _ => rfl)⟩
                    exact ⟨hm3.trans (hm2.trans hm1), hc3.trans hc2,
                      (hav2.trans hmod).trans hav3, hly2.trans hly3, (hsd2.trans hms).trans hsd3⟩
                  | some _ =>
                    simp only [hsub, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hc3 hav3 hly3 hsd3
                    exact ⟨hm3.trans (hm2.trans hm1), hc3.trans hc2,
                      hav2.trans hav3, hly2.trans hly3, hsd2.trans hsd3⟩
              · dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at ran; cases ran
          have hgo : ((do
              let updated ← (privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) k ((k.ancestors task.process).takeWhile (· != .namespaceInit))
              pure (updated.reparentChildren (k.childrenOf tid) none (.pid (BitVec.ofNat 32 reaper)))) : SysM KernelData).run c1 = .ok (u, mid) := by
            repeat' split at ran
            all_goals first | exact ran | (obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad)
          obtain ⟨upd1, c2, r2, ran⟩ := run_bind_ok hgo
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
          obtain ⟨hm2, hc2, hav2, hly2, hsd2⟩ := passOverAncestors_full (P := P) r2
          have hr := reparentChildren_avoid P upd1 (k.childrenOf tid) none (.pid (BitVec.ofNat 32 reaper))
          exact ⟨hm2.trans hm1, hr.1.trans hc2, hav2.trans hr.2.1, hly2.trans hr.2.2.1, hsd2.trans hr.2.2.2⟩
  · simp only [hc, ↓reduceIte] at ran; cases ran; exact ⟨rfl, rfl, .refl P _, .refl _, .refl _⟩

private theorem reparent_no_grew {k : KernelData} {tid : Tid} {task : Task}
    {ctx : Context} {sp start count rem : Nat} (hnotInit : task.process ≠ .namespaceInit)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.reparent) k tid task).run ctx =
      .error (.input (.grewStack sp start count rem))) : False := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent))))
  intro ran
  have hne : (task.process == .namespaceInit) = false := beq_eq_false_iff_ne.mpr hnotInit
  simp only [hne, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ran
  try dsimp only at ran
  cases hc : (k.childrenOf tid).isEmpty
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ran
    cases hs : k.aliveThread? task.process with
    | some id => simp only [hs] at ran; cases ran
    | none =>
      simp only [hs] at ran
      by_cases hrt : (((k.task? k.namespaceReaper).any (·.process == .namespaceInit) && (k.ancestors task.process).contains .namespaceInit) &&
          !((k.ancestors task.process).takeWhile (· != .namespaceInit)).any (fun pid =>
            (k.aliveThread? pid).isSome && (k.process? pid).any (·.childSubreaper.toOption != some false))) = true
      · simp only [hrt, ↓reduceIte] at ran
        rcases KWalk.run_bind_error ran with h1 | ⟨⟨upd, adopter⟩, _, _, h2⟩
        · exact initAdopter_no_grew h1
        · exact adoptChildren_no_grew h2
      · simp only [hrt, ↓reduceIte] at ran
        by_cases hpf : (!k.tasks.toList.any (!·.2.pfExiting)) = true
        · simp only [hpf, ↓reduceIte] at ran; cases ran
        · simp only [hpf, ↓reduceIte] at ran
          rcases KWalk.run_bind_error ran with h1 | ⟨⟨reaper, _⟩, c1, _, ran⟩
          · exact quiet_reaperChoice tid _ _ _ _ _ h1
          dsimp only at ran
          split at ran
          · rcases KWalk.run_bind_error ran with h2 | ⟨upd1, _, _, ran⟩
            · exact passOverAncestors_no_grew h2
            rcases KWalk.run_bind_error ran with h3 | ⟨⟨upd2, adopter⟩, _, _, h4⟩
            · exact initAdopter_no_grew h3
            · exact adoptChildren_no_grew h4
          split at ran
          · cases hgp : k.process? ⟨reaper⟩ with
            | none => rw [hgp] at ran; dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at ran; cases ran
            | some group =>
              rw [hgp] at ran; try dsimp only at ran
              split at ran
              · cases had : k.aliveThread? ⟨reaper⟩ with
                | none => rw [had] at ran; dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at ran; cases ran
                | some adopter =>
                  rw [had] at ran; try dsimp only at ran
                  rcases KWalk.run_bind_error ran with h2 | ⟨upd1, _, _, ran⟩
                  · exact passOverAncestors_no_grew h2
                  · exact adoptChildren_no_grew ran
              · dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at ran; cases ran
          have hgo : ((do
              let updated ← (privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) k ((k.ancestors task.process).takeWhile (· != .namespaceInit))
              pure (updated.reparentChildren (k.childrenOf tid) none (.pid (BitVec.ofNat 32 reaper)))) : SysM KernelData).run c1 =
              .error (.input (.grewStack sp start count rem)) := by
            repeat' split at ran
            all_goals first | exact ran | (rcases KWalk.run_bind_error ran with bad | ⟨_, _, bad, _⟩ <;> cases bad)
          rcases KWalk.run_bind_error hgo with h2 | ⟨_, _, _, h3⟩
          · exact passOverAncestors_no_grew h2
          · dsimp only [pure, StateT.run, Except.pure] at h3; cases h3
  · simp only [hc, ↓reduceIte] at ran; cases ran

private theorem retireExitTask_full (P : Nat → Prop) (k : KernelData) {tid : Tid} (hne : tid ≠ pid1)
    (pid : ProcessId) :
    AvoidRel P k (VM.retireExitTask k tid pid) ∧
    Space0Layout k (VM.retireExitTask k tid pid) ∧
    SideKept k (VM.retireExitTask k tid pid) := by
  have hsig : AvoidRel P k (k.retireSignalTarget pid tid) ∧ SideKept k (k.retireSignalTarget pid tid) := by
    unfold KernelData.retireSignalTarget; split
    · exact ⟨.refl P _, .refl _⟩
    · exact ⟨AvoidRel.modifyProcess P k pid _ (fun _ => rfl), ⟨id, ReadyKept.modifyProcess k pid _ (fun _ => rfl)⟩⟩
  have hrem (v : KernelData) : AvoidRel P v (v.rememberLeader pid) ∧ SideKept v (v.rememberLeader pid) := by
    unfold KernelData.rememberLeader; simp only [Id.run, pure]; split
    · exact ⟨AvoidRel.modifyProcess P v pid _ (fun _ => rfl), ⟨id, ReadyKept.modifyProcess v pid _ (fun _ => rfl)⟩⟩
    · exact ⟨.refl P _, .refl _⟩
  let eraseT (v : KernelData) : KernelData := { v with
    current := none
    tasks := v.tasks.erase tid
    time := { v.time with observations := v.time.observations.erase (.threadCpu tid) } }
  have herase (v : KernelData) : AvoidRel P v (eraseT v) ∧ SideKept v (eraseT v) := by
    have hpid1 : (eraseT v).task? pid1 = v.task? pid1 := by
      simp only [eraseT, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, tid_compare_eq]
      rw [ite_eq_right hne]
    refine ⟨AvoidRel.of_bss (fun _ => BssStep.of_tables rfl rfl rfl (fun other t ht => by
          simp only [eraseT, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at ht
          split at ht <;> try cases ht
          exact ⟨t, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht, rfl⟩)
          (by rw [hpid1]))
        (fun pk => pk.defaultActions)
        (fun pk i t ht => by
          simp only [eraseT, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at ht
          split at ht <;> try cases ht
          exact pk.seccomp i t (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht))
        (fun pk i t ht => by
          simp only [eraseT, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at ht
          split at ht <;> try cases ht
          exact pk.rseq i t (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht))
        (fun pk i t ht => by
          simp only [eraseT, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at ht
          split at ht <;> try cases ht
          exact pk.noNotify i t (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht))
        (fun pk => pk.noPendingExecs)
        (fun pk i t ht => by
          simp only [eraseT, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at ht
          split at ht <;> try cases ht
          exact pk.noExecPhase i t (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht))
        (fun pk i t c a ht => by
          simp only [eraseT, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at ht
          split at ht <;> try cases ht
          exact pk.noStarting i t c a (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht))
        (fun pk i t e w ht => by
          simp only [eraseT, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at ht
          split at ht <;> try cases ht
          exact pk.waits i t e w (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using ht))
        (fun pk t ht => pk.pid1Settled t (hpid1 ▸ ht))
        (fun pk => pk.sockets) (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
        (fun pk => pk.bssValid.of_sameSpace0 rfl (fun t ht => pk.bssValid.pid1Space t (hpid1 ▸ ht)) (Nat.le_refl _)),
      ⟨id, fun ready => ⟨ready.root, by rw [hpid1]; exact ready.init, ready.actions⟩⟩⟩
  unfold VM.retireExitTask
  split
  · have h1 := hrem (k.retireSignalTarget pid tid)
    have h2 := herase ((k.retireSignalTarget pid tid).rememberLeader pid)
    exact ⟨(hsig.1.trans h1.1).trans h2.1, Space0Layout.of_sameSpace0 (by
      simp only [KernelData.space?, KernelData.rememberLeader, KernelData.retireSignalTarget, Id.run]
      repeat' first | rfl | split), (hsig.2.trans h1.2).trans h2.2⟩
  · have h2 := herase (k.retireSignalTarget pid tid)
    exact ⟨hsig.1.trans h2.1, Space0Layout.of_sameSpace0 (by
      simp only [KernelData.space?, KernelData.retireSignalTarget]; split <;> rfl), hsig.2.trans h2.2⟩

private theorem modifyPeerExiting_full (P : Nat → Prop) (k : KernelData) {tid : Tid} (hne : tid ≠ pid1)
    (work : Task.ExitWork) :
    AvoidRel P k { k.modifyTask tid (fun t => { t with phase := .exiting work }) with current := none } ∧
    Space0Layout k { k.modifyTask tid (fun t => { t with phase := .exiting work }) with current := none } ∧
    SideKept k { k.modifyTask tid (fun t => { t with phase := .exiting work }) with current := none } := by
  have h1 : AvoidRel P k (k.modifyTask tid (fun t => { t with phase := .exiting work })) :=
    AvoidRel.modifyTask P k tid _ (fun _ => rfl) (fun _ h => h) (fun _ h => h) (fun _ _ h => h)
      (fun _ _ => by nofun) (fun _ _ _ _ => by nofun) (fun _ _ _ _ hw => by cases hw)
      (fun h1 _ _ => (hne h1).elim)
  have hs1 : SideKept k (k.modifyTask tid (fun t => { t with phase := .exiting work })) :=
    ⟨id, fun ready => ⟨ready.root, by
      have h := ready.init; rw [task?_modifyTask, ite_eq_right hne]; exact h, ready.actions⟩⟩
  exact ⟨h1.trans (AvoidRel.current P _ none), Space0Layout.of_sameSpace0 rfl, hs1.trans SideKept.of_same⟩

/-- A retry during peer exit comes from the selected task's child-TID store or
from its robust-list and clear-child-TID cleanup. -/
def PeerExitFault (sid start count rem : Nat) : Prop :=
  ∃ (c : Context) (tid : Tid) (t : Task), PrefixData c.kernel ∧ c.kernel.current = some tid ∧
    c.kernel.task? tid = some t ∧ tid ≠ pid1 ∧
    ((∃ a v, (writeUser32 a v).run c = .error (.input (.grewStack sid start count rem))) ∨
     (∃ shared, (Exit.cleanup tid t shared).run c = .error (.input (.grewStack sid start count rem))))

private structure GroupGrowth (k : KernelData) (sid start count rem : Nat) : Prop where
  valid : ValidGrowthTarget k sid start count
  fault : PeerExitFault sid start count rem

private theorem GroupGrowth.pullback {k u sid start count rem} (g : GroupGrowth u sid start count rem)
    (layout : Space0Layout k u) (pk : PrefixData k) : GroupGrowth k sid start count rem :=
  ⟨g.valid.pullback layout pk, g.fault⟩

private theorem exitAdvance_peer_fault {P : Nat → Prop} {work : Task.ExitWork} {clear : Option Bool}
    {ctx : Context} {tid : Tid} {task : Task}
    (pk : PrefixData ctx.kernel) (hcur : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some task) (hne : tid ≠ pid1)
    (hnotInit : task.process ≠ .namespaceInit) :
    (∀ {out last}, (Exit.advance work clear).run ctx = .ok (out, last) →
      AvoidRel P ctx.kernel last.kernel ∧ Space0Layout ctx.kernel last.kernel ∧
      SideKept ctx.kernel last.kernel ∧ Walk.NoRestore out) ∧
    (∀ {sp start count rem}, (Exit.advance work clear).run ctx =
        .error (.input (.grewStack sp start count rem)) →
      ValidGrowthTarget ctx.kernel sp start count ∧ work.stage = .cleanup ∧ PeerExitFault sp start count rem) := by
  have hpeerCur : (some tid : Option Tid) ≠ some pid1 := fun e => hne (Option.some.inj e)
  have hspNe : task.space ≠ ⟨0⟩ := pk.peer_space_ne_zero hne found
  constructor
  · intro out last ran
    unfold Exit.advance at ran
    obtain ⟨caller, c1, r1, ran⟩ := run_bind_ok ran
    obtain ⟨eq1, sel1⟩ := run_getCurrent r1; rw [eq1] at ran
    obtain rfl : tid = caller := Option.some.inj (hcur.symm.trans sel1)
    obtain ⟨running, c2, r2, ran⟩ := run_bind_ok ran
    obtain ⟨eq2, cur2⟩ := run_getCurrentTask r2; rw [eq2] at ran
    obtain rfl : task = running := by simpa [KernelData.currentTask?, hcur, found] using cur2
    have ran := Transfers.run_get_bind ran; dsimp only at ran
    cases hst : work.stage with
    | cleanup =>
      rw [hst] at ran; dsimp only at ran
      cases hcid : work.childTidStore with
      | some addr =>
        simp only [hcid] at ran
        obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran
        have h3 := (Action.write32 P (some tid) addr _ (.inl hpeerCur)).ok pk hcur r3
        obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran
        cases r4; cases ran; dsimp only
        have h4 := modifyPeerExiting_full P c3.kernel hne { work with stage := .cleanup, childTidStore := none }
        exact ⟨h3.2.1.trans h4.1, h3.2.2.1.trans h4.2.1, h3.2.2.2.trans h4.2.2,
          fun _ _ => nofun, fun _ _ => nofun⟩
      | none =>
        simp only [hcid] at ran
        cases hpf : work.pfExiting with
        | false =>
          simp only [hpf, Bool.not_false, ↓reduceIte] at ran
          obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran
          cases r3; cases ran; dsimp only
          let st' := ((ctx.kernel.process? task.process).bind (·.groupExit)).getD work.status
          have h3 := modifyPeerExiting_full P ctx.kernel hne
            { work with status := st', stage := .cleanup, childTidStore := none, pfExiting := true }
          exact ⟨h3.1, h3.2.1, h3.2.2, fun _ _ => nofun, fun _ _ => nofun⟩
        | true =>
          simp only [hpf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
          obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran
          have h3 := (exitCleanup_peer P hpeerCur tid task _).ok pk hcur r3
          obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran
          cases r4; cases ran; dsimp only
          have h4 := modifyPeerExiting_full P c3.kernel hne
            { work with stage := .release, childTidStore := none, pfExiting := true }
          exact ⟨h3.2.1.trans h4.1, h3.2.2.1.trans h4.2.1, h3.2.2.2.trans h4.2.2,
            fun _ _ => nofun, fun _ _ => nofun⟩
    | release =>
      rw [hst] at ran; dsimp only at ran
      obtain ⟨_, c3, lifted, ranL⟩ := run_bind_ok ran
      obtain ⟨hrel, -⟩ := Execs.run_liftM_gap_ok lifted
      obtain ⟨_, c4, set, ran⟩ := run_bind_ok ranL
      rw [setReleased_run] at set; cases set; cases ran
      have h1 := modifyPeerExiting_full P ctx.kernel hne { work with stage := .notify }
      obtain ⟨av2, sd2, ly2, _⟩ := releaseDeparted_peer (P := P) (h1.1.prefixData pk) hspNe hrel
      exact ⟨h1.1.trans av2, h1.2.1.trans ly2, h1.2.2.trans sd2, fun _ _ => nofun, fun _ _ => nofun⟩
    | notify =>
      rw [hst] at ran; dsimp only at ran
      have hret := retireExitTask_full P ctx.kernel hne task.process
      obtain ⟨k3, c3, r3, ran⟩ := run_bind_ok ran
      obtain ⟨hm3, _, hav3, hly3, hsd3⟩ := reparent_full (P := P) hnotInit r3
      split at ran
      · obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran; cases r4; cases ran
        exact ⟨hret.1.trans hav3, hret.2.1.trans hly3, hret.2.2.trans hsd3, fun _ _ => nofun, fun _ _ => nofun⟩
      · obtain ⟨_, c4, _, ran⟩ := run_bind_ok ran
        split at ran
        · obtain ⟨⟨fin, evs⟩, c5, r5, ran⟩ := run_bind_ok ran
          have hfin := Walk.run_liftM_gap r5
          obtain ⟨_, c6, r6, ran⟩ := run_bind_ok ran; cases r6; cases ran
          obtain ⟨_, hav5, hly5, hsd5⟩ := finishProcess_full (P := P) hfin
          exact ⟨(hret.1.trans hav3).trans hav5, (hret.2.1.trans hly3).trans hly5,
            (hret.2.2.trans hsd3).trans hsd5, fun _ _ => nofun, fun _ _ => nofun⟩
        · first | cases ran | (obtain ⟨_, _, bad, _⟩ := run_bind_ok ran; cases bad)
  · intro sp start count rem ran
    unfold Exit.advance at ran
    rcases KWalk.run_bind_error ran with h1 | ⟨caller, c1, r1, ran⟩
    · unfold getCurrent at h1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1; split at h1 <;> cases h1
    obtain ⟨eq1, sel1⟩ := run_getCurrent r1; rw [eq1] at ran
    obtain rfl : tid = caller := Option.some.inj (hcur.symm.trans sel1)
    rcases KWalk.run_bind_error ran with h2 | ⟨running, c2, r2, ran⟩
    · unfold getCurrentTask at h2; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h2; split at h2 <;> cases h2
    obtain ⟨eq2, cur2⟩ := run_getCurrentTask r2; rw [eq2] at ran
    obtain rfl : task = running := by simpa [KernelData.currentTask?, hcur, found] using cur2
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
    cases hst : work.stage with
    | cleanup =>
      rw [hst] at ran; dsimp only at ran
      cases hcid : work.childTidStore with
      | some addr =>
        simp only [hcid] at ran
        rcases KWalk.run_bind_error ran with h3 | ⟨_, _, _, ran⟩
        · exact ⟨(Action.write32 P (some tid) addr _ (.inl hpeerCur)).grew pk hcur h3, rfl, ctx, tid, task, pk, hcur, found, hne, .inl ⟨addr, _, h3⟩⟩
        · rcases KWalk.run_bind_error ran with h4 | ⟨_, _, _, h5⟩
          · unfold modifyKernel setKernel at h4; simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind] at h4; cases h4
          · cases h5
      | none =>
        simp only [hcid] at ran
        cases hpf : work.pfExiting with
        | false =>
          simp only [hpf, Bool.not_false, ↓reduceIte] at ran
          rcases KWalk.run_bind_error ran with h3 | ⟨_, _, _, h4⟩
          · unfold modifyKernel setKernel at h3; simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind] at h3; cases h3
          · cases h4
        | true =>
          simp only [hpf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
          rcases KWalk.run_bind_error ran with h3 | ⟨_, _, _, ran⟩
          · exact ⟨(exitCleanup_peer P hpeerCur tid task _).grew pk hcur h3, rfl, ctx, tid, task, pk, hcur, found, hne, .inr ⟨_, h3⟩⟩
          · rcases KWalk.run_bind_error ran with h4 | ⟨_, _, _, h5⟩
            · unfold modifyKernel setKernel at h4; simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind] at h4; cases h4
            · cases h5
    | release =>
      rw [hst] at ran; dsimp only at ran
      rcases KWalk.run_bind_error ran with h3 | ⟨_, _, _, ran⟩
      · obtain ⟨_, gap⟩ := run_liftM_gap_error h3; cases gap
      · rcases KWalk.run_bind_error ran with h4 | ⟨_, _, _, h5⟩
        · rw [setReleased_run] at h4; cases h4
        · cases h5
    | notify =>
      rw [hst] at ran; dsimp only at ran
      rcases KWalk.run_bind_error ran with h3 | ⟨k3, _, _, ran⟩
      · exact (reparent_no_grew hnotInit h3).elim
      split at ran
      · rcases KWalk.run_bind_error ran with h4 | ⟨_, _, _, h5⟩
        · unfold setKernel at h4; simp only [StateT.run_modify] at h4; cases h4
        · cases h5
      · rcases KWalk.run_bind_error ran with h4 | ⟨_, _, _, ran⟩
        · rw [Files.check_init_exit_eq] at h4
          unfold liftRequire at h4
          cases _ : task.process.requireNotGlobalInit k3.hostFacts.nestedPidNamespace with
          | ok _ => simp [‹_›] at h4; cases h4
          | error e =>
            simp [‹_›] at h4
            have heq : e.stop = .input (.grewStack sp start count rem) := Except.error.inj h4
            have : e.stop ≠ .input (.grewStack sp start count rem) := by unfold MissingFact.stop; split <;> nofun
            exact (this heq).elim
        split at ran
        · rcases KWalk.run_bind_error ran with h5 | ⟨_, _, _, ran⟩
          · cases hfp : k3.finishProcess task.process _ _ <;> (rw [hfp] at h5; cases h5)
          · rcases KWalk.run_bind_error ran with h6 | ⟨_, _, _, h7⟩
            · simp only [StateT.run_modify] at h6; cases h6
            · cases h7
        · rcases KWalk.run_bind_error ran with h5 | ⟨_, _, h5, _⟩ <;> cases h5

private theorem exitAdvance_peer {P : Nat → Prop} {work : Task.ExitWork} {clear : Option Bool}
    {ctx : Context} {tid : Tid} {task : Task}
    (pk : PrefixData ctx.kernel) (hcur : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some task) (hne : tid ≠ pid1)
    (hnotInit : task.process ≠ .namespaceInit) :
    (∀ {out last}, (Exit.advance work clear).run ctx = .ok (out, last) →
      AvoidRel P ctx.kernel last.kernel ∧ Space0Layout ctx.kernel last.kernel ∧
      SideKept ctx.kernel last.kernel ∧ Walk.NoRestore out) ∧
    (∀ {sp start count rem}, (Exit.advance work clear).run ctx =
        .error (.input (.grewStack sp start count rem)) →
      ValidGrowthTarget ctx.kernel sp start count ∧ work.stage = .cleanup) := by
  have frame := @exitAdvance_peer_fault P work clear ctx tid task pk hcur found hne hnotInit
  exact ⟨frame.1, fun failed => ⟨(frame.2 failed).1,(frame.2 failed).2.1⟩⟩

/-- Release and notification run at the original kernel. Only the cleanup stage can
request a stack-growth retry while exit is being advanced. -/
theorem final_stage_raw {k : KernelData} {work : Task.ExitWork} {answers cpu r tid task}
    (pk : PrefixData k) (current : k.current = some tid) (found : k.task? tid = some task)
    (peer : tid ≠ pid1) (otherProcess : task.process ≠ .namespaceInit) (stage : work.stage ≠ .cleanup)
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) :
    ∃ last : Context, (Exit.advance work).run {kernel := k, answers, cpu, failedGrowths := some []} =
      .ok (r.outcome, last) ∧ r.kernel = last.kernel := by
  obtain ⟨last, wrapped, kernel⟩ := Walk.runOutcome_ok ran
  let start : Context := {kernel := k, answers, cpu}
  let c := {start with failedGrowths := some []}
  change (growingStacks (Exit.advance work)).run start = .ok (r.outcome,last) at wrapped
  cases raw : (Exit.advance work).run c with
  | error err =>
    have noGrowth : ∀ sid first count rem, err ≠ .input (.grewStack sid first count rem) := by
      rintro sid first count rem rfl
      exact stage (((exitAdvance_peer (P := fun _ => False) (ctx := c) pk current found peer otherProcess).2 raw).2)
    rw [VM.growingStacks_run_error _ start err raw noGrowth] at wrapped
    contradiction
  | ok value =>
    obtain ⟨out, actual⟩ := value
    rw [VM.growingStacks_run_ok _ start actual out raw] at wrapped
    cases wrapped
    exact ⟨actual, rfl, kernel⟩

theorem advanceExit_reads {P : Nat → Prop} {k : KernelData} {work : Task.ExitWork}
    {answers cpu r} {tid : Tid} {task : Task}
    (pk : PrefixData k) (hcur : k.current = some tid) (found : k.task? tid = some task)
    (hne : tid ≠ pid1) (hnotInit : task.process ≠ .namespaceInit)
    (done : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome ∧
      (work.stage = .cleanup → r.outcome = .exits ∧ KernelFrame.ParentReads k r.kernel) := by
  obtain ⟨last, body, hkern⟩ := Walk.runOutcome_ok done
  rw [hkern]
  unfold Syscalls.advanceExit at body
  let initCtx : Context := { kernel := k, answers := answers, cpu := cpu }
  have pk0 : PrefixData initCtx.kernel := pk
  have hcur0 : initCtx.kernel.current = some tid := hcur
  have found0 : initCtx.kernel.task? tid = some task := found
  change AvoidRel P initCtx.kernel last.kernel ∧ SideKept initCtx.kernel last.kernel ∧ Walk.NoRestore r.outcome ∧
    (work.stage = .cleanup → r.outcome = .exits ∧ KernelFrame.ParentReads initCtx.kernel last.kernel)
  change (growingStacks (Exit.advance work)).run initCtx = .ok (r.outcome, last) at body
  unfold growingStacks at body
  dsimp only [StateT.run] at body
  generalize fuelEq : initCtx.answers.length + 1 = fuel at body
  generalize stateEq : initCtx.kernel = state at body pk0 hcur0 found0 ⊢
  generalize answersEq : initCtx.answers = ans at body
  clear fuelEq stateEq answersEq pk hcur found
  induction fuel generalizing state ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at body => lhs; whnf
    split at body
    · rename_i sp start count rem hstep
      dsimp only at body
      split at body
      · rename_i stack hmap
        have hgrow : AvoidRel P state (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind) := by
          by_cases hpeer : (⟨sp⟩ : AddressSpaceId) ≠ ⟨0⟩
          · exact AvoidRel.grow_peer P state hpeer start count stack.permissions stack.kind
          · have hzero : sp = 0 := by
              have : (⟨sp⟩ : AddressSpaceId) = ⟨0⟩ := Classical.not_not.mp hpeer
              exact congrArg AddressSpaceId.val this
            subst hzero
            exact AvoidRel.grow_zero hmap (fun pk' =>
              ((exitAdvance_peer (P := P) pk' hcur0 found0 hne hnotInit).2 hstep).1)
        have hqG := Quiet.grow state ⟨sp⟩ start count stack.permissions stack.kind
        have hsideG := SideKept.grow state ⟨sp⟩ start count stack.permissions stack.kind
        obtain ⟨hih, hsih, hnr, reads⟩ := ih _ (hgrow.prefixData pk0) (hqG.current.trans hcur0)
          (by simpa only [KernelData.task?, hqG.tasks] using found0) _ body
        have target := ((exitAdvance_peer (P := P) pk0 hcur0 found0 hne hnotInit).2 hstep).1
        exact ⟨hgrow.trans hih, hsideG.trans hsih, hnr, fun st =>
          ⟨(reads st).1, (KernelFrame.ParentReads.grow target hmap).trans (reads st).2⟩⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj body)
      obtain ⟨hav, _, hsd, hnr⟩ := (exitAdvance_peer (P := P) pk0 hcur0 found0 hne hnotInit).1 accepted
      refine ⟨hav, hsd, hnr, ?_⟩
      intro stage
      obtain ⟨out, m, next, stores, eq⟩ := Procs.exit_cleanup_stores pk0.waits hcur0 found0 stage accepted
      refine ⟨out, ?_⟩
      rw [eq]
      have copy := KernelFrame.ParentReads.of_stores stores hne (fun i h => Option.some.inj (h.symm.trans hcur0))
      let marked := m.modifyTask tid (fun t => {t with phase := .exiting next})
      have mark : KernelFrame.ParentReads m marked := .of_same (PageStep.modifyTask m tid (fun t => {t with phase := .exiting next}) (fun _ => rfl))
      exact (copy.trans mark).trans (.of_tables (u := {marked with current := none}))
    · contradiction

theorem advanceExit_peer {P : Nat → Prop} {k : KernelData} {work : Task.ExitWork}
    {answers cpu r} {tid : Tid} {task : Task}
    (pk : PrefixData k) (hcur : k.current = some tid) (found : k.task? tid = some task)
    (hne : tid ≠ pid1) (hnotInit : task.process ≠ .namespaceInit)
    (done : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome := by
  obtain ⟨avoid, side, out, _⟩ := advanceExit_reads (P := P) pk hcur found hne hnotInit done
  exact ⟨avoid, side, out⟩

private theorem exitAdvance_preserves_process {t0 : Tid} {cl : Option Bool}
    {work : Task.ExitWork} {ca cb : Context} {out : Outcome}
    (ht0' : t0 ≠ pid1) (pka : PrefixData ca.kernel) (hca : ca.kernel.current = some t0)
    (hnia : ∀ t, ca.kernel.task? t0 = some t → t.process ≠ .namespaceInit)
    (radv : (Exit.advance work cl).run ca = .ok (out, cb)) :
    ∀ id t, cb.kernel.task? id = some t → ∃ old, ca.kernel.task? id = some old ∧ t.process = old.process := by
  intro id t ht
  unfold Exit.advance at radv
  obtain ⟨caller, _, rc1, radv⟩ := run_bind_ok radv
  obtain ⟨eq1, sel1⟩ := run_getCurrent rc1; rw [eq1] at radv
  obtain rfl : t0 = caller := Option.some.inj (hca.symm.trans sel1)
  obtain ⟨running, _, rc2, radv⟩ := run_bind_ok radv
  obtain ⟨eq2, cur2⟩ := run_getCurrentTask rc2; rw [eq2] at radv
  have hft0 : ca.kernel.task? t0 = some running := by simpa [KernelData.currentTask?, hca] using cur2
  have radv := Transfers.run_get_bind radv; dsimp only at radv
  cases hstg : work.stage <;> rw [hstg] at radv <;> dsimp only at radv
  · cases hcid : work.childTidStore <;> simp only [hcid] at radv
    · cases hpf : work.pfExiting <;> simp only [hpf, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at radv
      · obtain ⟨_, _, rmod, rfin⟩ := run_bind_ok radv; cases rmod; cases rfin; dsimp only at ht
        change (ca.kernel.modifyTask t0 _).task? id = some t at ht
        rw [task?_modifyTask] at ht; split at ht
        · rename_i heq; rw [← heq]
          cases h0 : ca.kernel.task? t0 <;> rw [h0] at ht <;> cases ht; exact ⟨_, rfl, rfl⟩
        · exact ⟨t, ht, rfl⟩
      · obtain ⟨_, ccl, rcl, radv⟩ := run_bind_ok radv
        obtain ⟨_, _, rmod, rfin⟩ := run_bind_ok radv; cases rmod; cases rfin; dsimp only at ht
        have hcl := Walk.Leaves.cleanup t0 _ _ rcl
        change (ccl.kernel.modifyTask t0 _).task? id = some t at ht
        rw [task?_modifyTask] at ht; split at ht
        · rename_i heq; rw [← heq]
          cases h0 : ccl.kernel.task? t0 <;> rw [h0] at ht <;> cases ht
          obtain ⟨old, was, _, _, hgrp, _⟩ := hcl.tasks t0 _ h0
          exact ⟨old, was, hgrp⟩
        · obtain ⟨old, was, _, _, hgrp, _⟩ := hcl.tasks id t ht
          exact ⟨old, was, hgrp⟩
    · obtain ⟨_, cw, rw32, radv⟩ := run_bind_ok radv
      obtain ⟨_, _, rmod, rfin⟩ := run_bind_ok radv; cases rmod; cases rfin; dsimp only at ht
      have hqw := Walk.Quiets.write32 _ _ rw32
      change (cw.kernel.modifyTask t0 _).task? id = some t at ht
      rw [task?_modifyTask] at ht; split at ht
      · rename_i heq; rw [← heq]
        cases h0 : cw.kernel.task? t0 with
        | none => rw [h0] at ht; cases ht
        | some old =>
          rw [h0] at ht; cases ht
          exact ⟨old, by simpa only [KernelData.task?, hqw.tasks] using h0, rfl⟩
      · exact ⟨t, by simpa only [KernelData.task?, hqw.tasks] using ht, rfl⟩
  · obtain ⟨_, _, lifted, radvL⟩ := run_bind_ok radv
    obtain ⟨hrel, -⟩ := Execs.run_liftM_gap_ok lifted
    obtain ⟨_, _, set, rfin⟩ := run_bind_ok radvL
    rw [setReleased_run] at set; cases set; cases rfin
    have hspNe := pka.peer_space_ne_zero ht0' hft0
    have h1 := modifyPeerExiting_full (fun _ => False) ca.kernel ht0' { work with stage := .notify }
    obtain ⟨_, _, _, htk, _, _⟩ := releaseDeparted_peer (P := fun _ => False) (h1.1.prefixData pka) hspNe hrel
    simp only [KernelData.task?, htk] at ht
    change (ca.kernel.modifyTask t0 _).task? id = some t at ht
    rw [task?_modifyTask] at ht; split at ht
    · rename_i heq; rw [← heq]
      cases h0 : ca.kernel.task? t0 <;> rw [h0] at ht <;> cases ht; exact ⟨_, rfl, rfl⟩
    · exact ⟨t, ht, rfl⟩
  · obtain ⟨k3, _, rrep, radv⟩ := run_bind_ok radv
    have hretTasks : ∀ x tx, (VM.retireExitTask ca.kernel t0 running.process).task? x = some tx →
        ca.kernel.task? x = some tx := by
      intro x tx hx; unfold VM.retireExitTask at hx
      split at hx
      · simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at hx
        split at hx; · cases hx
        have htkRem : ∀ (v : KernelData), (v.rememberLeader running.process).tasks = v.tasks := by
          intro v; unfold KernelData.rememberLeader; simp only [Id.run, pure]; repeat' split
          all_goals rfl
        have htkSig : (ca.kernel.retireSignalTarget running.process t0).tasks = ca.kernel.tasks := by
          unfold KernelData.retireSignalTarget; split <;> rfl
        rw [htkRem, htkSig] at hx
        simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using hx
      · simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at hx
        split at hx; · cases hx
        have htkSig : (ca.kernel.retireSignalTarget running.process t0).tasks = ca.kernel.tasks := by
          unfold KernelData.retireSignalTarget; split <;> rfl
        rw [htkSig] at hx
        simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using hx
    have hrepTasks : ∀ {kA kB : KernelData} {t1 : Task} {cA cB : Context},
        t1.process ≠ .namespaceInit →
        ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.reparent) kA t0 t1).run cA = .ok (kB, cB) →
        ∀ x tx, kB.task? x = some tx → ∃ old, kA.task? x = some old ∧ tx.process = old.process := by
      intro kA kB t1 cA cB hni1 hr1
      have hreap : ∀ (k0 : KernelData) p x tx, (k0.reapProcess p).task? x = some tx →
          ∃ old, k0.task? x = some old ∧ tx.process = old.process := by
        intro k0 p x tx hx
        simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at hx
        obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hx
        refine ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was, ?_⟩
        cases old.phase <;> first | rfl | (rename_i _ w; cases w <;> first | rfl | (rename_i tgt _ _; cases tgt <;> first | rfl | (dsimp only; split <;> rfl)))
      have hrepc : ∀ (k0 : KernelData) cs par ext, (k0.reparentChildren cs par ext).tasks = k0.tasks := by
        intro k0 cs par ext; unfold KernelData.reparentChildren
        induction cs generalizing k0 with | nil => rfl | cons _ _ ih0 => exact ih0 _
      have hwake : ∀ (k0 : KernelData) p o s x tx, (k0.wakeForSignal p o s).1.task? x = some tx →
          ∃ old, k0.task? x = some old ∧ tx.process = old.process := by
        intro k0 p o s x tx hx; unfold KernelData.wakeForSignal at hx; dsimp only [Id.run, pure, bind] at hx
        repeat' split at hx
        all_goals first
          | exact ⟨tx, hx, rfl⟩
          | (rw [task?_modifyTask] at hx; split at hx
             · rename_i heq; rw [← heq]
               obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hx
               exact ⟨old, by simpa only [KernelData.task?, KernelData.modifyProcess] using was, rfl⟩
             · exact ⟨tx, by simpa only [KernelData.task?, KernelData.modifyProcess] using hx, rfl⟩)
      have hprep : ∀ {k0 k1 : KernelData} {p b}, k0.prepareParentNotification p = .ok (k1, b) →
          ∀ x tx, k1.task? x = some tx → ∃ old, k0.task? x = some old ∧ tx.process = old.process := by
        intro k0 k1 p b hp x tx hx
        unfold KernelData.prepareParentNotification at hp; simp only [bind, pure, Except.bind, Except.pure] at hp
        cases hch : k0.process? p with
        | none => simp only [hch] at hp; cases hp
        | some child =>
          simp only [hch] at hp
          cases how : child.parentThread with
          | none => simp only [how] at hp; split at hp <;> cases hp <;> exact ⟨tx, hx, rfl⟩
          | some owner =>
            simp only [how] at hp
            cases hrec : k0.task? owner with
            | none => simp only [hrec] at hp; cases hp
            | some recT =>
              simp only [hrec] at hp
              cases hpar : k0.process? recT.process with
              | none => simp only [hpar] at hp; cases hp
              | some parP =>
                simp only [hpar] at hp
                split at hp
                · split at hp <;> cases hp; exact hreap _ _ x tx hx; exact ⟨tx, hx, rfl⟩
                · split at hp
                  · cases hp; exact ⟨tx, hx, rfl⟩
                  · split at hp <;> cases hp; exact hreap _ _ x tx hx; exact ⟨tx, hx, rfl⟩
      have hqpn : ∀ {k0 k1 : KernelData} {p a xs rs}, k0.queueParentNotification p a xs = some (k1, rs) →
          ∀ x tx, k1.task? x = some tx → ∃ old, k0.task? x = some old ∧ tx.process = old.process := by
        intro k0 k1 p a xs rs hq x tx hx
        unfold KernelData.queueParentNotification at hq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hq
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pkt⟩ := hq
        have hdone : ∀ {k2 : KernelData} {r : List Answer} (c : Bool),
            (if c = true then k2.reapProcess p else k2, r) = (k1, rs) →
            (∀ y ty, k2.task? y = some ty → ∃ old, k0.task? y = some old ∧ ty.process = old.process) →
            ∃ old, k0.task? x = some old ∧ tx.process = old.process := by
          intro k2 r c eq hk2; have f := congrArg Prod.fst eq; dsimp only at f
          cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at f <;> rw [← f] at hx
          · exact hk2 x tx hx
          · obtain ⟨m, hm, hp1⟩ := hreap _ _ x tx hx
            obtain ⟨old, ho, hp2⟩ := hk2 x m hm
            exact ⟨old, ho, hp1.trans hp2⟩
        split at pkt <;> try simp only [Option.bind_some, Option.some.injEq] at pkt
        all_goals first | exact hdone _ pkt (hwake _ _ _ _) | contradiction | skip
        obtain ⟨_, _, rep⟩ := Option.bind_eq_some_iff.mp pkt
        split at rep <;> first | exact hdone _ (Option.some.inj rep) (hwake _ _ _ _) | skip
        split at rep <;> first | exact hdone _ (Option.some.inj rep) (hwake _ _ _ _) | contradiction
      have hpoa : ∀ {k0 k1 : KernelData} {xs c0 c1},
          ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) k0 xs).run c0 = .ok (k1, c1) →
          k1.tasks = k0.tasks := by
        intro k0 k1 xs c0 c1 hp
        revert hp
        run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
          `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.passOverAncestors))))
        intro hp
        dsimp only at hp
        obtain ⟨_, _, rlp, rfn⟩ := run_bind_ok hp; cases rfn; clear hp
        induction xs generalizing k0 c0 with
        | nil => cases rlp; rfl
        | cons a rest ih0 =>
          rw [List.forIn_cons] at rlp; obtain ⟨_, m0, r1, r2⟩ := run_bind_ok rlp
          split at r1
          · cases hopt : (k0.process? a).bind (·.childSubreaper.toOption) with
            | none =>
              rw [hopt] at r1; cases r1; dsimp only at r2
              exact (ih0 r2).trans (by rfl)
            | some b =>
              rw [hopt] at r1
              cases b with
              | true =>
                dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run_bind, StateT.run, bind, Except.bind] at r1
                cases r1
              | false => cases r1; dsimp only at r2; exact ih0 r2
          · cases r1; dsimp only at r2; exact ih0 r2
      have hia : ∀ {k0 k1 : KernelData} {a c0 c1},
          ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.initAdopter) k0).run c0 = .ok ((k1, a), c1) →
          k1.tasks = k0.tasks := by
        intro k0 k1 a c0 c1 hi
        revert hi
        run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
          `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.initAdopter))))
        intro hi
        cases ha0 : k0.aliveThread? .namespaceInit with
        | none => rw [ha0] at hi; cases hi; rfl
        | some _ =>
          rw [ha0] at hi; dsimp only at hi; split at hi; · cases hi; rfl
          cases hp0 : k0.process? .namespaceInit with
          | none => rw [hp0] at hi; cases hi; rfl
          | some initP =>
            rw [hp0] at hi; try dsimp only at hi
            cases hsub : initP.childSubreaper.toOption with
            | some b => rw [hsub] at hi; cases b <;> (cases hi; rfl)
            | none =>
              rw [hsub] at hi
              obtain ⟨ans, _, _, r2⟩ := run_bind_ok hi
              cases ans <;> (cases r2; rfl)
      have hadopt : ∀ {k0 k1 : KernelData} {cs a c0 c1},
          ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.adoptChildren) k0 cs a).run c0 = .ok (k1, c1) →
          ∀ x tx, k1.task? x = some tx → ∃ old, k0.task? x = some old ∧ tx.process = old.process := by
        intro k0 k1 cs a c0 c1 ha
        revert ha
        run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
          `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.adoptChildren))))
        intro ha
        have hlp : ∀ (ys : List ProcessId) (acc : KernelData) (c l : Context) (res : KernelData),
            ((forIn ys acc fun pid kernel => do
              let (prepared, _) ← liftM ((kernel.prepareParentNotification pid).mapError Stop.gap)
              pure (ForInStep.yield prepared)) : SysM KernelData).run c = .ok (res, l) →
            ∀ x tx, res.task? x = some tx → ∃ old, acc.task? x = some old ∧ tx.process = old.process := by
          intro ys; induction ys with
          | nil => intro _ _ _ _ h x tx hx; cases h; exact ⟨tx, hx, rfl⟩
          | cons _ _ ih0 =>
            intro acc c l res h x tx hx; rw [List.forIn_cons] at h
            obtain ⟨_, m, r1, r2⟩ := run_bind_ok h; obtain ⟨pr, m1, rp, r1'⟩ := run_bind_ok r1; cases r1'
            obtain ⟨mid, hm, hp1⟩ := ih0 pr.1 m l res r2 x tx hx
            obtain ⟨old, ho, hp2⟩ := hprep (Walk.run_liftM_gap rp) x mid hm
            exact ⟨old, ho, hp1.trans hp2⟩
        have hrc := hrepc k0 cs (some a) .unknown
        cases hzs : cs.filter (fun pid => ((k0.reparentChildren cs (some a) .unknown).process? pid).any (·.exitStatus.isSome)) with
        | nil => simp only [hzs] at ha; cases ha; intro x tx hx; exact ⟨tx, by simpa only [KernelData.task?, hrc] using hx, rfl⟩
        | cons _ _ =>
          simp only [hzs] at ha
          obtain ⟨⟨pr, q⟩, _, r1, ha⟩ := run_bind_ok ha
          dsimp only at ha; cases q with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ha
            obtain ⟨_, _, rlp, rfn⟩ := run_bind_ok ha; cases rfn
            intro x tx hx
            obtain ⟨mid, hm, hp1⟩ := hlp _ _ _ _ _ rlp x tx hx
            obtain ⟨old, ho, hp2⟩ := hprep (Walk.run_liftM_gap r1) x mid hm
            exact ⟨old, by simpa only [KernelData.task?, hrc] using ho, hp1.trans hp2⟩
          | true =>
            simp only [↓reduceIte] at ha
            obtain ⟨alloc, c2, _, ha⟩ := run_bind_ok ha
            cases alloc <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha <;>
            · obtain ⟨pid, c3, _, ha⟩ := run_bind_ok ha
              obtain ⟨queued, c4, r4, ha⟩ := run_bind_ok ha
              obtain ⟨rest, hq, -⟩ := readWith_ok r4
              obtain ⟨_, _, rlp, rfin⟩ := run_bind_ok ha; cases rfin
              intro x tx hx
              obtain ⟨mid, hm, hp1⟩ := hlp _ _ _ _ _ rlp x tx hx
              obtain ⟨old, ho, hp2⟩ := hqpn hq x mid hm
              exact ⟨old, by simpa only [KernelData.task?, hrc] using ho, hp1.trans hp2⟩
      revert hr1
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.reparent))))
      intro hr1
      have hne1 : (t1.process == .namespaceInit) = false := beq_eq_false_iff_ne.mpr hni1
      simp only [hne1, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hr1
      try dsimp only at hr1
      cases hc1 : (kA.childrenOf t0).isEmpty
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hr1
        cases hs1 : kA.aliveThread? t1.process with
        | some id => simp only [hs1] at hr1; cases hr1; exact fun x tx hx => ⟨tx, by simpa only [KernelData.task?, hrepc] using hx, rfl⟩
        | none =>
          simp only [hs1] at hr1
          by_cases hrt1 : (((kA.task? kA.namespaceReaper).any (·.process == .namespaceInit) && (kA.ancestors t1.process).contains .namespaceInit) &&
              !((kA.ancestors t1.process).takeWhile (· != .namespaceInit)).any (fun pid =>
                (kA.aliveThread? pid).isSome && (kA.process? pid).any (·.childSubreaper.toOption != some false))) = true
          · simp only [hrt1, ↓reduceIte] at hr1
            obtain ⟨⟨_, _⟩, _, r1, r2⟩ := run_bind_ok hr1
            intro x tx hx; obtain ⟨old, ho, hp⟩ := hadopt r2 x tx hx
            exact ⟨old, by simpa only [KernelData.task?, hia r1] using ho, hp⟩
          · simp only [hrt1, ↓reduceIte] at hr1
            by_cases hpf1 : (!kA.tasks.toList.any (!·.2.pfExiting)) = true
            · simp only [hpf1, ↓reduceIte] at hr1; cases hr1
              exact fun x tx hx => ⟨tx, by simpa only [KernelData.task?, hrepc] using hx, rfl⟩
            · simp only [hpf1, ↓reduceIte] at hr1
              obtain ⟨ans, cA1, _, hr1⟩ := run_bind_ok hr1
              obtain ⟨reaper, valid⟩ := ans
              dsimp only at hr1
              split at hr1
              · obtain ⟨_, _, r2, hr1⟩ := run_bind_ok hr1
                obtain ⟨⟨_, _⟩, _, r3, r4⟩ := run_bind_ok hr1
                intro x tx hx; obtain ⟨old, ho, hp⟩ := hadopt r4 x tx hx
                exact ⟨old, by simpa only [KernelData.task?, hia r3, hpoa r2] using ho, hp⟩
              split at hr1
              · cases hgp1 : kA.process? _ with
                | none => rw [hgp1] at hr1; dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at hr1; cases hr1
                | some _ =>
                  rw [hgp1] at hr1; try dsimp only at hr1; split at hr1
                  · cases had1 : kA.aliveThread? _ with
                    | none => rw [had1] at hr1; dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at hr1; cases hr1
                    | some _ =>
                      rw [had1] at hr1; try dsimp only at hr1; obtain ⟨upd, _, r2, hr1⟩ := run_bind_ok hr1
                      split at hr1
                      · intro x tx hx; obtain ⟨old, ho, hp⟩ := hadopt hr1 x tx hx
                        change (upd.modifyProcess _ _).task? x = some old at ho
                        exact ⟨old, by simpa only [KernelData.task?, KernelData.modifyProcess, hpoa r2] using ho, hp⟩
                      · intro x tx hx; obtain ⟨old, ho, hp⟩ := hadopt hr1 x tx hx
                        exact ⟨old, by simpa only [KernelData.task?, hpoa r2] using ho, hp⟩
                  · dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at hr1; cases hr1
              have hgo1 : ((do
                  let updated ← (privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.passOverAncestors) kA ((kA.ancestors t1.process).takeWhile (· != .namespaceInit))
                  pure (updated.reparentChildren (kA.childrenOf t0) none (.pid (BitVec.ofNat 32 reaper)))) : SysM KernelData).run cA1 = .ok (kB, cB) := by
                repeat' split at hr1
                all_goals first | exact hr1 | (obtain ⟨_, _, bad, _⟩ := run_bind_ok hr1; cases bad)
              obtain ⟨_, _, r2, hr1⟩ := run_bind_ok hgo1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr1)
              exact fun x tx hx => ⟨tx, by simpa only [KernelData.task?, hrepc, hpoa r2] using hx, rfl⟩
      · simp only [hc1, ↓reduceIte] at hr1; cases hr1; exact fun x tx hx => ⟨tx, hx, rfl⟩
    have hniRun := hnia running hft0
    split at radv
    · obtain ⟨_, _, rset, rfin⟩ := run_bind_ok radv; cases rset; cases rfin
      obtain ⟨mid, hm, hp⟩ := hrepTasks hniRun rrep id t ht
      exact ⟨mid, hretTasks id mid hm, hp⟩
    · obtain ⟨_, _, _, radv⟩ := run_bind_ok radv
      split at radv
      · obtain ⟨⟨fin, _⟩, _, rfin0, radv⟩ := run_bind_ok radv
        obtain ⟨_, _, rset, rfin⟩ := run_bind_ok radv; cases rset; cases rfin
        have hfp := Walk.run_liftM_gap rfin0
        unfold KernelData.finishProcess at hfp; simp only [bind, pure, Except.bind, Except.pure] at hfp
        cases hpp : (k3.modifyProcess _ _).prepareParentNotification _ with
        | error _ => rw [hpp] at hfp; cases hfp
        | ok pair =>
          rw [hpp] at hfp
          have hmid : ∃ m, k3.task? id = some m ∧ t.process = m.process := by
            have hpp' : ∀ {k0 k1 : KernelData} {p b}, k0.prepareParentNotification p = .ok (k1, b) →
                k1.task? id = some t → ∃ m, k0.task? id = some m ∧ t.process = m.process := by
              intro k0 k1 p b hp hx
              unfold KernelData.prepareParentNotification at hp; simp only [bind, pure, Except.bind, Except.pure] at hp
              cases hch : k0.process? p with
              | none => simp only [hch] at hp; cases hp
              | some child =>
                simp only [hch] at hp
                cases how : child.parentThread with
                | none => simp only [how] at hp; split at hp <;> cases hp <;> exact ⟨t, hx, rfl⟩
                | some owner =>
                  simp only [how] at hp
                  cases hrec : k0.task? owner with
                  | none => rw [hrec] at hp; cases hp
                  | some recT =>
                    rw [hrec] at hp; dsimp only at hp
                    cases hpar : k0.process? recT.process with
                    | none => rw [hpar] at hp; cases hp
                    | some parP =>
                      rw [hpar] at hp; dsimp only at hp
                      split at hp
                      · split at hp <;> cases hp
                        · simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at hx
                          obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hx
                          refine ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was, ?_⟩
                          cases old.phase <;> first | rfl | (rename_i _ w; cases w <;> first | rfl | (rename_i tgt _ _; cases tgt <;> first | rfl | (dsimp only; split <;> rfl)))
                        · exact ⟨t, hx, rfl⟩
                      · split at hp
                        · cases hp; exact ⟨t, hx, rfl⟩
                        · split at hp <;> cases hp
                          · simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at hx
                            obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp hx
                            refine ⟨old, by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using was, ?_⟩
                            cases old.phase <;> first | rfl | (rename_i _ w; cases w <;> first | rfl | (rename_i tgt _ _; cases tgt <;> first | rfl | (dsimp only; split <;> rfl)))
                          · exact ⟨t, hx, rfl⟩
            cases hb : pair.2 <;> simp only [hb, ite_true, Bool.false_eq_true, ite_false] at hfp <;> cases hfp
            · obtain ⟨m, hm, hp1⟩ := hpp' hpp ht; exact ⟨m, hm, hp1⟩
            · obtain ⟨m, hm, hp1⟩ := hpp' hpp ht; exact ⟨m, hm, hp1⟩
          obtain ⟨m, hm, hp1⟩ := hmid
          obtain ⟨mid, hmid2, hp2⟩ := hrepTasks hniRun rrep id m hm
          exact ⟨mid, hretTasks id mid hmid2, hp1.trans hp2⟩
      · first | cases radv | (obtain ⟨_, _, bad, _⟩ := run_bind_ok radv; cases bad)

private theorem runStages_peer {P : Nat → Prop} {tid : Tid} (hne : tid ≠ pid1)
    (stages : List Task.ExitStage) (clear : Option Bool) :
    ∀ {ctx : Context}, PrefixData ctx.kernel →
      (∀ t, ctx.kernel.task? tid = some t → t.process ≠ .namespaceInit) →
      (∀ {v next}, (Exit.runStages tid stages clear).run ctx = .ok (v, next) →
        AvoidRel P ctx.kernel next.kernel ∧ Space0Layout ctx.kernel next.kernel ∧
        SideKept ctx.kernel next.kernel ∧
        (∀ t, next.kernel.task? tid = some t → t.process ≠ .namespaceInit)) ∧
      (∀ {sp start count rem}, (Exit.runStages tid stages clear).run ctx =
          .error (.input (.grewStack sp start count rem)) →
        GroupGrowth ctx.kernel sp start count rem) := by
  intro ctx pk hni
  unfold Exit.runStages
  dsimp only
  generalize hps : ([fun (work : Task.ExitWork) => work.childTidStore.isSome || !work.pfExiting,
      fun (work : Task.ExitWork) => work.childTidStore.isSome || !work.pfExiting] ++
    stages.map fun stage (work : Task.ExitWork) => work.stage == stage) = preds
  clear hps
  induction preds generalizing ctx with
  | nil =>
    exact ⟨by rintro _ _ ⟨⟩; exact ⟨.refl P _, .refl _, .refl _, hni⟩, by rintro _ _ _ _ ⟨⟩⟩
  | cons due rest ih =>
    have hstep_ok : ∀ {st mid},
        ((do
          let __do_lift ← get
          match (__do_lift.kernel.task? tid).bind Task.exitWork with
          | some work =>
            if due work = true then do
              setKernel { __do_lift.kernel with current := some tid }
              let _ ← Exit.advance work clear
              pure (ForInStep.yield PUnit.unit)
            else pure (ForInStep.yield PUnit.unit)
          | _ => pure (ForInStep.yield PUnit.unit)) : SysM (ForInStep PUnit)).run ctx = .ok (st, mid) →
        st = .yield PUnit.unit ∧ AvoidRel P ctx.kernel mid.kernel ∧ Space0Layout ctx.kernel mid.kernel ∧
        SideKept ctx.kernel mid.kernel ∧ (∀ t, mid.kernel.task? tid = some t → t.process ≠ .namespaceInit) := by
      intro st mid r1
      have r1 := Transfers.run_get_bind r1; dsimp only at r1
      cases ht : ctx.kernel.task? tid with
      | none => simp only [ht, Option.bind_none] at r1; cases r1; exact ⟨rfl, .refl P _, .refl _, .refl _, hni⟩
      | some task =>
        simp only [ht, Option.bind_some] at r1
        cases hw : task.exitWork with
        | none => rw [hw] at r1; cases r1; exact ⟨rfl, .refl P _, .refl _, .refl _, hni⟩
        | some work =>
          rw [hw] at r1; dsimp only at r1
          split at r1
          · obtain ⟨_, c1, rset, r1⟩ := run_bind_ok r1; cases rset; dsimp only at r1
            obtain ⟨_, c2, radv, rfin⟩ := run_bind_ok r1; cases rfin
            have hav0 := AvoidRel.current P ctx.kernel (some tid)
            have hly0 : Space0Layout ctx.kernel { ctx.kernel with current := some tid } := Space0Layout.of_sameSpace0 rfl
            have hsd0 : SideKept ctx.kernel { ctx.kernel with current := some tid } := SideKept.of_same
            have hniTask := hni task ht
            obtain ⟨hav1, hly1, hsd1, _⟩ :=
              (exitAdvance_peer (P := P) (ctx := { ctx with kernel := { ctx.kernel with current := some tid } })
                (hav0.prefixData pk) rfl ht hne hniTask).1 radv
            have hni2 : ∀ t, mid.kernel.task? tid = some t → t.process ≠ .namespaceInit := by
              intro t' ht'
              obtain ⟨o, ho, heq⟩ := exitAdvance_preserves_process
                (ca := { ctx with kernel := { ctx.kernel with current := some tid } })
                hne (hav0.prefixData pk) rfl hni radv tid t' ht'
              exact heq ▸ hni o ho
            exact ⟨rfl, hav0.trans hav1, hly0.trans hly1, hsd0.trans hsd1, hni2⟩
          · cases r1; exact ⟨rfl, .refl P _, .refl _, .refl _, hni⟩
    constructor
    · intro v next ran
      obtain ⟨_, _, ran, rfin⟩ := run_bind_ok ran; cases rfin
      rw [List.forIn_cons] at ran
      obtain ⟨st, mid, r1, r2⟩ := run_bind_ok ran
      obtain ⟨rfl, hav1, hly1, hsd1, hni1⟩ := hstep_ok r1
      dsimp only at r2
      obtain ⟨hav2, hly2, hsd2, hni2⟩ := (ih (ctx := mid) (hav1.prefixData pk) hni1).1 (by
        rw [StateT.run_bind, r2]; rfl)
      exact ⟨hav1.trans hav2, hly1.trans hly2, hsd1.trans hsd2, hni2⟩
    · intro sp start count rem ran
      rcases KWalk.run_bind_error ran with ran | ⟨_, _, _, rfin⟩
      · rw [List.forIn_cons] at ran
        rcases KWalk.run_bind_error ran with h1 | ⟨st, mid, r1, r2⟩
        · simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
          cases ht : ctx.kernel.task? tid with
          | none => simp only [ht, Option.bind_none] at h1; cases h1
          | some task =>
            simp only [ht, Option.bind_some] at h1
            cases hw : task.exitWork with
            | none => rw [hw] at h1; cases h1
            | some work =>
              rw [hw] at h1; dsimp only at h1
              split at h1
              · rcases KWalk.run_bind_error h1 with hset | ⟨_, c1, rset, h1⟩
                · unfold setKernel at hset; simp only [StateT.run_modify] at hset; cases hset
                cases rset; dsimp only at h1
                rcases KWalk.run_bind_error h1 with hadv | ⟨_, _, _, hfin⟩
                · have hav0 := AvoidRel.current P ctx.kernel (some tid)
                  have hly0 : Space0Layout ctx.kernel { ctx.kernel with current := some tid } := Space0Layout.of_sameSpace0 rfl
                  have result := (exitAdvance_peer_fault (P := P) (ctx := { ctx with kernel := { ctx.kernel with current := some tid } })
                    (hav0.prefixData pk) rfl ht hne (hni task ht)).2 hadv
                  exact ⟨result.1.pullback hly0 pk, result.2.2⟩
                · cases hfin
              · cases h1
        · obtain ⟨rfl, hav1, hly1, _, hni1⟩ := hstep_ok r1
          dsimp only at r2
          exact ((ih (ctx := mid) (hav1.prefixData pk) hni1).2 (by
            rw [StateT.run_bind, r2]; rfl)).pullback hly1 pk
      · cases rfin

private theorem runStages_preserves_process {t0 : Tid} {cl : Option Bool}
    {c0 c1 : Context} {v : Unit} (ht0 : t0 ≠ pid1) (pk0 : PrefixData c0.kernel)
    (hni0 : ∀ t, c0.kernel.task? t0 = some t → t.process ≠ .namespaceInit)
    (hrun : (Exit.runStages t0 [.cleanup, .release, .notify] cl).run c0 = .ok (v, c1)) :
    ∀ id t, c1.kernel.task? id = some t → ∃ old, c0.kernel.task? id = some old ∧ t.process = old.process := by
  unfold Exit.runStages at hrun
  dsimp only at hrun
  generalize hps : ([fun (work : Task.ExitWork) => work.childTidStore.isSome || !work.pfExiting,
      fun (work : Task.ExitWork) => work.childTidStore.isSome || !work.pfExiting] ++
    ([Task.ExitStage.cleanup, Task.ExitStage.release, Task.ExitStage.notify]).map
      fun stage (work : Task.ExitWork) => work.stage == stage) = ps at hrun
  clear hps
  induction ps generalizing c0 with
  | nil => intro id t ht; cases hrun; exact ⟨t, ht, rfl⟩
  | cons d ds ihp =>
    intro id t ht
    obtain ⟨_, _, hrun, rfn⟩ := run_bind_ok hrun; cases rfn
    rw [List.forIn_cons] at hrun
    obtain ⟨st, cm, r1, r2⟩ := run_bind_ok hrun
    have r1 := Transfers.run_get_bind r1; try dsimp only at r1
    cases hft : c0.kernel.task? t0 with
    | none =>
      simp only [hft, Option.bind_none] at r1; cases r1; try dsimp only at r2
      exact ihp pk0 hni0 (by rw [StateT.run_bind, r2]; rfl) id t ht
    | some tk =>
      simp only [hft, Option.bind_some] at r1
      cases hwk : tk.exitWork with
      | none =>
        rw [hwk] at r1; cases r1; try dsimp only at r2
        exact ihp pk0 hni0 (by rw [StateT.run_bind, r2]; rfl) id t ht
      | some wk =>
        rw [hwk] at r1; dsimp only at r1
        split at r1
        · obtain ⟨_, cset, rset, r1⟩ := run_bind_ok r1; cases rset; dsimp only at r1
          obtain ⟨_, cadv, radv, rfin⟩ := run_bind_ok r1; cases rfin; try dsimp only at r2
          have hav0 := AvoidRel.current (fun _ => False) c0.kernel (some t0)
          obtain ⟨hav1, _, _, _⟩ := (exitAdvance_peer (P := fun _ => False) (ctx := { c0 with kernel := { c0.kernel with current := some t0 } })
            (hav0.prefixData pk0) rfl hft ht0 (hni0 tk hft)).1 radv
          have hp1 := exitAdvance_preserves_process (ca := { c0 with kernel := { c0.kernel with current := some t0 } })
            ht0 (hav0.prefixData pk0) rfl hni0 radv
          have hni1 : ∀ t, cm.kernel.task? t0 = some t → t.process ≠ .namespaceInit := by
            intro t' ht'; obtain ⟨o, ho, heq⟩ := hp1 t0 t' ht'; exact heq ▸ hni0 o ho
          have hp2 := ihp ((hav0.trans hav1).prefixData pk0) hni1 (by rw [StateT.run_bind, r2]; rfl) id t ht
          obtain ⟨m, hm, heq2⟩ := hp2
          obtain ⟨o, ho, heq1⟩ := hp1 id m hm
          exact ⟨o, ho, heq2.trans heq1⟩
        · cases r1; try dsimp only at r2
          exact ihp pk0 hni0 (by rw [StateT.run_bind, r2]; rfl) id t ht

private theorem commitGroup_no_grew {pid : ProcessId} {status : ExitStatus} {ctx : Context}
    {sp start count rem : Nat} :
    ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx ≠
      .error (.input (.grewStack sp start count rem)) := by
  intro h
  revert h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Exit `LinuxUser.Syscalls.Exit.commitGroup))))
  intro h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hp : ctx.kernel.process? pid with
  | none => rw [hp] at h; cases h
  | some group =>
    rw [hp] at h; dsimp only at h
    unfold setKernel at h
    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] at h
    cases h

private theorem commitGroup_avoid {P : Nat → Prop} {pid : ProcessId} {status : ExitStatus}
    {ctx last : Context} {members : List (Tid × Task)}
    (hinit : (ctx.kernel.task? pid1).map (·.process) = some .namespaceInit)
    (hnotInit : pid ≠ .namespaceInit)
    (hc : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members, last)) :
    AvoidRel P ctx.kernel last.kernel ∧ last.kernel.spaces = ctx.kernel.spaces ∧
      last.kernel.fileSystem.metadata = ctx.kernel.fileSystem.metadata := by
  have hret (k : KernelData) (id : Tid) (t : Task) (mask : BitVec 64) :
      AvoidRel P k (k.retargetSignals id t mask) ∧
      (k.retargetSignals id t mask).spaces = k.spaces ∧
      (k.retargetSignals id t mask).fileSystem.metadata = k.fileSystem.metadata := by
    unfold KernelData.retargetSignals
    dsimp only [Id.run, pure, bind]
    split
    · exact ⟨.refl P _, rfl, rfl⟩
    · generalize List.drop 1 _ = xs
      generalize ((k.sharedPending t).foldl (fun bits info => bits ||| Signal.bit info.number) 0 &&& mask) = pend
      suffices H : ∀ (ys : List (Tid × Task)) (acc : KernelData) (p : BitVec 64),
          let res := (forIn (m := Id) ys (p, acc) fun x __s =>
            if (__s.1 == 0) = true then ForInStep.done (__s.1, __s.2)
            else if (x.2.exitWork.isNone && __s.1 &&& ~~~x.2.blockedSignals != 0) = true then
              ForInStep.yield (__s.1 &&& x.2.blockedSignals,
                __s.2.modifyTask x.1 fun u => { u with sharedSignalWake := true })
            else ForInStep.yield (__s.1, __s.2)).2
          AvoidRel P acc res ∧ res.spaces = acc.spaces ∧ res.fileSystem.metadata = acc.fileSystem.metadata by
        exact H xs k pend
      intro ys
      induction ys with
      | nil => intro acc p; exact ⟨.refl P _, rfl, rfl⟩
      | cons hd tl ih =>
        intro acc p
        rw [List.forIn_cons]
        dsimp only [bind, pure, Id.run]
        cases hp0 : (p == 0)
        · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
          cases hcond : (hd.2.exitWork.isNone && p &&& ~~~hd.2.blockedSignals != 0)
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ih acc p
          · simp only [hcond, ↓reduceIte]
            have h1 : AvoidRel P acc (acc.modifyTask hd.1 fun u => { u with sharedSignalWake := true }) :=
              AvoidRel.modifyTask P acc hd.1 _ (fun _ => rfl) (fun _ h => h) (fun _ h => h)
                (fun _ _ h => h) (fun _ h => h) (fun _ _ _ h => h _ _) (fun _ _ _ h hw => h _ _ hw)
                (fun _ _ s => ⟨s.rseq, s.notify, s.phase⟩)
            have h2 := ih (acc.modifyTask hd.1 fun u => { u with sharedSignalWake := true }) (p &&& hd.2.blockedSignals)
            exact ⟨h1.trans h2.1, h2.2.1, h2.2.2⟩
        · simp only [hp0, ↓reduceIte]; exact ⟨.refl P _, trivial, trivial⟩
  have hbeg : ∀ (k : KernelData) (id : Tid) (t : Task) (st : ExitStatus) (pf : Bool),
      id ≠ pid1 → AvoidRel P k (Exit.beginThread k id t st pf) ∧
      (Exit.beginThread k id t st pf).spaces = k.spaces ∧
      (Exit.beginThread k id t st pf).fileSystem.metadata = k.fileSystem.metadata := by
    intro k id t st pf hne
    unfold Exit.beginThread
    simp only [Id.run, pure, bind]
    split
    · exact ⟨.refl P _, rfl, rfl⟩
    · have hr := hret k id t (~~~t.blockedSignals)
      have hm : AvoidRel P (k.retargetSignals id t (~~~t.blockedSignals))
          ((k.retargetSignals id t (~~~t.blockedSignals)).modifyTask id fun u =>
            Rseq.clear { u with
              phase := .exiting ⟨st, .cleanup, match t.phase with | .starting _ addr => some addr | _ => none, t.heldWait, pf⟩,
              pendingSignals := [] }) :=
        AvoidRel.modifyTask P _ id _ (fun _ => rfl) (fun _ h => h) (fun _ _ => rfl)
          (fun _ _ _ => rfl) (fun _ _ => by nofun) (fun _ _ _ _ => by nofun)
          (fun _ _ _ _ hw => by cases hw) (fun h1 _ _ => (hne h1).elim)
      have hif : ∀ (b : Bool) (u : KernelData) (f : Process → Process),
          (∀ g, (f g).signalActions = g.signalActions) →
          AvoidRel P k u → u.spaces = k.spaces → u.fileSystem.metadata = k.fileSystem.metadata →
          let v := if b = true then u else u.modifyProcess t.process f
          AvoidRel P k v ∧ v.spaces = k.spaces ∧ v.fileSystem.metadata = k.fileSystem.metadata := by
        intro b u f hf ha hs hm; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨ha.trans (AvoidRel.modifyProcess P u t.process f hf), hs, hm⟩
        · simp only [↓reduceIte]; exact ⟨ha, hs, hm⟩
      exact hif _ _ _ (fun _ => rfl) (hr.1.trans hm) hr.2.1 hr.2.2
  have hfold : ∀ (ts : List (Tid × Task)) (k : KernelData) (st : ExitStatus),
      (∀ m ∈ ts, m.1 ≠ pid1) →
      let u := ts.foldl (fun k (id, t) => Exit.beginThread k id t st false) k
      AvoidRel P k u ∧ u.spaces = k.spaces ∧ u.fileSystem.metadata = k.fileSystem.metadata := by
    intro ts
    induction ts with
    | nil => intro k _ _; exact ⟨.refl P _, rfl, rfl⟩
    | cons m rest ih =>
      intro k st hm
      simp only [List.foldl_cons]
      have h1 := hbeg k m.1 m.2 st false (hm m (by simp))
      have h2 := ih (Exit.beginThread k m.1 m.2 st false) st (fun x hx => hm x (by simp [hx]))
      exact ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  rw [Files.commit_group_eq] at hc
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hc
  cases hp : ctx.kernel.process? pid with
  | none => rw [hp] at hc; cases hc
  | some group =>
    rw [hp] at hc; cases hc
    let k1 : KernelData := { ctx.kernel with
      processes := ctx.kernel.processes.modify pid fun g => { g with groupExit := some (group.groupExit.getD status) },
      pendingExecs := ctx.kernel.pendingExecs.filter fun id _ => !(ctx.kernel.task? id).any (·.process == pid) }
    have hpre : AvoidRel P ctx.kernel k1 :=
      AvoidRel.of_bss (fun _ => BssStep.of_tables rfl rfl rfl (fun _ t h => ⟨t, h, rfl⟩) rfl)
        (fun pk id p h => by
          simp only [k1, KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at h
          split at h
          · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
            exact pk.defaultActions pid g (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using hg)
          · exact pk.defaultActions id p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using h))
        (fun pk => pk.seccomp) (fun pk => pk.rseq) (fun pk => pk.noNotify)
        (fun pk => Std.TreeMap.isEmpty_iff_forall_not_mem.mpr fun a ha =>
          Std.TreeMap.isEmpty_iff_forall_not_mem.mp pk.noPendingExecs a (Std.TreeMap.mem_filter.mp ha).1)
        (fun pk => pk.noExecPhase) (fun pk => pk.noStarting) (fun pk => pk.waits)
        (fun pk => pk.pid1Settled) (fun pk => pk.sockets)
        (fun pk => ⟨pk.noKvm.files, pk.noKvm.vms⟩)
        (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _))
    have hneMem : ∀ m ∈ ctx.kernel.threadsInOrder pid, m.1 ≠ pid1 := by
      intro m hm heq
      unfold KernelData.threadsInOrder at hm
      obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp hm)
      have hproc : m.2.process = pid := by simpa using grouped
      have hwas : ctx.kernel.task? m.1 = some m.2 := by
        simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
      rw [heq] at hwas
      rw [hwas, Option.map_some, hproc] at hinit
      exact hnotInit (Option.some.inj hinit)
    have hrest := hfold (ctx.kernel.threadsInOrder pid) k1 (group.groupExit.getD status) hneMem
    exact ⟨hpre.trans hrest.1, hrest.2.1, hrest.2.2⟩

private theorem exitGroupBody_fault {P : Nat → Prop} {status : BitVec 32} {ctx : Context}
    {tid : Tid} {task : Task}
    (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (hcur : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (hne : tid ≠ pid1) (hnotInit : task.process ≠ .namespaceInit) :
    (∀ {out last}, (Exit.group status).run ctx = .ok (out, last) →
      AvoidRel P ctx.kernel last.kernel ∧ SideKept ctx.kernel last.kernel ∧ Walk.NoRestore out) ∧
    (∀ {sp start count rem}, (Exit.group status).run ctx =
        .error (.input (.grewStack sp start count rem)) →
      GroupGrowth ctx.kernel sp start count rem) := by
  have hmemNotInit : ∀ m ∈ ctx.kernel.threadsInOrder task.process,
      m.1 ≠ pid1 ∧ m.2.process ≠ .namespaceInit := by
    intro m hm
    unfold KernelData.threadsInOrder at hm
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp hm)
    have hproc : m.2.process = task.process := by simpa using grouped
    have hwas : ctx.kernel.task? m.1 = some m.2 := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    refine ⟨fun heq => ?_, hproc ▸ hnotInit⟩
    rw [heq] at hwas
    have hi := ready.init
    rw [hwas, Option.map_some, hproc] at hi
    exact hnotInit (Option.some.inj hi)
  have hcommit_ok : ∀ {members c4},
      ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) task.process
        (.exited (status.setWidth 8).toNat)).run ctx = .ok (members, c4) →
      members = ctx.kernel.threadsInOrder task.process ∧
      AvoidRel P ctx.kernel c4.kernel ∧ Space0Layout ctx.kernel c4.kernel ∧
      SideKept ctx.kernel c4.kernel ∧
      ∀ id t, c4.kernel.task? id = some t → ∃ old, ctx.kernel.task? id = some old ∧ t.process = old.process := by
    intro members c4 hc
    have ⟨hmem, hdep⟩ := Departs.commitGroup hc
    have ⟨hav, hsp, hmeta⟩ := commitGroup_avoid (P := P) ready.init hnotInit hc
    refine ⟨hmem, hav, Space0Layout.of_sameSpace0 (by simp only [KernelData.space?, hsp]),
      ⟨NoKvmDevice.of_sameMetadata hmeta, fun _ => hdep.ready ready⟩, fun id t ht => ?_⟩
    obtain ⟨old, was, _, _, hgrp, _⟩ := hdep.tasks id t ht
    exact ⟨old, was, hgrp⟩
  have hloop_stages : ∀ (xs : List (Tid × Task)) (members : List (Tid × Task)) (lastVal : Nat) (c : Context),
      PrefixData c.kernel →
      (∀ m ∈ members, m.1 ≠ pid1 ∧ ∀ t, c.kernel.task? m.1 = some t → t.process ≠ .namespaceInit) →
      (∀ {v l}, ((forIn xs PUnit.unit fun (x : Tid × Task) _ => do
        if x.1 != tid && members.any (·.1 == x.1) then
          Exit.runStages x.1 [.cleanup, .release, .notify] (some (x.1.val != lastVal))
        pure (ForInStep.yield PUnit.unit)) : SysM PUnit).run c = .ok (v, l) →
        AvoidRel P c.kernel l.kernel ∧ Space0Layout c.kernel l.kernel ∧ SideKept c.kernel l.kernel) ∧
      (∀ {sp start count rem}, ((forIn xs PUnit.unit fun (x : Tid × Task) _ => do
        if x.1 != tid && members.any (·.1 == x.1) then
          Exit.runStages x.1 [.cleanup, .release, .notify] (some (x.1.val != lastVal))
        pure (ForInStep.yield PUnit.unit)) : SysM PUnit).run c = .error (.input (.grewStack sp start count rem)) →
        GroupGrowth c.kernel sp start count rem) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ c _ _
      exact ⟨by rintro _ _ ⟨⟩; exact ⟨.refl P _, .refl _, .refl _⟩, by rintro _ _ _ _ ⟨⟩⟩
    | cons x rest ih =>
      intro members lastVal c pkc hmems
      have hstep : ∀ (xne : (x.1 != tid && members.any (·.1 == x.1)) = true),
          x.1 ≠ pid1 ∧ ∀ t, c.kernel.task? x.1 = some t → t.process ≠ .namespaceInit := by
        intro hcond
        have hany : members.any (·.1 == x.1) = true := (Bool.and_eq_true _ _).mp hcond |>.2
        obtain ⟨m, hm, heq⟩ := List.any_eq_true.mp hany
        have hx : m.1 = x.1 := by simpa using heq
        rw [← hx]; exact hmems m hm
      constructor
      · intro v l ran
        rw [List.forIn_cons] at ran
        obtain ⟨st, m, r1, r2⟩ := run_bind_ok ran
        by_cases hcond : (x.1 != tid && members.any (·.1 == x.1)) = true
        · rw [ite_eq_left hcond] at r1
          obtain ⟨_, m1, rrun, rfin⟩ := run_bind_ok r1; cases rfin
          obtain ⟨hxne, hxni⟩ := hstep hcond
          obtain ⟨hav1, hly1, hsd1, _⟩ := (runStages_peer (P := P) hxne _ _ pkc hxni).1 rrun
          have hp1 := runStages_preserves_process hxne pkc hxni rrun
          have hmems1 : ∀ p ∈ members, p.1 ≠ pid1 ∧ ∀ t, m.kernel.task? p.1 = some t → t.process ≠ .namespaceInit := by
            intro p hp
            refine ⟨(hmems p hp).1, fun t ht => ?_⟩
            obtain ⟨old, ho, heq⟩ := hp1 p.1 t ht
            exact heq ▸ (hmems p hp).2 old ho
          obtain ⟨hav2, hly2, hsd2⟩ := (ih members lastVal m (hav1.prefixData pkc) hmems1).1 r2
          exact ⟨hav1.trans hav2, hly1.trans hly2, hsd1.trans hsd2⟩
        · rw [ite_eq_right hcond] at r1; cases r1
          exact (ih members lastVal c pkc hmems).1 r2
      · intro sp start count rem ran
        rw [List.forIn_cons] at ran
        rcases KWalk.run_bind_error ran with h1 | ⟨st, m, r1, r2⟩
        · by_cases hcond : (x.1 != tid && members.any (·.1 == x.1)) = true
          · rw [ite_eq_left hcond] at h1
            rcases KWalk.run_bind_error h1 with hrun | ⟨_, _, _, hfin⟩
            · obtain ⟨hxne, hxni⟩ := hstep hcond
              exact (runStages_peer (P := P) hxne _ _ pkc hxni).2 hrun
            · cases hfin
          · rw [ite_eq_right hcond] at h1; cases h1
        · by_cases hcond : (x.1 != tid && members.any (·.1 == x.1)) = true
          · rw [ite_eq_left hcond] at r1
            obtain ⟨_, m1, rrun, rfin⟩ := run_bind_ok r1; cases rfin
            obtain ⟨hxne, hxni⟩ := hstep hcond
            obtain ⟨hav1, hly1, _, _⟩ := (runStages_peer (P := P) hxne _ _ pkc hxni).1 rrun
            have hp1 := runStages_preserves_process hxne pkc hxni rrun
            have hmems1 : ∀ p ∈ members, p.1 ≠ pid1 ∧ ∀ t, m.kernel.task? p.1 = some t → t.process ≠ .namespaceInit := by
              intro p hp
              refine ⟨(hmems p hp).1, fun t ht => ?_⟩
              obtain ⟨old, ho, heq⟩ := hp1 p.1 t ht
              exact heq ▸ (hmems p hp).2 old ho
            exact ((ih members lastVal m (hav1.prefixData pkc) hmems1).2 r2).pullback hly1 pkc
          · rw [ite_eq_right hcond] at r1; cases r1
            exact (ih members lastVal c pkc hmems).2 r2
  have hmems6_of : ∀ {members : List (Tid × Task)} {c4 c6 : Context},
      members = ctx.kernel.threadsInOrder task.process →
      (∀ id t, c4.kernel.task? id = some t → ∃ old, ctx.kernel.task? id = some old ∧ t.process = old.process) →
      c6.kernel = c4.kernel →
      (∀ t, c6.kernel.task? tid = some t → t.process ≠ .namespaceInit) ∧
      (∀ m ∈ members, m.1 ≠ pid1 ∧ ∀ t, c6.kernel.task? m.1 = some t → t.process ≠ .namespaceInit) := by
    intro members c4 c6 hmemEq hproc4 hsame6
    refine ⟨fun t ht => ?_, fun m hm => ?_⟩
    · rw [hsame6] at ht
      obtain ⟨old, ho, heq⟩ := hproc4 tid t ht
      obtain rfl := Option.some.inj (found.symm.trans ho)
      exact heq ▸ hnotInit
    · rw [hmemEq] at hm
      refine ⟨(hmemNotInit m hm).1, fun t ht => ?_⟩
      rw [hsame6] at ht
      obtain ⟨old, ho, heq⟩ := hproc4 m.1 t ht
      unfold KernelData.threadsInOrder at hm
      obtain ⟨listed, _⟩ := List.mem_filter.mp (List.mem_mergeSort.mp hm)
      have hwas : ctx.kernel.task? m.1 = some m.2 := by
        simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
      obtain rfl := Option.some.inj (hwas.symm.trans ho)
      exact heq ▸ (hmemNotInit m hm).2
  constructor
  · intro out last ran
    unfold Exit.group at ran
    obtain ⟨caller, c1, r1, ran⟩ := run_bind_ok ran
    obtain ⟨eq1, sel1⟩ := run_getCurrent r1; rw [eq1] at ran
    obtain rfl : tid = caller := Option.some.inj (hcur.symm.trans sel1)
    obtain ⟨running, c2, r2, ran⟩ := run_bind_ok ran
    obtain ⟨eq2, cur2⟩ := run_getCurrentTask r2; rw [eq2] at ran
    obtain rfl : task = running := by simpa [KernelData.currentTask?, hcur, found] using cur2
    have ran := Transfers.run_get_bind ran; dsimp only at ran
    obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran
    have eq3 : c3 = ctx := by
      rw [Files.check_init_exit_eq] at r3
      cases hreq : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
      | error f =>
        simp only [hreq, liftRequire] at r3
        dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at r3; cases r3
      | ok _ =>
        simp only [hreq, liftRequire] at r3
        exact (Prod.mk.inj (Except.ok.inj r3)).2.symm
    rw [eq3] at ran
    obtain ⟨members, c4, r4, ran⟩ := run_bind_ok ran
    obtain ⟨hmemEq, hav4, hly4, hsd4, hproc4⟩ := hcommit_ok r4
    have ran := Walk.run_unless ran
    obtain ⟨yielded, c5, r5, ran⟩ := run_bind_ok ran
    have hsame5 := reads_yieldChoice r5
    split at ran
    · obtain ⟨_, c6, r6, ran⟩ := run_bind_ok ran; cases r6; cases ran
      rw [hsame5]
      exact ⟨hav4.trans (AvoidRel.current P _ none), hsd4.trans SideKept.of_same,
        fun _ _ => nofun, fun _ _ => nofun⟩
    · have ran := Transfers.run_get_bind ran
      obtain ⟨⟨lastVal, _⟩, c6, r6, ran⟩ := run_bind_ok ran
      have hsame6 := (reads_lastHolderChoice _ _ r6).trans hsame5
      dsimp only at ran
      have hgo : (Exit.runStages tid [Task.ExitStage.cleanup, Task.ExitStage.release, Task.ExitStage.notify] (some (tid.val != lastVal)) >>=
          fun _ => (forIn c5.kernel.tasks.toList PUnit.unit fun x _ => do
            if (x.1 != tid && members.any (fun m => m.1 == x.1)) = true then
              Exit.runStages x.1 [Task.ExitStage.cleanup, Task.ExitStage.release, Task.ExitStage.notify] (some (x.1.val != lastVal))
            else pure PUnit.unit
            pure (ForInStep.yield PUnit.unit)) >>= fun _ => pure Outcome.exits).run c6 = .ok (out, last) := ran
      have pk6 : PrefixData c6.kernel := hsame6 ▸ hav4.prefixData pk
      obtain ⟨hniTid6, hmems6⟩ := hmems6_of hmemEq hproc4 hsame6
      obtain ⟨_, c7, r7, ran⟩ := run_bind_ok hgo
      obtain ⟨hav7, hly7, hsd7, _⟩ := (runStages_peer (P := P) hne _ _ pk6 hniTid6).1 r7
      have hp7 := runStages_preserves_process hne pk6 hniTid6 r7
      have hmems7 : ∀ m ∈ members, m.1 ≠ pid1 ∧ ∀ t, c7.kernel.task? m.1 = some t → t.process ≠ .namespaceInit := by
        intro m hm
        refine ⟨(hmems6 m hm).1, fun t ht => ?_⟩
        obtain ⟨old, ho, heq⟩ := hp7 m.1 t ht
        exact heq ▸ (hmems6 m hm).2 old ho
      obtain ⟨_, c8, r8, ran⟩ := run_bind_ok ran; cases ran
      obtain ⟨hav8, _, hsd8⟩ := (hloop_stages _ members lastVal c7 (hav7.prefixData pk6) hmems7).1 r8
      exact ⟨(hav4.trans (hsame6 ▸ hav7)).trans hav8, (hsd4.trans (hsame6 ▸ hsd7)).trans hsd8,
        fun _ _ => nofun, fun _ _ => nofun⟩
  · intro sp start count rem ran
    unfold Exit.group at ran
    rcases KWalk.run_bind_error ran with h1 | ⟨caller, c1, r1, ran⟩
    · unfold getCurrent at h1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
      split at h1 <;> cases h1
    obtain ⟨eq1, sel1⟩ := run_getCurrent r1; rw [eq1] at ran
    obtain rfl : tid = caller := Option.some.inj (hcur.symm.trans sel1)
    rcases KWalk.run_bind_error ran with h2 | ⟨running, c2, r2, ran⟩
    · unfold getCurrentTask at h2; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h2
      split at h2 <;> cases h2
    obtain ⟨eq2, cur2⟩ := run_getCurrentTask r2; rw [eq2] at ran
    obtain rfl : task = running := by simpa [KernelData.currentTask?, hcur, found] using cur2
    rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
    rcases KWalk.run_bind_error ran with h3 | ⟨_, c3, r3, ran⟩
    · rw [Files.check_init_exit_eq] at h3
      cases hreq : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
      | error f =>
        simp only [hreq, liftRequire] at h3
        dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at h3
        unfold MissingFact.stop at h3; split at h3 <;> cases h3
      | ok _ => simp only [hreq, liftRequire] at h3; cases h3
    have eq3 : c3 = ctx := by
      rw [Files.check_init_exit_eq] at r3
      cases hreq : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
      | error f =>
        simp only [hreq, liftRequire] at r3
        dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at r3; cases r3
      | ok _ =>
        simp only [hreq, liftRequire] at r3
        exact (Prod.mk.inj (Except.ok.inj r3)).2.symm
    rw [eq3] at ran
    rcases KWalk.run_bind_error ran with h4 | ⟨members, c4, r4, ran⟩
    · exact (commitGroup_no_grew h4).elim
    obtain ⟨hmemEq, hav4, hly4, hsd4, hproc4⟩ := hcommit_ok r4
    dsimp only at ran
    split at ran
    · rcases KWalk.run_bind_error ran with hu | ⟨_, _, hu, _⟩ <;> cases hu
    rcases KWalk.run_bind_error ran with h5 | ⟨yielded, c5, r5, ran⟩
    · exact (quiet_yieldChoice _ _ _ _ _ h5).elim
    have hsame5 := reads_yieldChoice r5
    split at ran
    · rcases KWalk.run_bind_error ran with h6 | ⟨_, _, _, h7⟩
      · unfold modifyKernel at h6; simp only [StateT.run_modify] at h6; cases h6
      · cases h7
    · rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
      try dsimp only at ran
      rcases KWalk.run_bind_error ran with h6 | ⟨⟨lastVal, _⟩, c6, r6, ran⟩
      · exact (quiet_lastHolderChoice _ _ _ _ _ _ _ h6).elim
      have hsame6 := (reads_lastHolderChoice _ _ r6).trans hsame5
      dsimp only at ran
      have hgo : (Exit.runStages tid [Task.ExitStage.cleanup, Task.ExitStage.release, Task.ExitStage.notify] (some (tid.val != lastVal)) >>=
          fun _ => (forIn c5.kernel.tasks.toList PUnit.unit fun x _ => do
            if (x.1 != tid && members.any (fun m => m.1 == x.1)) = true then
              Exit.runStages x.1 [Task.ExitStage.cleanup, Task.ExitStage.release, Task.ExitStage.notify] (some (x.1.val != lastVal))
            else pure PUnit.unit
            pure (ForInStep.yield PUnit.unit)) >>= fun _ => pure Outcome.exits).run c6 =
          .error (.input (.grewStack sp start count rem)) := ran
      have pk6 : PrefixData c6.kernel := hsame6 ▸ hav4.prefixData pk
      obtain ⟨hniTid6, hmems6⟩ := hmems6_of hmemEq hproc4 hsame6
      rcases KWalk.run_bind_error hgo with h7 | ⟨_, c7, r7, ran⟩
      · exact ((runStages_peer (P := P) hne _ _ pk6 hniTid6).2 h7).pullback (hsame6 ▸ hly4) pk
      · obtain ⟨hav7, hly7, _, _⟩ := (runStages_peer (P := P) hne _ _ pk6 hniTid6).1 r7
        have hp7 := runStages_preserves_process hne pk6 hniTid6 r7
        have hmems7 : ∀ m ∈ members, m.1 ≠ pid1 ∧ ∀ t, c7.kernel.task? m.1 = some t → t.process ≠ .namespaceInit := by
          intro m hm
          refine ⟨(hmems6 m hm).1, fun t ht => ?_⟩
          obtain ⟨old, ho, heq⟩ := hp7 m.1 t ht
          exact heq ▸ (hmems6 m hm).2 old ho
        rcases KWalk.run_bind_error ran with h8 | ⟨_, _, _, hfin⟩
        · exact ((hloop_stages _ members lastVal c7 (hav7.prefixData pk6) hmems7).2 h8).pullback
            ((hsame6 ▸ hly4).trans hly7) pk
        · cases hfin

private theorem exitGroupBody_peer {P : Nat → Prop} {status : BitVec 32} {ctx : Context}
    {tid : Tid} {task : Task}
    (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (hcur : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (hne : tid ≠ pid1) (hnotInit : task.process ≠ .namespaceInit) :
    (∀ {out last}, (Exit.group status).run ctx = .ok (out, last) →
      AvoidRel P ctx.kernel last.kernel ∧ SideKept ctx.kernel last.kernel ∧ Walk.NoRestore out) ∧
    (∀ {sp start count rem}, (Exit.group status).run ctx =
        .error (.input (.grewStack sp start count rem)) →
      ValidGrowthTarget ctx.kernel sp start count) := by
  have frame := @exitGroupBody_fault P status ctx tid task pk ready hcur found hne hnotInit
  exact ⟨frame.1, fun failed => (frame.2 failed).valid⟩

/-- Every group-exit stack retry originates in a user-memory operation of a peer. -/
theorem exitGroup_fault {status : BitVec 32} {ctx : Context} {tid : Tid} {task : Task}
    {sp start count rem : Nat} (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (cur : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (peer : tid ≠ pid1) (noninit : task.process ≠ .namespaceInit)
    (failed : (Exit.group status).run ctx = .error (.input (.grewStack sp start count rem))) :
    PeerExitFault sp start count rem :=
  ((exitGroupBody_fault (P := fun _ => False) pk ready cur row peer noninit).2 failed).fault

private def ExitGroupInv (tid : Tid) (k : KernelData) : Prop :=
  Files.DeliveryReady k ∧ k.current = some tid ∧
    ∃ task, k.task? tid = some task ∧ task.process ≠ .namespaceInit

private theorem ExitGroupInv.grow {tid : Tid} {k : KernelData} {id : AddressSpaceId}
    {start count perm kind} (h : ExitGroupInv tid k) :
    ExitGroupInv tid (StackGrowth.grow k id start count perm kind) := by
  have hq := Quiet.grow k id start count perm kind
  refine ⟨(SideKept.grow k id start count perm kind).ready h.1, hq.current.trans h.2.1, ?_⟩
  obtain ⟨task, ht, hni⟩ := h.2.2
  exact ⟨task, by simpa only [KernelData.task?, hq.tasks] using ht, hni⟩

theorem exitGroup_peer {P : Nat → Prop} {k raw answers cpu r}
    (pk : PrefixData k) (ready : Files.DeliveryReady k)
    {tid : Tid} {task : Task} (hcur : k.current = some tid) (found : k.task? tid = some task)
    (hne : tid ≠ pid1) (hnotInit : task.process ≠ .namespaceInit)
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ Walk.NoRestore r.outcome :=
  dispatch_at pk (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl
    (fun body => growing_with (P := P) (Inv := ExitGroupInv tid) (fun _ _ _ _ _ _ _ h _ => h.grow)
      ⟨fun {ctx _ _} pk' _ hinv r' =>
        let ⟨t', ht', hni'⟩ := hinv.2.2
        (exitGroupBody_peer (P := P) pk' hinv.1 hinv.2.1 ht' hne hni').1 r',
       fun {ctx _ _ _ _} pk' _ hinv r' =>
        let ⟨t', ht', hni'⟩ := hinv.2.2
        (exitGroupBody_peer (P := P) pk' hinv.1 hinv.2.1 ht' hne hni').2 r'⟩
      pk rfl ⟨ready, hcur, task, found, hnotInit⟩ body) ran

/-! ## `Execve` (59, peer single-threaded) -/

private def CopyAction (P : Nat → Prop) (cur : Option Tid) {α : Type}
    (x : ExceptT Errno SysM α) : Prop := Action P cur x.run

namespace CopyAction

private theorem bind {P : Nat → Prop} {cur : Option Tid} {α β : Type}
    {x : ExceptT Errno SysM α} {f : α → ExceptT Errno SysM β}
    (first : CopyAction P cur x) (rest : ∀ a, CopyAction P cur (f a)) : CopyAction P cur (x >>= f) := by
  unfold CopyAction at *
  rw [ExceptT.run_bind]
  refine Action.bind first (fun r => ?_)
  cases r with
  | ok a => exact rest a
  | error e => exact Action.ret P cur _

private theorem ret {P : Nat → Prop} {cur : Option Tid} {α : Type} (a : α) :
    CopyAction P cur (pure a : ExceptT Errno SysM α) := Action.ret P cur _

private theorem fail {P : Nat → Prop} {cur : Option Tid} {α : Type} (e : Errno) :
    CopyAction P cur (throw e : ExceptT Errno SysM α) := Action.ret P cur _

private theorem lift {P : Nat → Prop} {cur : Option Tid} {α : Type} {op : SysM α}
    (h : Action P cur op) : CopyAction P cur (liftM op : ExceptT Errno SysM α) := by
  unfold CopyAction
  exact Action.bind h (fun a => Action.ret P cur (Except.ok a))

private theorem branch {P : Nat → Prop} {cur : Option Tid} {α : Type}
    (c : Prop) [Decidable c] (yes no : ExceptT Errno SysM α)
    (l : CopyAction P cur yes) (r : CopyAction P cur no) :
    CopyAction P cur (if c then yes else no) := by split <;> assumption

private theorem loop {P : Nat → Prop} {cur : Option Tid} {α β : Type}
    (items : List α) (init : β) (f : α → β → ExceptT Errno SysM (ForInStep β))
    (each : ∀ x b, CopyAction P cur (f x b)) : CopyAction P cur (forIn items init f) := by
  induction items generalizing init with
  | nil => simp only [List.forIn_nil]; exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (each x init) (fun step => ?_)
    cases step with
    | done b => exact ret b
    | yield b => exact ih b

end CopyAction

private theorem action_checkUserString (P : Nat → Prop) (cur : Option Tid) (addr len : Nat) :
    Action P cur (checkUserString addr len) :=
  Action.checkUserString P cur addr len

/-- `readIfNext` reads one answer at most (lean-x86's allocation answers). -/
private theorem action_readIfNext (P : Nat → Prop) (cur : Option Tid) (answer : Answer) :
    Action P cur (readIfNext answer) := by
  unfold readIfNext peekAnswer?
  repeat' first | with_reducible exact Action.discarded (Action.answer P cur) | kcur_step

private theorem copyAct_growthGap (P : Nat → Prop) (cur : Option Tid) :
    CopyAction P cur (privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.growthGap) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.growthGap))))
  exact CopyAction.lift (Action.stop P cur _ (fun _ _ _ _ => by nofun))

local macro "copy_act_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply CopyAction.ret
  | with_reducible apply CopyAction.fail
  | with_reducible exact copyAct_growthGap ..
  | with_reducible exact CopyAction.lift (Action.checkUserAccess ..)
  | with_reducible exact CopyAction.lift (Action.space ..)
  | with_reducible exact CopyAction.lift (Action.getState ..)
  | with_reducible exact CopyAction.lift (Action.task ..)
  | with_reducible exact CopyAction.lift (action_checkUserString ..)
  | with_reducible exact CopyAction.lift (action_readIfNext ..)
  | ((with_reducible apply CopyAction.lift); (with_reducible apply Action.stop); intro _ _ _ _; nofun)
  | with_reducible apply CopyAction.branch
  | with_reducible refine CopyAction.bind ?_ (fun _ => ?_)
  | split)

private theorem copyAct_pointersLoop (P : Nat → Prop) (cur : Option Tid)
    (fuel address : Nat) (reversed : List Nat) :
    CopyAction P cur ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers.loop)
      fuel address reversed) := by
  induction fuel generalizing address reversed with
  | zero =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers.loop))))
    exact CopyAction.fail _
  | succ fuel ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers.loop))))
    repeat' first | with_reducible exact ih _ _ | copy_act_step

private theorem copyAct_pointers (P : Nat → Prop) (cur : Option Tid) (address : Nat) :
    CopyAction P cur ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers) address) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers))))
  repeat' first | with_reducible exact copyAct_pointersLoop P cur .. | copy_act_step

private theorem copyAct_strings (P : Nat → Prop) (cur : Option Tid) (pointers : List Nat)
    (budget used : Nat) (mayFail : Nat → Bool) :
    CopyAction P cur ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.strings)
      pointers budget used mayFail) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.strings))))
  repeat' first | (refine CopyAction.loop _ _ _ (fun _ _ => ?_)) | copy_act_step

/-- The argument copy (lean-x86: `RLIMIT_AS` growth gap, `E2BIG` allocation answer) grows a
stack only at a user access of the caller. -/
private theorem copyAct_input (P : Nat → Prop) (cur : Option Tid)
    (path : List UInt8) (argv envp stackLimit : Nat) (mayFail : Nat → Bool) :
    Action P cur (ExceptT.run (LinuxLemmas.Execve.input path argv envp stackLimit mayFail)) := by
  change CopyAction P cur _
  unfold LinuxLemmas.Execve.input
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.input))))
  repeat' first
    | with_reducible exact copyAct_pointers P cur _
    | with_reducible exact copyAct_strings P cur ..
    | copy_act_step

private theorem execveFatal_peer {P : Nat → Prop} {file : FileId} {ctx : Context} {tid : Tid} {task : Task}
    (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (hcur : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (hnotInit : task.process ≠ .namespaceInit) :
    (∀ {out last}, ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx = .ok (out, last) →
      AvoidRel P ctx.kernel last.kernel ∧ SideKept ctx.kernel last.kernel ∧ out = .exits) ∧
    (∀ {sp start count rem}, ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx =
        .error (.input (.grewStack sp start count rem)) → False) := by
  have hclear : AvoidRel P ctx.kernel (ctx.kernel.clearUnkillable task.process) ∧
      SideKept ctx.kernel (ctx.kernel.clearUnkillable task.process) := by
    unfold KernelData.clearUnkillable
    split
    · exact ⟨AvoidRel.modifyProcess P ctx.kernel task.process _ (fun _ => rfl),
        ⟨id, ReadyKept.modifyProcess ctx.kernel task.process _ (fun _ => rfl)⟩⟩
    · exact ⟨.refl P _, .refl _⟩
  constructor
  · intro out last ran
    revert ran
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
    intro ran
    obtain ⟨running, c1, r1, ran⟩ := run_bind_ok ran
    obtain ⟨eq1, cur1⟩ := run_getCurrentTask r1; rw [eq1] at ran
    obtain rfl : task = running := by simpa [KernelData.currentTask?, hcur, found] using cur1
    obtain ⟨_, c2, r2, ran⟩ := run_bind_ok ran; cases r2
    obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran; cases r3
    have hready3 := hclear.2.ready ready
    obtain ⟨initT, hinit⟩ := Option.map_eq_some_iff.mp hready3.init
    have havF := AvoidRel.fatal_avoid (Q := P) hready3.root ⟨initT, hinit.1, hinit.2⟩ ran
    obtain ⟨hdepF, hout⟩ := Departs.fatal hinit.1 (fun eq => hnotInit (eq.symm.trans hinit.2)) ran
    have hmetaF : last.kernel.fileSystem.metadata = (ctx.kernel.clearUnkillable task.process).fileSystem.metadata := by
      unfold Exit.fatal at ran
      have ran := Transfers.run_get_bind ran; dsimp only at ran
      obtain ⟨_, c4, rc, ran⟩ := run_bind_ok ran
      have eq4 : c4 = Context.mk (ctx.kernel.clearUnkillable task.process) ctx.answers
          (ctx.events ++ [Event.execLoaderDeath task.process file]) ctx.failedGrowths ctx.cpu := by
        rw [Files.check_init_exit_eq] at rc
        cases hreq : task.process.requireNotGlobalInit (ctx.kernel.clearUnkillable task.process).hostFacts.nestedPidNamespace with
        | error f =>
          simp only [hreq, liftRequire] at rc
          dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at rc; cases rc
        | ok _ =>
          simp only [hreq, liftRequire] at rc
          exact (Prod.mk.inj (Except.ok.inj rc)).2.symm
      rw [eq4] at ran
      obtain ⟨members, mid, rcom, ran⟩ := run_bind_ok ran
      have ⟨_, _, hmf⟩ := commitGroup_avoid (P := P) hready3.init hnotInit rcom
      have hfast : (members.length == mid.kernel.tasks.size) = false := by
        have ⟨hmem, _⟩ := Departs.commitGroup rcom
        rw [hmem, ChildKept.commit_count rcom]
        exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (ChildKept.fewer_threads hinit.1 (fun eq => hnotInit (eq.symm.trans hinit.2))))
      have ran := Transfers.run_get_bind ran; try dsimp only at ran
      simp only [hfast, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ran
      cases ran; exact hmf
    exact ⟨hclear.1.trans havF, hclear.2.trans ⟨NoKvmDevice.of_sameMetadata hmetaF, fun _ => hdepF.ready hready3⟩, hout⟩
  · intro sp start count rem ran
    revert ran
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
    intro ran
    rcases KWalk.run_bind_error ran with h1 | ⟨running, c1, r1, ran⟩
    · unfold getCurrentTask at h1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
      split at h1 <;> cases h1
    obtain ⟨eq1, cur1⟩ := run_getCurrentTask r1; rw [eq1] at ran
    obtain rfl : task = running := by simpa [KernelData.currentTask?, hcur, found] using cur1
    rcases KWalk.run_bind_error ran with h2 | ⟨_, c2, r2, ran⟩
    · simp only [StateT.run_modify] at h2; cases h2
    cases r2
    rcases KWalk.run_bind_error ran with h3 | ⟨_, c3, r3, ran⟩
    · unfold modifyKernel setKernel at h3; simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind] at h3; cases h3
    cases r3
    unfold Exit.fatal at ran
    rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
    try dsimp only at ran
    rcases KWalk.run_bind_error ran with h4 | ⟨_, c4, rc, ran⟩
    · rw [Files.check_init_exit_eq] at h4
      cases hreq : task.process.requireNotGlobalInit (ctx.kernel.clearUnkillable task.process).hostFacts.nestedPidNamespace with
      | error f =>
        simp only [hreq, liftRequire] at h4
        dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at h4
        unfold MissingFact.stop at h4; split at h4 <;> cases h4
      | ok _ => simp only [hreq, liftRequire] at h4; cases h4
    rcases KWalk.run_bind_error ran with h5 | ⟨members, mid, rcom, ran⟩
    · exact commitGroup_no_grew h5
    have hready3 := hclear.2.ready ready
    obtain ⟨initT, hinit⟩ := Option.map_eq_some_iff.mp hready3.init
    have hfast : (members.length == mid.kernel.tasks.size) = false := by
      have heqC : c4 = Context.mk (ctx.kernel.clearUnkillable task.process) ctx.answers
          (ctx.events ++ [Event.execLoaderDeath task.process file]) ctx.failedGrowths ctx.cpu := by
        cases hreq : task.process.requireNotGlobalInit (ctx.kernel.clearUnkillable task.process).hostFacts.nestedPidNamespace with
        | error f =>
          rw [Files.check_init_exit_eq] at rc; simp only [hreq, liftRequire] at rc
          dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.run] at rc; cases rc
        | ok _ =>
          rw [Files.check_init_exit_eq] at rc; simp only [hreq, liftRequire] at rc
          exact (Prod.mk.inj (Except.ok.inj rc)).2.symm
      rw [heqC] at rcom
      have ⟨hmem, _⟩ := Departs.commitGroup rcom
      rw [hmem, ChildKept.commit_count rcom]
      exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (ChildKept.fewer_threads hinit.1 (fun eq => hnotInit (eq.symm.trans hinit.2))))
    rw [StateT.run_bind, StateT.run_get, pure_bind] at ran; try dsimp only at ran
    rcases KWalk.run_bind_error ran with hmod | ⟨_, _, rmod, ran⟩
    · unfold modifyKernel at hmod; simp only [StateT.run_modify] at hmod; cases hmod
    cases rmod
    simp only [hfast, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ran
    cases ran

private theorem execveComplete_peer {P : Nat → Prop} {work : PendingExec} {ctx : Context}
    {tid : Tid} {task : Task}
    (pk : PrefixData ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (hcur : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (hne : tid ≠ pid1) (hnotInit : task.process ≠ .namespaceInit)
    (hleader : task.process.leaderTid = tid) :
    (∀ {out last}, (Execve.complete work).run ctx = .ok (out, last) →
      AvoidRel P ctx.kernel last.kernel ∧ SideKept ctx.kernel last.kernel ∧
      ∀ c fp, out ≠ .restores c fp) ∧
    (∀ {sp start count rem}, (Execve.complete work).run ctx =
        .error (.input (.grewStack sp start count rem)) →
      ValidGrowthTarget ctx.kernel sp start count) := by
  let k0 := ctx.kernel
  let obs := k0.time.observations.get? (.threadCpu tid)
  let times := k0.time.observations.erase (.threadCpu tid)
  let k1 := k0.modifyProcess task.process fun p => { p with exitedLeader := none, signalTarget := none }
  let k2 : KernelData := { k1 with
    current := some tid
    pendingExecs := k1.pendingExecs.erase tid
    namespaceReaper := if task.process == .namespaceInit then tid else k1.namespaceReaper
    tasks := (k1.tasks.erase tid).insert tid { task with threadOrder := 0 }
    time := { k1.time with observations := obs.elim times (times.insert (.threadCpu tid)) } }
  have hk2_task : ∀ x, k2.task? x = if tid = x then some { task with threadOrder := 0 } else k0.task? x := by
    intro x
    simp only [k2, k1, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, tid_compare_eq]
    split <;> rfl
  have hk2_full : AvoidRel P k0 k2 ∧ Space0Layout k0 k2 ∧ SideKept k0 k2 := by
    have h1 : AvoidRel P k0 k1 := AvoidRel.modifyProcess P k0 task.process _ (fun _ => rfl)
    have hs1 : SideKept k0 k1 := ⟨id, ReadyKept.modifyProcess k0 task.process _ (fun _ => rfl)⟩
    have h2 : AvoidRel P k1 k2 := AvoidRel.of_bss
      (fun _ => BssStep.of_tables rfl rfl rfl (fun id t h => by
        rw [hk2_task] at h; split at h
        · rename_i eq; subst eq; cases Option.some.inj h; exact ⟨task, found, rfl⟩
        · exact ⟨t, h, rfl⟩) (by rw [hk2_task, ite_eq_right hne]; rfl))
      (fun pk' => pk'.defaultActions)
      (fun pk' i t h => by
        rw [hk2_task] at h; split at h
        · rename_i eq; subst eq; cases Option.some.inj h; exact pk'.seccomp tid task found
        · exact pk'.seccomp i t h)
      (fun pk' i t h => by
        rw [hk2_task] at h; split at h
        · rename_i eq; subst eq; cases Option.some.inj h; exact pk'.rseq tid task found
        · exact pk'.rseq i t h)
      (fun pk' i t h => by
        rw [hk2_task] at h; split at h
        · rename_i eq; subst eq; cases Option.some.inj h; exact pk'.noNotify tid task found
        · exact pk'.noNotify i t h)
      (fun pk' => execs_erase_isEmpty _ _ pk'.noPendingExecs)
      (fun pk' i t h => by
        rw [hk2_task] at h; split at h
        · rename_i eq; subst eq; cases Option.some.inj h; exact pk'.noExecPhase tid task found
        · exact pk'.noExecPhase i t h)
      (fun pk' i t c a h => by
        rw [hk2_task] at h; split at h
        · rename_i eq; subst eq; cases Option.some.inj h; exact pk'.noStarting tid task c a found
        · exact pk'.noStarting i t c a h)
      (fun pk' i t e w h hw => by
        rw [hk2_task] at h; split at h
        · rename_i eq; subst eq; cases Option.some.inj h; exact pk'.waits tid task e w found hw
        · exact pk'.waits i t e w h hw)
      (fun pk' t h => by rw [hk2_task, ite_eq_right hne] at h; exact pk'.pid1Settled t h)
      (fun pk' => pk'.sockets)
      (fun pk' => ⟨pk'.noKvm.files, pk'.noKvm.vms⟩)
      (fun pk' => pk'.bssValid.of_sameSpace0 rfl
        (fun t h => by rw [hk2_task, ite_eq_right hne] at h; exact pk'.bssValid.pid1Space t h) (Nat.le_refl _))
    refine ⟨h1.trans h2, Space0Layout.of_sameSpace0 rfl, hs1.trans ⟨id, fun r => ⟨r.root, ?_, r.actions⟩⟩⟩
    rw [hk2_task, ite_eq_right hne]; exact r.init
  have hmod5 : ∀ {c4 c5 : Context} {v : Unit},
      c4.kernel.current = some tid →
      (modifyCurrentTask fun t => Rseq.clear { t with robustHead := 0, clearChildTid := 0 }).run c4 = .ok (v, c5) →
      ∃ t4, c4.kernel.task? tid = some t4 ∧
        c5.kernel = c4.kernel.setTask tid (Rseq.clear { t4 with robustHead := 0, clearChildTid := 0 }) ∧
        AvoidRel P c4.kernel c5.kernel ∧ Space0Layout c4.kernel c5.kernel ∧ SideKept c4.kernel c5.kernel := by
    intro c4 c5 v hcur4 rmod
    obtain ⟨tid', t4, hcur4', ht4, hk5⟩ := run_modifyCurrentTask rmod
    obtain rfl : tid = tid' := Option.some.inj (hcur4.symm.trans hcur4')
    refine ⟨t4, ht4, hk5, ?_, hk5 ▸ Space0Layout.of_sameSpace0 rfl, ?_⟩
    · rw [hk5]
      exact AvoidRel.setTask P c4.kernel tid _ ht4 rfl (fun h => h) (fun _ => rfl) (fun _ _ => rfl)
        (fun h => h) (fun _ _ h => h _ _) (fun _ _ h hw => h _ _ hw) (fun eq => (hne eq).elim)
    · rw [hk5]
      exact ⟨id, fun r => ⟨r.root, by rw [task?_setTask, ite_eq_right hne]; exact r.init, r.actions⟩⟩
  constructor
  · intro out last ran
    unfold Execve.complete at ran
    obtain ⟨caller, c1, r1, ran⟩ := run_bind_ok ran
    obtain ⟨eq1, sel1⟩ := run_getCurrent r1; rw [eq1] at ran
    obtain rfl : tid = caller := Option.some.inj (hcur.symm.trans sel1)
    obtain ⟨running, c2, r2, ran⟩ := run_bind_ok ran
    obtain ⟨eq2, cur2⟩ := run_getCurrentTask r2; rw [eq2] at ran
    obtain rfl : task = running := by simpa [KernelData.currentTask?, hcur, found] using cur2
    have ran := Transfers.run_get_bind ran; try dsimp only at ran
    have ran := Walk.run_unless ran
    simp only [hleader, beq_self_eq_true, ↓reduceIte] at ran
    obtain ⟨_, c3, rset, ran⟩ := run_bind_ok ran; cases rset
    obtain ⟨_, c4, rcl, ran⟩ := run_bind_ok ran
    have hactCl := (exitCleanup_peer P (cur := some tid) (fun eq => hne (Option.some.inj eq)) tid task _).ok
      (hk2_full.1.prefixData pk) rfl rcl
    have hdepCl := Walk.Leaves.cleanup tid task _ rcl
    obtain ⟨_, c5, rmod, ran⟩ := run_bind_ok ran
    obtain ⟨t4, ht4, hk5, hav5, hly5, hsd5⟩ := hmod5 hactCl.1 rmod
    have hft2 : k2.task? tid = some { task with threadOrder := 0 } := by rw [hk2_task, if_pos rfl]
    obtain ⟨old, was, _, _, hpr4, _⟩ := hdepCl.tasks tid t4 ht4
    obtain rfl : { task with threadOrder := 0 } = old := Option.some.inj (hft2.symm.trans was)
    have hcur5 : c5.kernel.current = some tid := by rw [hk5]; exact hactCl.1
    have ht5 : c5.kernel.task? tid = some (Rseq.clear { t4 with robustHead := 0, clearChildTid := 0 }) := by
      rw [hk5, task?_setTask, if_pos rfl]
    have hav05 := (hk2_full.1.trans hactCl.2.1).trans hav5
    have hsd05 := (hk2_full.2.2.trans hactCl.2.2.2).trans hsd5
    have pk5 := hav05.prefixData pk
    have ready5 := hsd05.ready ready
    cases work with
    | killed file _ =>
      obtain ⟨havW, hsdW, hout⟩ := (execveFatal_peer (P := P) pk5 ready5 hcur5 ht5 (hpr4 ▸ hnotInit)).1 ran
      exact ⟨hav05.trans havW, hsd05.trans hsdW, by rw [hout]; intro _ _; nofun⟩
    | install file exe input choice layout stackLimit interpreter =>
      dsimp only at ran
      obtain ⟨failed, c6, rfail, ran⟩ := run_bind_ok ran
      have hsame6 := Execs.reads_allocationFailed .ENOMEM rfail
      cases failed with
      | true =>
        simp only [↓reduceIte] at ran
        obtain ⟨havW, hsdW, hout⟩ := (execveFatal_peer (P := P) (hsame6 ▸ pk5) (hsame6 ▸ ready5)
          (hsame6 ▸ hcur5) (hsame6 ▸ ht5) (hpr4 ▸ hnotInit)).1 ran
        rw [hsame6] at havW hsdW
        exact ⟨hav05.trans havW, hsd05.trans hsdW, by rw [hout]; intro _ _; nofun⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        have ran := Transfers.run_get_bind ran; try dsimp only at ran
        obtain ⟨files, c7, rft, ran⟩ := run_bind_ok ran
        obtain ⟨eq7, _⟩ := Transfers.run_getFileTable rft; rw [eq7] at ran
        obtain ⟨proc, c8, rpr, ran⟩ := run_bind_ok ran
        have hsame8 := Execs.reads_getProcess rpr
        obtain ⟨cur9, c9, rct, ran⟩ := run_bind_ok ran
        obtain ⟨eq9, hcur9⟩ := run_getCurrentTask rct
        obtain ⟨released, c10, lifted, ranL⟩ := run_bind_ok ran
        obtain ⟨hrel, rfl⟩ := Execs.run_liftM_gap_ok lifted
        obtain ⟨_, c11, set, rfin⟩ := run_bind_ok ranL
        rw [setReleased_run] at set; cases set; cases rfin
        have hfound6 : c6.kernel.task? tid = some cur9 := by
          rw [hsame8] at hcur9; simpa [KernelData.currentTask?, hsame6, hcur5] using hcur9
        have hinst :=
          installExecImage_avoid (P := P) (k := c6.kernel) (leader := tid) (pid := task.process)
            (spaceId := ⟨1 + c6.kernel.spaces.foldl (fun n id _ => max n id.val) 0⟩)
            (filesId := ⟨1 + c6.kernel.fileTables.foldl (fun n id _ => max n id.val) 0⟩)
            (task := { cur9 with
              space := ⟨1 + c6.kernel.spaces.foldl (fun n id _ => max n id.val) 0⟩
              fileTable := ⟨1 + c6.kernel.fileTables.foldl (fun n id _ => max n id.val) 0⟩
              phase := .user
              credentials := { task.credentials with
                suid := task.credentials.euid, sgid := some task.credentials.egid,
                fsuid := task.credentials.euid, fsgid := task.credentials.egid,
                capabilities := .empty, permittedCapabilities := .empty, keepCaps := false,
                processLimitFlag := .clear }
              name := Loader.execName input.execfn
              signalStack := { flags := task.signalStack.flags }, shstkFeaturesLocked := 0 })
            (group := { proc with
              limits := proc.limits.insert RLIMIT_STACK stackLimit
              signalActions := (Process.afterExec {} (proc.signalActions.foldl (fun mask sig action =>
                if action.handler == Signal.SIG_IGN then mask ||| Signal.bit sig else mask) 0)).signalActions })
            (files := (if c6.kernel.fileTableShared tid task.fileTable then files.copy else files).closeOnExec)
            (l := layout) (exe := exe) (input := input) (choice := choice) (file := file)
              (interpreter := interpreter)
            hne (fun h => by have := congrArg AddressSpaceId.val h; dsimp only at this; omega)
            rfl ((hsame6 ▸ pk5).seccomp tid cur9 hfound6)
            ((hsame6 ▸ pk5).rseq tid cur9 hfound6) ((hsame6 ▸ pk5).noNotify tid cur9 hfound6) rfl
            (fun sig => Files.after_exec_actions {} _ sig)
        have hspNe : task.space ≠ ⟨0⟩ := pk.peer_space_ne_zero hne found
        obtain ⟨havR, hsdR, _, _, _, _⟩ := releaseDeparted_peer (P := P) (hinst.1.prefixData (hsame6 ▸ pk5)) hspNe hrel
        rw [hsame6] at hinst havR hsdR
        exact ⟨hav05.trans (hinst.1.trans havR), hsd05.trans (hinst.2.2.trans hsdR), fun _ _ => nofun⟩
  · intro sp start count rem ran
    unfold Execve.complete at ran
    rcases KWalk.run_bind_error ran with h1 | ⟨caller, c1, r1, ran⟩
    · unfold getCurrent at h1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1; split at h1 <;> cases h1
    obtain ⟨eq1, sel1⟩ := run_getCurrent r1; rw [eq1] at ran
    obtain rfl : tid = caller := Option.some.inj (hcur.symm.trans sel1)
    rcases KWalk.run_bind_error ran with h2 | ⟨running, c2, r2, ran⟩
    · unfold getCurrentTask at h2; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h2; split at h2 <;> cases h2
    obtain ⟨eq2, cur2⟩ := run_getCurrentTask r2; rw [eq2] at ran
    obtain rfl : task = running := by simpa [KernelData.currentTask?, hcur, found] using cur2
    rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
    dsimp only at ran
    split at ran
    · rcases KWalk.run_bind_error ran with hu | ⟨_, _, hu, _⟩ <;> cases hu
    simp only [hleader, beq_self_eq_true, ↓reduceIte] at ran
    rcases KWalk.run_bind_error ran with hset | ⟨_, c3, rset, ran⟩
    · unfold setKernel at hset; simp only [StateT.run_modify] at hset; cases hset
    cases rset
    rcases KWalk.run_bind_error ran with hcl | ⟨_, c4, rcl, ran⟩
    · exact ((exitCleanup_peer P (cur := some tid) (fun eq => hne (Option.some.inj eq)) tid task _).grew
        (hk2_full.1.prefixData pk) rfl hcl).pullback hk2_full.2.1 pk
    have hactCl := (exitCleanup_peer P (cur := some tid) (fun eq => hne (Option.some.inj eq)) tid task _).ok
      (hk2_full.1.prefixData pk) rfl rcl
    have hdepCl := Walk.Leaves.cleanup tid task _ rcl
    rcases KWalk.run_bind_error ran with hmod | ⟨_, c5, rmod, ran⟩
    · unfold modifyCurrentTask getCurrent getCurrentTask modifyKernel setKernel at hmod
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmod
      split at hmod
      · simp only [StateT.run_pure, pure_bind] at hmod
        split at hmod
        · simp only [StateT.run_pure, StateT.run_modify, pure_bind] at hmod; cases hmod
        · cases hmod
      · cases hmod
    obtain ⟨t4, ht4, hk5, hav5, hly5, hsd5⟩ := hmod5 hactCl.1 rmod
    have hft2 : k2.task? tid = some { task with threadOrder := 0 } := by rw [hk2_task, if_pos rfl]
    obtain ⟨old, was, _, _, hpr4, _⟩ := hdepCl.tasks tid t4 ht4
    obtain rfl : { task with threadOrder := 0 } = old := Option.some.inj (hft2.symm.trans was)
    have hcur5 : c5.kernel.current = some tid := by rw [hk5]; exact hactCl.1
    have ht5 : c5.kernel.task? tid = some (Rseq.clear { t4 with robustHead := 0, clearChildTid := 0 }) := by
      rw [hk5, task?_setTask, if_pos rfl]
    have hav05 := (hk2_full.1.trans hactCl.2.1).trans hav5
    have hsd05 := (hk2_full.2.2.trans hactCl.2.2.2).trans hsd5
    have pk5 := hav05.prefixData pk
    have ready5 := hsd05.ready ready
    cases work with
    | killed file _ => exact ((execveFatal_peer (P := P) pk5 ready5 hcur5 ht5 (hpr4 ▸ hnotInit)).2 ran).elim
    | install file exe input choice layout stackLimit interpreter =>
      dsimp only at ran
      rcases KWalk.run_bind_error ran with h1 | ⟨failed, c6, rfail, ran⟩
      · exact ((action_readIfNext P (some tid) (.error .ENOMEM)).grew pk5 hcur5 h1).pullback
          ((hk2_full.2.1.trans hactCl.2.2.1).trans (Space0Layout.of_sameSpace0 (by rw [hk5]; rfl))) pk
      have hsame6 := Execs.reads_allocationFailed .ENOMEM rfail
      cases failed with
      | true =>
        simp only [↓reduceIte] at ran
        exact ((execveFatal_peer (P := P) (hsame6 ▸ pk5) (hsame6 ▸ ready5) (hsame6 ▸ hcur5) (hsame6 ▸ ht5) (hpr4 ▸ hnotInit)).2 ran).elim
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
        try dsimp only at ran
        rcases KWalk.run_bind_error ran with hft | ⟨files, c7, rft, ran⟩
        · unfold getFileTable at hft; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hft; split at hft <;> cases hft
        obtain ⟨eq7, _⟩ := Transfers.run_getFileTable rft; rw [eq7] at ran
        rcases KWalk.run_bind_error ran with hpr | ⟨proc, c8, rpr, ran⟩
        · unfold getProcess at hpr; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hpr; split at hpr <;> cases hpr
        have hsame8 := Execs.reads_getProcess rpr
        rcases KWalk.run_bind_error ran with hct | ⟨cur9, c9, rct, ran⟩
        · unfold getCurrentTask at hct; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hct; split at hct <;> cases hct
        obtain ⟨eq9, hcur9⟩ := run_getCurrentTask rct
        rcases KWalk.run_bind_error ran with hem | ⟨_, _, _, ran⟩
        · obtain ⟨_, gap⟩ := run_liftM_gap_error hem; cases gap
        rcases KWalk.run_bind_error ran with hset | ⟨_, _, _, hfin⟩
        · rw [setReleased_run] at hset; cases hset
        · cases hfin

private structure ExecveBody (P : Nat → Prop) (cur : Option Tid) (k : KernelData) (op : SysM Outcome) : Prop where
  ok : ∀ {ctx last out}, PrefixData k → ctx.kernel = k → k.current = cur →
    op.run ctx = .ok (out, last) →
    AvoidRel P k last.kernel ∧ SideKept k last.kernel ∧ ∀ c fp, out ≠ .restores c fp
  grew : ∀ {ctx sp start count rem}, PrefixData k → ctx.kernel = k → k.current = cur →
    op.run ctx = .error (.input (.grewStack sp start count rem)) →
    ValidGrowthTarget k sp start count

/-- `execve` by a lone peer, on lean-x86: the walk is `LinuxLemmas.Execve.execute_walk` (up to
`complete` the call only clears the RLIMIT_NPROC flag and schedules the rseq refresh) and
`LinuxLemmas.Execve.Growth.execute_errors` (a growth stop comes from the path check, the argument copy or
`complete`). -/
private theorem execveBody_peer {P : Nat → Prop} {k0 : KernelData} {tid : Tid} {task : Task}
    (raw : RawArguments) (ready : Files.DeliveryReady k0)
    (hcur : k0.current = some tid) (found : k0.task? tid = some task)
    (hne : tid ≠ pid1) (hnotInit : task.process ≠ .namespaceInit)
    (hleader : task.process.leaderTid = tid)
    (halone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid) :
    ExecveBody P (some tid) k0 (Execve.execute raw) := by
  let k1 := k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have stepL : AvoidRel P k0 (k0.setTask tid (LinuxLemmas.Execve.limitCleared task)) ∧ Space0Layout k0 (k0.setTask tid (LinuxLemmas.Execve.limitCleared task)) ∧
      SideKept k0 (k0.setTask tid (LinuxLemmas.Execve.limitCleared task)) :=
    ⟨AvoidRel.setTask P k0 tid _ found rfl (fun h => h) (fun h => h) (fun _ h2 => h2)
        (fun h => h) (fun _ _ h => h _ _) (fun _ _ h hw => h _ _ hw) (fun eq => (hne eq).elim),
      Space0Layout.of_sameSpace0 rfl, SideKept.setTask _ found rfl⟩
  have step1 : AvoidRel P k0 k1 ∧ Space0Layout k0 k1 ∧ SideKept k0 k1 :=
    ⟨AvoidRel.setTask P k0 tid _ found rfl (fun h => h) (fun h => h)
        (fun h1 _ => by simp [Rseq.scheduleRefresh, LinuxLemmas.Execve.limitCleared, h1])
        (fun h => h) (fun _ _ h => h _ _) (fun _ _ h hw => h _ _ hw) (fun eq => (hne eq).elim),
      Space0Layout.of_sameSpace0 rfl, SideKept.setTask _ found rfl⟩
  have hcurL : (k0.setTask tid (LinuxLemmas.Execve.limitCleared task)).current = some tid := hcur
  have hcur1 : k1.current = some tid := hcur
  have hfound1 : k1.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
    rw [task?_setTask, if_pos rfl]
  have peersEmpty : ((k0.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro ⟨a, b⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have was : k0.task? a = some b := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have same : b.process = task.process := by simpa using grouped
    simp [halone a b was same]
  refine ⟨fun pk eq _ ran => ?_, fun pk eq _ ran => ?_⟩
  · exact LinuxLemmas.Execve.execute_walk
      (T := fun out u => AvoidRel P k0 u ∧ SideKept k0 u ∧ ∀ c fp, out ≠ .restores c fp)
      hcur found peersEmpty
      (fun _ => ⟨.refl P _, .refl _, fun _ _ => nofun⟩)
      (fun _ _ => ⟨stepL.1, stepL.2.2, fun _ _ => nofun⟩)
      (fun _ => ⟨step1.1, step1.2.2, fun _ _ => nofun⟩)
      (fun work ctx' last' out' held ran' => by
        have held : ctx'.kernel = k1 := held
        obtain ⟨hav, hsd, hout⟩ := (execveComplete_peer (P := P)
          (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
          (held ▸ step1.1.prefixData pk) (held ▸ step1.2.2.ready ready) (held ▸ hcur1)
          (held ▸ hfound1) hne hnotInit hleader).1 ran'
        rw [held] at hav hsd
        exact ⟨step1.1.trans hav, step1.2.2.trans hsd, hout⟩)
      eq ran
  · exact LinuxLemmas.Execve.Growth.execute_errors
      (G := fun s1 s2 s3 _ => ValidGrowthTarget k0 s1 s2 s3)
      hcur found peersEmpty
      (fun n c s1 s2 s3 s4 held bad =>
        held ▸ (action_checkUserString P (some tid) _ n).grew (held ▸ pk) (held ▸ hcur) bad)
      (fun p l m c s1 s2 s3 s4 held bad => by
        rcases held with held | held
        · exact held ▸ (copyAct_input P (some tid) p _ _ l m).grew (held ▸ pk) (held ▸ hcur) bad
        · have g := (copyAct_input P (some tid) p _ _ l m).grew (held ▸ stepL.1.prefixData pk)
            (held ▸ hcurL) bad
          rw [held] at g
          exact g.pullback stepL.2.1 pk)
      (fun work c s1 s2 s3 s4 held bad => by
        have g := (execveComplete_peer (P := P)
          (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
          (held ▸ step1.1.prefixData pk) (held ▸ step1.2.2.ready ready) (held ▸ hcur1)
          (held ▸ hfound1) hne hnotInit hleader).2 bad
        rw [held] at g
        exact g.pullback step1.2.1 pk)
      eq ran

private def ExecveInv (tid : Tid) (k : KernelData) : Prop :=
  Files.DeliveryReady k ∧ k.current = some tid ∧
    ∃ task, k.task? tid = some task ∧ task.process ≠ .namespaceInit ∧
      task.process.leaderTid = tid ∧
      ∀ other t, k.task? other = some t → t.process = task.process → other = tid

private theorem ExecveInv.grow {tid : Tid} {k : KernelData} {id : AddressSpaceId}
    {start count perm kind} (h : ExecveInv tid k) :
    ExecveInv tid (StackGrowth.grow k id start count perm kind) := by
  have hq := Quiet.grow k id start count perm kind
  refine ⟨(SideKept.grow k id start count perm kind).ready h.1, hq.current.trans h.2.1, ?_⟩
  obtain ⟨task, ht, hni, hlead, halone⟩ := h.2.2
  exact ⟨task, by simpa only [KernelData.task?, hq.tasks] using ht, hni, hlead,
    fun other t ho => halone other t (by simpa only [KernelData.task?, hq.tasks] using ho)⟩

theorem execve_peer {P : Nat → Prop} {k raw answers cpu r}
    (pk : PrefixData k) (ready : Files.DeliveryReady k)
    {tid : Tid} {task : Task} (hcur : k.current = some tid) (found : k.task? tid = some task)
    (hne : tid ≠ pid1) (hnotInit : task.process ≠ .namespaceInit)
    (hleader : task.process.leaderTid = tid)
    (halone : ∀ other t, k.task? other = some t → t.process = task.process → other = tid)
    (ran : Syscalls.execute k 59 raw answers cpu = .ok r) :
    AvoidRel P k r.kernel ∧ SideKept k r.kernel ∧ ∀ c fp, r.outcome ≠ .restores c fp := by
  refine dispatch_at (P := P) (post := fun out => ∀ c fp, out ≠ .restores c fp)
    pk (handler := fun raw => growingStacks (Execve.execute raw)) rfl (fun body => ?_) ran
  let initCtx : Context := { kernel := k, answers := answers, cpu := cpu }
  have initInv : ExecveInv tid initCtx.kernel := ⟨ready, hcur, task, found, hnotInit, hleader, halone⟩
  have pk0 : PrefixData initCtx.kernel := pk
  change AvoidRel P initCtx.kernel _ ∧ SideKept initCtx.kernel _ ∧ _
  change (growingStacks (Execve.execute raw)).run initCtx = .ok (_, _) at body
  unfold growingStacks at body
  dsimp only [StateT.run] at body
  generalize fuelEq : initCtx.answers.length + 1 = fuel at body
  generalize stateEq : initCtx.kernel = state at body pk0 initInv ⊢
  generalize answersEq : initCtx.answers = ans at body
  clear fuelEq stateEq answersEq
  induction fuel generalizing state ans with
  | zero => contradiction
  | succ fuel ih =>
    conv at body => lhs; whnf
    split at body
    · rename_i sp start count rem hstep
      dsimp only at body
      split at body
      · rename_i stack hmap
        have ⟨rdy, hcS, tS, htS, hniS, hleadS, haloneS⟩ := initInv
        have hgrow : AvoidRel P state (StackGrowth.grow state ⟨sp⟩ start count stack.permissions stack.kind) := by
          by_cases hpeer : (⟨sp⟩ : AddressSpaceId) ≠ ⟨0⟩
          · exact AvoidRel.grow_peer P state hpeer start count stack.permissions stack.kind
          · have hzero : sp = 0 := congrArg AddressSpaceId.val (Classical.not_not.mp hpeer)
            subst hzero
            exact AvoidRel.grow_zero hmap (fun pk' =>
              (execveBody_peer (P := P) raw rdy hcS htS hne hniS hleadS haloneS).grew pk' rfl hcS hstep)
        have hsideG := SideKept.grow state ⟨sp⟩ start count stack.permissions stack.kind
        obtain ⟨hih, hside, hout⟩ := ih _ (hgrow.prefixData pk0) (ExecveInv.grow initInv) _ body
        exact ⟨hgrow.trans hih, hsideG.trans hside, hout⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj body)
      obtain ⟨rdy, hcS, tS, htS, hniS, hleadS, haloneS⟩ := initInv
      have hok := (execveBody_peer (P := P) raw rdy hcS htS hne hniS hleadS haloneS).ok pk0 rfl hcS accepted
      exact hok
    · contradiction

end PrefixExitExec

/-! ## `AvoidRel` for `notifyParent`, `completeSyscall`, and `Decision.reply` + `BssStep.reply_peer` -/

namespace AvoidRel

/-- Idle `.reply` notifying a parent of an exited child preserves `AvoidRel Q` and `SideKept`. -/
theorem notifyParent {Q : Nat → Prop} {k next : KernelData} {answers events}
    (observed : k.notifyParent answers = some (next, events)) :
    AvoidRel Q k next ∧ SideKept k next := by
  unfold KernelData.notifyParent at observed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at observed
  obtain ⟨pid, _, status, _, packet⟩ := observed
  cases answers with
  | nil => cases packet
  | cons answer rest =>
    simp only [Option.bind_eq_some_iff] at packet
    obtain ⟨allocated, _, ⟨after, tail⟩, queued, eq⟩ := packet
    cases tail with
    | nil =>
      obtain rfl : ({ after with notifyingChild := none } : KernelData) = next :=
        congrArg Prod.fst (Option.some.inj eq)
      obtain ⟨_, hav, _, hsd⟩ := PrefixExitExec.queueParentNotification_full (P := Q) queued
      exact ⟨hav.trans AvoidRel.of_same, hsd.trans SideKept.of_same⟩
    | cons => cases eq

/-- `Engine.completeSyscall` preserves `AvoidRel Q` and `NoKvmDevice` whenever the handler left
default signal dispositions, a live global init, and did not restore a signal frame. -/
theorem completeSyscall {Q : Nat → Prop} {s u : KernelState} {r : Syscalls.Result} {t es}
    (ready : Files.DeliveryReady r.kernel)
    (kept : ∀ c fp, r.outcome ≠ .restores c fp)
    (ran : Engine.completeSyscall P s t r = .next u es) :
    AvoidRel Q r.kernel u.external ∧ (NoKvmDevice r.kernel → NoKvmDevice u.external) := by
  cases out : r.outcome with
  | returns value =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · have gaps : ∀ (c : Prop) [Decidable c] (a b),
          (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
        intro c _ a b
        split <;> nofun
      exact (gaps _ _ _ ran).elim
    cases caller : r.kernel.pendingSyscall? t with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      let resumed := Engine.resumeSyscall { s with external := r.kernel } c
        (Engine.returnFromSyscall c.entry value)
      have hset : AvoidRel Q r.kernel resumed.external := by
        change AvoidRel Q r.kernel (r.kernel.setTask t { c.task with phase := .user })
        exact AvoidRel.setTask Q r.kernel t { c.task with phase := .user } (TaskAt.lookup c.toTaskAt)
          rfl (fun h => h) (fun h => h) (fun _ h => h) (fun _ => by nofun) (fun _ _ _ => by nofun)
          (fun _ _ _ h => by cases h) (fun _ s0 => ⟨s0.rseq, s0.notify, trivial⟩)
      have hinit : ∃ initT, resumed.external.task? pid1 = some initT ∧ initT.process = .namespaceInit := by
        obtain ⟨initT, hi, hp⟩ := Option.map_eq_some_iff.mp ready.init
        change ∃ initT, (r.kernel.setTask t { c.task with phase := .user }).task? pid1 = some initT ∧ initT.process = .namespaceInit
        rw [task?_setTask]
        split
        · rename_i eq; subst eq
          obtain rfl : initT = c.task := Option.some.inj (hi.symm.trans (TaskAt.lookup c.toTaskAt))
          exact ⟨{ c.task with phase := .user }, rfl, hp⟩
        · exact ⟨initT, hi, hp⟩
      have active : Files.DeliveryReady resumed.external := by
        obtain ⟨initT, hi, hp⟩ := hinit
        exact ⟨ready.root, by rw [hi, Option.map_some, hp], ready.actions⟩
      have hdel := AvoidRel.deliver (Q := Q) ready.root hinit ran
      have hframe := Files.default_delivery_frame active ran
      exact ⟨hset.trans hdel, fun hnk => NoKvmDevice.of_sameMetadata (congrArg FileSystem.metadata hframe.filesystem) hnk⟩
  | blocked =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran
    · cases ran
      exact ⟨AvoidRel.current Q r.kernel none, id⟩
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran
      have hmod : AvoidRel Q r.kernel (Rseq.scheduleRefreshFor r.kernel t) := by
        unfold Rseq.scheduleRefreshFor
        exact AvoidRel.modifyTask Q r.kernel t Rseq.scheduleRefresh (fun _ => rfl) (fun _ h => h) (fun _ h => h)
          (fun _ h1 h2 => by unfold Rseq.scheduleRefresh; simp [h1, h2]) (fun _ h => h)
          (fun _ _ _ h => h _ _) (fun _ _ _ h hw => h _ _ hw)
          (fun _ _ s0 => ⟨s0.rseq, by unfold Rseq.scheduleRefresh; simp [s0.rseq, s0.notify], s0.phase⟩)
      exact ⟨hmod.trans (AvoidRel.current Q (Rseq.scheduleRefreshFor r.kernel t) none), id⟩
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    cases ran
    exact ⟨.refl Q _, id⟩
  | executes entry stack =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    obtain ⟨initT, hi, hp⟩ := Option.map_eq_some_iff.mp ready.init
    have hdel := AvoidRel.deliver (Q := Q) ready.root ⟨initT, hi, hp⟩ ran
    have hframe := Files.default_delivery_frame ready ran
    exact ⟨hdel, fun hnk => NoKvmDevice.of_sameMetadata (congrArg FileSystem.metadata hframe.filesystem) hnk⟩
  | restores c fp => exact (kept c fp out).elim

/-- User-memory write disjointness for PID 1's pending syscall `(nr, raw)` (vacuously unused for
peers `k.current ≠ some pid1`). -/
def SyscallWriteDisjoint (Q : Nat → Prop) (k : KernelData) (nr : BitVec 64) (raw : RawArguments) : Prop :=
  match nr.toNat with
  | 0 => raw.arg2.toNat + min raw.arg3.toNat Files.maxRwCount ≤ 2 ^ 64 ∧
      ∀ i < raw.arg3.toNat, ¬ Q (raw.arg2.toNat + i)
  | 9 => Memory.Mmap.Arguments.decode raw =
      ⟨0x800000000000, 0x1000, 0, 0x100022, 0xffffffffffffffff, 0⟩
  | 16 => PrefixTransfers.NsmWriteDisjoint Q k raw.arg3
  | 57 => ¬ ∀ a, Q a
  | 61 => (raw.arg2 = 0 ∨ ∀ i < 4, ¬ Q (raw.arg2.toNat + i)) ∧
      (raw.arg4 = 0 ∨ ∀ i < 144, ¬ Q (raw.arg4.toNat + i))
  | 228 => ∀ i < 16, ¬ Q (raw.arg2.toNat + i)
  -- `clock_nanosleep`: a relative sleep saves `arg4`; a signal that interrupts it with time left
  -- writes the 16-byte remainder there (`Time/Nanosleep.lean` `interrupt`).
  | 230 => ((raw.arg2.setWidth 32) &&& LinuxUser.Syscalls.Time.Nanosleep.TIMER_ABSTIME) ≠ 0 ∨
      raw.arg4 = 0 ∨ ∀ i < 16, ¬ Q (raw.arg4.toNat + i)
  | 293 => ∀ i < 8, ¬ Q (raw.arg1.toNat + i)
  | 318 => ∀ i < raw.arg2.toNat, ¬ Q (raw.arg1.toNat + i)
  | 10 | 11 | 12 | 19 | 59 | 158 | 231 | 302 => False
  | _ => True

/-- Any accepted `.reply answers` step preserves `AvoidRel Q` and `NoKvmDevice`, provided:
* `pk : PrefixData s.external`, `ready : DeliveryReady s.external`, `noKvm : NoKvmDevice s.external`;
* `targets : Transfers.CallerTargets s.external`;
* pending syscalls lie in `childReplyNumbers`, `socket(41)` uses `AF_VSOCK`, `ioctl(16)` hits `IoctlSite`;
* peers (`t ≠ pid1`) are not in `.namespaceInit`, and `execve(59)` is leader & single-threaded;
* if `s.external.current = some pid1`, its pending syscall satisfies `SyscallWriteDisjoint Q`. -/
theorem reply {Q : Nat → Prop} {s u : KernelState} {answers es}
    (pk : PrefixData s.external) (ready : Files.DeliveryReady s.external) (noKvm : NoKvmDevice s.external)
    (targets : Transfers.CallerTargets s.external)
    (nrIn : ∀ t (call : KernelData.PendingSyscall s.external t),
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers)
    (vsock : ∀ t (call : KernelData.PendingSyscall s.external t),
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      Engine.syscallNumber call.entry.context = 41 →
      (Socket.Create.Arguments.decode (Engine.syscallArguments call.entry.context)).family =
        LinuxUser.Socket.AF_VSOCK)
    (ioctlSite : ∀ t (call : KernelData.PendingSyscall s.external t),
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      Engine.syscallNumber call.entry.context = 16 →
      Transfers.IoctlSite ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat s.external)
    (peerGroup : ∀ t task, t ≠ pid1 → s.external.task? t = some task → task.process ≠ .namespaceInit)
    (execveShape : ∀ t (call : KernelData.PendingSyscall s.external t),
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      Engine.syscallNumber call.entry.context = 59 →
      call.task.process.leaderTid = t ∧
      ∀ other task', s.external.task? other = some task' → task'.process = call.task.process → other = t)
    (disj : ∀ (call : KernelData.PendingSyscall s.external pid1),
      s.external.current = some pid1 → s.external.pendingSyscall? pid1 = some call →
      SyscallWriteDisjoint Q s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context))
    (step : Engine.step P s (.reply answers) = .next u es) :
    AvoidRel Q s.external u.external ∧ NoKvmDevice u.external := by
  rcases reply_cases pk.seccomp step with
    ⟨_, next, hnot, rfl⟩ | ⟨t, hcur, hcall | hexit | hexec | hstart⟩
  · obtain ⟨hav, hsd⟩ := AvoidRel.notifyParent (Q := Q) hnot
    exact ⟨hav, hsd.noKvm noKvm⟩
  · obtain ⟨call, r, hp, ran, comp⟩ := hcall
    have hfound : s.external.task? t = some call.task := TaskAt.lookup call.toTaskAt
    have hnr := nrIn t call hcur hp
    have hdisj : s.external.current ≠ some pid1 ∨
        SyscallWriteDisjoint Q s.external (Engine.syscallNumber call.entry.context)
          (Engine.syscallArguments call.entry.context) := by
      by_cases h1 : t = pid1
      · subst h1; exact .inr (disj call hcur hp)
      · exact .inl (by rw [hcur]; intro eq; exact h1 (Option.some.inj eq))
    have hrun : AvoidRel Q s.external r.kernel ∧ SideKept s.external r.kernel ∧
        ∀ c fp, r.outcome ≠ .restores c fp := by
      have wrap : ∀ {a b : Prop}, a ∧ b ∧ Walk.NoRestore r.outcome →
          a ∧ b ∧ ∀ c fp, r.outcome ≠ .restores c fp := fun ⟨x, y, z⟩ => ⟨x, y, z.1⟩
      generalize hnum : Engine.syscallNumber call.entry.context = nr at hnr ran hdisj
      have hnrNat : nr.toNat ∈ childReplyNumbers := hnr
      simp only [childReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at hnrNat
      have hnumEq : ∀ n : Nat, nr.toNat = n → nr = BitVec.ofNat 64 n := fun n hn => by
        apply BitVec.toNat_inj.mp; rw [hn]; simp [Nat.mod_eq_of_lt (show n < 2^64 by omega)]
      rcases hnrNat with h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (have heq := hnumEq _ h; subst heq)
      · exact wrap (PrefixTransfers.read pk ready targets hdisj ran)
      · exact wrap (PrefixTransfers.write pk ready targets ran)
      · exact wrap (PrefixSyscalls.openSyscall pk noKvm ran)
      · exact wrap (PrefixSyscalls.close pk ran)
      · exact wrap (PrefixSyscalls.lseek pk ran)
      · exact wrap (PrefixSyscalls.mmap pk hdisj ran)
      · exact wrap (PrefixSyscalls.mprotect pk (hdisj.resolve_right id) ran)
      · exact wrap (PrefixSyscalls.munmap pk (hdisj.resolve_right id) ran)
      · exact wrap (PrefixSyscalls.brk pk (hdisj.resolve_right id) ran)
      · exact wrap (PrefixTransfers.ioctl pk (ioctlSite t call hcur hp hnum) hdisj ran)
      · exact wrap (PrefixTransfers.readv pk ready targets (hdisj.resolve_right id) ran)
      · exact wrap (PrefixTransfers.writev pk ready targets ran)
      · exact wrap (PrefixSyscalls.dup2 pk ran)
      · exact wrap (PrefixSyscalls.pause pk ran)
      · exact wrap (PrefixSyscalls.socket pk (vsock t call hcur hp hnum) ran)
      · exact wrap (PrefixSyscalls.connect pk ran)
      · exact wrap (PrefixSyscalls.fork pk (fun hall => by
          rcases hdisj with hne | hno; exact hne; exact (hno hall).elim) ran)
      · have hne : t ≠ pid1 := by
          intro h1; subst h1; exact (hdisj.resolve_right id) hcur
        obtain ⟨hlead, halone⟩ := execveShape t call hcur hp hnum
        exact PrefixExitExec.execve_peer pk ready hcur hfound hne (peerGroup t call.task hne hfound)
          hlead halone ran
      · exact wrap (PrefixSyscalls.wait4 pk (hdisj.imp id And.left) (hdisj.imp id And.right) ran)
      · exact wrap (PrefixSyscalls.kill pk ready ran)
      · exact wrap (PrefixSyscalls.setresuid pk ran)
      · exact wrap (PrefixSyscalls.setresgid pk ran)
      · exact wrap (PrefixSyscalls.arch_prctl pk (hdisj.resolve_right id) ran)
      · exact wrap (PrefixSyscalls.set_tid_address pk ran)
      · exact wrap (PrefixSyscalls.clock_gettime pk hdisj ran)
      · exact wrap (PrefixSyscalls.clock_nanosleep pk ran)
      · have hne : t ≠ pid1 := by
          intro h1; subst h1; exact (hdisj.resolve_right id) hcur
        exact wrap (PrefixExitExec.exitGroup_peer pk ready hcur hfound hne
          (peerGroup t call.task hne hfound) ran)
      · exact wrap (PrefixSyscalls.pipe2 pk hdisj ran)
      · exact wrap (PrefixSyscalls.prlimit64 pk (hdisj.resolve_right id) ran)
      · exact wrap (PrefixSyscalls.getrandom pk hdisj ran)
    obtain ⟨hav1, hsd1, hnoRest⟩ := hrun
    obtain ⟨hav2, hnk2⟩ := AvoidRel.completeSyscall (Q := Q) (hsd1.ready ready) hnoRest comp
    exact ⟨hav1.trans hav2, hnk2 (hsd1.noKvm noKvm)⟩
  · obtain ⟨task, work, r, hfound, hph, ran, comp⟩ := hexit
    have hne : t ≠ pid1 := by
      intro h1; subst h1
      have hs := (pk.pid1Settled task hfound).phase
      rw [hph] at hs; exact hs
    obtain ⟨hav1, hsd1, hnoRest⟩ := PrefixExitExec.advanceExit_peer pk hcur hfound hne
      (peerGroup t task hne hfound) ran
    obtain ⟨hav2, hnk2⟩ := AvoidRel.completeSyscall (Q := Q) (hsd1.ready ready) hnoRest.1 comp
    exact ⟨hav1.trans hav2, hnk2 (hsd1.noKvm noKvm)⟩
  · obtain ⟨task, _, hfound, hph, _, _⟩ := hexec
    exact (pk.noExecPhase t task hfound hph).elim
  · obtain ⟨task, ctx', addr, _, hfound, hph, _, _⟩ := hstart
    exact (pk.noStarting t task ctx' addr hfound hph).elim

end AvoidRel

namespace BssStep

/-- Any accepted `.reply answers` step when PID 1 is NOT current (`s.external.current ≠ some pid1`)
preserves PID 1's entire BSS. -/
theorem reply_peer {s u : KernelState} {answers es}
    (pk : PrefixData s.external) (ready : Files.DeliveryReady s.external) (noKvm : NoKvmDevice s.external)
    (targets : Transfers.CallerTargets s.external)
    (hnotPid1 : s.external.current ≠ some pid1)
    (nrIn : ∀ t (call : KernelData.PendingSyscall s.external t),
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers)
    (vsock : ∀ t (call : KernelData.PendingSyscall s.external t),
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      Engine.syscallNumber call.entry.context = 41 →
      (Socket.Create.Arguments.decode (Engine.syscallArguments call.entry.context)).family =
        LinuxUser.Socket.AF_VSOCK)
    (ioctlSite : ∀ t (call : KernelData.PendingSyscall s.external t),
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      Engine.syscallNumber call.entry.context = 16 →
      Transfers.IoctlSite ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat s.external)
    (peerGroup : ∀ t task, t ≠ pid1 → s.external.task? t = some task → task.process ≠ .namespaceInit)
    (execveShape : ∀ t (call : KernelData.PendingSyscall s.external t),
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      Engine.syscallNumber call.entry.context = 59 →
      call.task.process.leaderTid = t ∧
      ∀ other task', s.external.task? other = some task' → task'.process = call.task.process → other = t)
    (step : Engine.step P s (.reply answers) = .next u es) :
    BssStep s.external u.external :=
  (AvoidRel.reply (Q := fun _ => True) pk ready noKvm targets nrIn vsock ioctlSite peerGroup
    execveShape (fun _ h1 _ => (hnotPid1 h1).elim) step).1.bssAll (fun _ => trivial) pk

end BssStep

end ProvableZdr.Gate.Proof
