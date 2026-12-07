import Lean
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepWriter
import ProvableZdr.Gate.Proof.Machine.ChildInstall

/-! # Closing the sole writer of the input pipe

At PID 1's pending `close(fd0)` on the input pipe, when the pipe has a sole writer (`SoleWriter`),
the descriptor `fd0` is the writer's only slot, no task waits on it (PID 1 is in its syscall), no
driver holds it and it is not in flight. So `close` releases it, and no writable description on the
pipe is left (`closeLast`). -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open CryptoBridge
open ProvableZdr.Gate.Proof.Launch (PendingPipeClose)

open Lean in
local macro "prep%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
    (`ProvableZdr.Gate.Proof.Launch ++ n.getId)))

/-! ## Pipe descriptions through a release -/

theorem mapEpolls_pipe {files : OpenFileTable} {g : Epoll.State → Epoll.State} {id : OpenFileId}
    {f : OpenFile} {p : PipeId}
    (got : (files.mapEpolls g).openFiles.get? id = some f) (target : f.target = .pipe p) :
    files.openFiles.get? id = some f := by
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at got ⊢
  obtain ⟨f0, h0, rfl⟩ := Option.map_eq_some_iff.mp got
  rw [h0]
  cases t : f0.target with
  | epoll st => simp [t, OpenTarget.testEpoll] at target
  | _ => simp [OpenTarget.testEpoll]

theorem erase_pipe {files : OpenFileTable} {x id : OpenFileId} {f : OpenFile} {p : PipeId}
    (got : (files.erase x).openFiles.get? id = some f) (target : f.target = .pipe p) :
    id ≠ x ∧ files.openFiles.get? id = some f := by
  have g := mapEpolls_pipe got target
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at g ⊢
  split at g
  · simp at g
  · rename_i ne
    refine ⟨fun eq => ne ?_, g⟩
    subst eq
    exact Std.ReflCmp.compare_self

theorem released_pipe {k : KernelData} (h : VM.NoKvm k) {x id : OpenFileId} {g : OpenFile} {q : PipeId}
    (got : (VM.releasedFileResources k x).openFiles.openFiles.get? id = some g)
    (target : g.target = .pipe q) : (k.openFiles.erase x).openFiles.get? id = some g := by
  simp only [VM.releasedFileResources, VM.releaseDriver_noKvm h x, KernelData.dropUnopenedPipes,
    KernelData.notifyPipeReaders, KernelData.notifyPipeWriters] at got
  repeat' split at got
  all_goals first
    | exact got
    | exact mapEpolls_pipe (mapEpolls_pipe got target) target

theorem pipeHasWriter_false {k : KernelData} {p : PipeId} (none_ : ∀ id, ¬ WriterOn k p id) :
    k.pipeHasWriter p = false := by
  unfold KernelData.pipeHasWriter
  rw [List.any_eq_false]
  rintro ⟨id, f⟩ mem
  have got : k.openFiles.openFiles.get? id = some f := by
    rw [Std.TreeMap.get?_eq_getElem?]; exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  cases t : f.target with
  | pipe q =>
    simp only [t, OpenTarget.testPipe, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and]
    rintro rfl w
    exact none_ id ⟨f, got, t, w⟩
  | _ => simp [t, OpenTarget.testPipe]

/-- Releasing the only writer of a pipe, when nothing else holds it, leaves the pipe with none. -/
theorem release_last {k k' : KernelData} {ev : List Event} {x : OpenFileId} {f : OpenFile} {p : PipeId}
    (noKvm : VM.NoKvm k) (got : k.openFiles.openFiles.get? x = some f) (target : f.target = .pipe p)
    (held : k.openFileHeld x = false) (one : ∀ b, WriterOn k p b → b = x)
    (rel : k.releaseOpenFileCheckedE x = .ok (k', ev)) : k'.pipeHasWriter p = false := by
  have eq : k' = VM.releasedFileResources k x := by
    obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok rel
    -- lean-x86: the release matches on the row as `[x]?`.
    have row : k.openFiles.openFiles[x]? = some f := by
      rw [← Std.TreeMap.get?_eq_getElem?]; exact got
    rw [KernelData.releaseOpenFile_eq]
    simp [held, row, target, OpenTarget.testSocket]
  subst eq
  apply pipeHasWriter_false
  rintro id ⟨g, got', tg, w⟩
  obtain ⟨ne, old⟩ := erase_pipe (released_pipe noKvm got' tg) tg
  exact ne (one id ⟨g, old, tg, w⟩)

/-! ## Nothing else holds the closed writer -/

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- After erasing the writer's only slot, with PID 1 the only task and in its syscall, nothing
holds the writer. -/
theorem closed_not_held {s : KernelState} {p : PipeId} {task : Task} {entry : SyscallEntry}
    {tb : FileTableId} {fd : Nat} {x : OpenFileId} {f : OpenFile}
    (sole : SoleWriter s.external p) (only : VM.OnlyTask s pid1)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (at_ : SlotOf s.external x tb fd) (got : s.external.openFiles.openFiles.get? x = some f)
    (target : f.target = .pipe p) (writable : f.Writable) :
    (s.external.modifyFileTable tb (·.erase fd)).openFileHeld x = false := by
  have wr : WriterOn s.external p x := ⟨f, got, target, writable⟩
  have got' : (s.external.modifyFileTable tb (·.erase fd)).openFiles.openFiles.get? x = some f := got
  rw [VM.openFileHeld_pipe got' target]
  unfold KernelData.openFileHeldByDescriptorOrWait
  rw [Bool.or_eq_false_iff]
  constructor
  · rw [List.any_eq_false]
    rintro ⟨tb', tbl⟩ mem
    have tab : (s.external.modifyFileTable tb (·.erase fd)).fileTable? tb' = some tbl := by
      rw [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
      exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    simp only [Bool.not_eq_true, List.any_eq_false, beq_iff_eq]
    rintro ⟨n, e⟩ mem' named
    have slot : tbl.descriptors.get? n = some e := by
      rw [Std.TreeMap.get?_eq_getElem?]; exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem'
    rw [fileTable?_modifyFileTable] at tab
    by_cases same : tb' = tb
    · subst same
      rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at tab
      obtain ⟨old, oldAt, rfl⟩ := Option.map_eq_some_iff.mp tab
      by_cases hn : n = fd
      · subst hn
        simp [FileTable.erase, Std.TreeMap.get?_eq_getElem?] at slot
      · have erased : (old.erase fd).descriptors.get? n = old.descriptors.get? n := by
          simp only [FileTable.erase, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun eq => hn (Std.LawfulEqCmp.eq_of_compare eq).symm))]
        rw [erased] at slot
        have there : SlotOf s.external x tb' n := ⟨old, e, oldAt, slot, named⟩
        exact hn (sole.slot x wr tb' fd tb' n at_ there).2.symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false same)] at tab
      have there : SlotOf s.external x tb' n := ⟨tbl, e, tab, slot, named⟩
      exact same (sole.slot x wr tb fd tb' n at_ there).1.symm
  · rw [List.any_eq_false]
    rintro ⟨tid, t⟩ mem
    have row : s.external.task? tid = some t := by
      have := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
      simpa [KernelData.task?, KernelData.modifyFileTable] using this
    obtain rfl := only tid t row
    obtain rfl := Option.some.inj (row.symm.trans found)
    simp [Task.heldWait, phase]

/-! ## The close reply -/

/-- **`CloseLast`**: closing the sole writer of a pipe leaves it with none. -/
theorem closeLast : CloseLast := by
  intro h s w u es answers input fd0 inv mi pend sole step
  obtain ⟨c, hpend, hnr, ha1, hrip, hrbx, hrsp⟩ := pend.call
  obtain ⟨wrFile, wrAt, wrTarget, wrWritable⟩ := pend.wrExist
  have oldTask : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have curTask : s.external.currentTask? = some c.task := by
    simp [KernelData.currentTask?, c.selected, oldTask]
  have hfdParts : ∃ table entry, s.external.fileTable? c.task.fileTable = some table ∧
      s.external.currentFileTable? = some table ∧
      table.descriptors.get? fd0 = some entry ∧
      s.external.openFiles.openFiles.get? entry.openFileId = some wrFile := by
    unfold descriptorFile? at wrAt
    simp only [oldTask, Option.bind_eq_bind, Option.bind_some] at wrAt
    cases htbl : s.external.fileTable? c.task.fileTable with
    | none => rw [htbl] at wrAt; cases wrAt
    | some tbl =>
      rw [htbl] at wrAt; simp only [Option.bind_some] at wrAt
      cases hent : tbl.descriptors.get? fd0 with
      | none => rw [hent] at wrAt; cases wrAt
      | some ent =>
        rw [hent] at wrAt
        exact ⟨tbl, ent, rfl, by simp [KernelData.currentFileTable?, curTask, htbl], hent, wrAt⟩
  obtain ⟨table, entry, ownTbl, curTbl, entAt, ofAt⟩ := hfdParts
  have notHeld := closed_not_held sole pend.only oldTask (Cleanup.phase_of_pending c)
    ⟨table, entry, ownTbl, entAt, rfl⟩ ofAt wrTarget wrWritable
  have one : ∀ b, WriterOn s.external input b → b = entry.openFileId :=
    fun b wb => sole.one b _ wb ⟨wrFile, ofAt, wrTarget, wrWritable⟩
  have allow := inv.endpoint.pid1Process.seccomp c
  have step' := step
  simp only [Engine.step, c.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, hpend, Engine.replySyscall, allow, hnr] at step'
  cases hexec : Syscalls.execute s.external 3 (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) with
  | error err => rw [hexec] at step'; cases err <;> contradiction
  | ok r =>
    rw [hexec] at step'
    have hcat : Syscalls.catalog.lookup 3 =
        some (Syscalls.Handler.returning fun raw => Files.Close.execute (Files.Close.Arguments.decode raw)) := rfl
    unfold Syscalls.execute at hexec
    rw [hcat] at hexec
    dsimp only [Syscalls.Handler.returning] at hexec
    have hfdNat : ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = fd0 := by
      rw [ha1]; have := pend.fd0Lt; simp [BitVec.toNat_ofNat]; omega
    let ctx0 : Context := { kernel := s.external, answers := answers, events := [], failedGrowths := none, cpu := Engine.cpuInfo P }
    let closed := s.external.modifyFileTable c.task.fileTable (·.erase fd0)
    have hcloseRun : ∀ v mid,
        (Files.Close.execute (Files.Close.Arguments.decode (Engine.syscallArguments c.entry.context))).run ctx0 = .ok (v, mid) →
        v = 0 ∧ mid.events = [] ∧
        mid.kernel.current = s.external.current ∧ mid.kernel.tasks = s.external.tasks ∧
        VM.NoKvm mid.kernel ∧ closed.releaseOpenFileCheckedE entry.openFileId = .ok (mid.kernel, []) := by
      intro v mid hrun
      rw [Files.Close.execute_eq] at hrun
      unfold Files.Close.executeE Files.Close.Arguments.decode at hrun
      have hdc : (descriptorContext? ctx0.kernel table fd0).run ctx0 =
          .ok (some ⟨fd0, entry, wrFile, entAt, ofAt⟩, ctx0) := by
        simpa [Pure.pure, Except.pure] using VM.descriptorContext_run s.external table fd0 entry wrFile ctx0 entAt ofAt
      have curTbl0 : ctx0.kernel.currentFileTable? = some table := curTbl
      have curTask0 : ctx0.kernel.currentTask? = some c.task := curTask
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, getFileTable, getCurrentTask,
        pure_bind, prep% except_bind_ok, curTbl0, curTask0, hfdNat, hdc] at hrun
      split at hrun
      · cases hrun
      · obtain ⟨ch, c1, hch, hrun⟩ := (prep% sysM_bind_ok_prep) hrun
        have hc1 : c1.kernel = s.external ∧ c1.events = [] := by
          unfold Files.Close.Choice.read at hch
          obtain ⟨a, ca, ha, hch⟩ := (prep% sysM_bind_ok_prep) hch
          cases a <;> try (cases hch)
          rename_i n
          cases n with
          | zero => cases hch; exact ⟨((prep% readAnswer_ok_prep) ha).1, ((prep% readAnswer_ok_prep) ha).2.1⟩
          | succ _ => cases hch
        cases ch
        unfold Files.Close.effectE at hrun
        simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift] at hrun
        have hrel : ∀ k' ev', closed.releaseOpenFileCheckedE entry.openFileId = .ok (k', ev') →
            ev' = [] ∧ k'.current = s.external.current ∧ k'.tasks = s.external.tasks ∧ VM.NoKvm k' := by
          intro k' ev' hr
          have hnoCl : VM.NoKvm closed := ⟨inv.endpoint.noKvm.files, inv.endpoint.noKvm.vms⟩
          have kept := KernelData.releaseOpenFileCheckedE_kept hnoCl hr
          obtain ⟨-, rfl, rfl⟩ := KernelData.releaseOpenFileCheckedE_ok hr
          refine ⟨KernelData.releaseOutputs_of_sockets ?_, kept.current, kept.tasks, kept.noKvm⟩
          have hofCl : closed.openFiles.openFiles.get? entry.openFileId = some wrFile := ofAt
          rw [KernelData.releaseOpenFile_eq]
          split
          · rfl
          · simp only [hofCl, Option.map_some, wrTarget, OpenTarget.testSocket]
            exact KernelData.releasedFileResources_sockets _ _
        cases hrc : closed.releaseOpenFileCheckedE entry.openFileId with
        | error e => rw [hrc] at hrun; cases hrun
        | ok pair =>
          obtain ⟨k', ev'⟩ := pair
          rw [hrc] at hrun
          obtain ⟨hev', hc1', ht1', hno'⟩ := hrel k' ev' hrc
          subst hev'
          simp only [applyEffect, StateT.run_bind, StateT.run_modify, setKernel, StateT.run_pure,
            pure_bind] at hrun
          cases hrun
          exact ⟨rfl, by simp [hc1.2], hc1', ht1', hno', rfl⟩
    cases hrun : (Files.Close.execute (Files.Close.Arguments.decode (Engine.syscallArguments c.entry.context))).run ctx0 with
    | error e =>
      exact ((prep% runOutcome_err) ((prep% withDriverRelease_err) ((prep% map_outcome_err) hrun)) hexec).elim
    | ok pair =>
      obtain ⟨v, mid⟩ := pair
      obtain ⟨rfl, hev, hcur, htasks, hno, released⟩ := hcloseRun v mid hrun
      have hcurMid : mid.kernel.current = some pid1 := hcur.trans c.selected
      have htaskMid : mid.kernel.task? pid1 = some c.task := by simpa only [KernelData.task?, htasks] using oldTask
      have hrun2 : (Syscalls.withDriverReleaseOnReturn (Outcome.returns <$>
          Files.Close.execute (Files.Close.Arguments.decode (Engine.syscallArguments c.entry.context)))).run ctx0 =
          .ok (.returns 0, mid) :=
        (prep% withDriverRelease_noop_returns) ((prep% map_outcome_returns) hrun) hno.allKvmReferenced
          ⟨c.task, by simp [KernelData.currentTask?, hcurMid, htaskMid]⟩
      have hrEq : r = ⟨.returns 0, mid.kernel, mid.events⟩ := (prep% runOutcome_returns) hrun2 hexec
      subst r
      dsimp only at step'
      rw [hev] at step'
      obtain ⟨uEq, -⟩ := (prep% completeSyscall_return_prep) inv mi hcurMid htaskMid step'
      have uExt : u.external = mid.kernel.setTask pid1 {c.task with phase := .user} := by rw [uEq]; rfl
      rw [uExt]
      change KernelData.pipeHasWriter mid.kernel input = false
      have noKvm : VM.NoKvm closed := ⟨inv.endpoint.noKvm.files, inv.endpoint.noKvm.vms⟩
      exact release_last noKvm ofAt wrTarget notHeld one released

end ProvableZdr.Gate.Proof.Sub.HandlerWalks

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CryptoBridge CallSetup Census Census.Prov
open Pid1OpenSites.Launch

/-- **`PrepareLastWriter`** from the `pipe2` and `write` kernel steps. -/
theorem prepareLastWriter_of_steps (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) (fresh : PrepareHeaderFresh) (alloc : PipeAllocSole)
    (write : WriteKept) : PrepareLastWriter :=
  prepareLastWriter_of source starting fresh alloc write closeLast

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
