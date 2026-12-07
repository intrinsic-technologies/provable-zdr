import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloGroupLive

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

theorem SoloGroupLive.quiet {tid k u} (old : SoloGroupLive tid k) (q : Quiet k u) : SoloGroupLive tid u :=
  old.ofRows q.tasks q.processes

theorem SoloGroupLive.changeTask {tid} (f : Task → Task) (phase : ∀ t, (f t).phase = t.phase) :
    Files.WriteActions.KernelKeeps (SoloGroupLive tid) (modifyCurrentTask f) := by
  intro ctx last v h actual
  obtain ⟨id,t,_,row,updated⟩ := run_modifyCurrentTask actual
  rw [updated]
  exact h.setLiveIf row _ (fun live => by simpa only [Task.exitWork,phase] using live)

theorem SoloGroupLive.block {tid} (w : Wait) :
    Files.WriteActions.KernelKeeps (SoloGroupLive tid) (Syscalls.block w) := by
  intro c last out held ran
  obtain ⟨_,id,t,e,_,row,phase,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact held.setLive row _ (by simp [Task.exitWork,phase])

abbrev SoloRawG (tid : Tid) (k : KernelData) := SoloRaw tid k ∧ SoloGroupLive tid k

namespace SoloRawG

theorem quiet {tid k u} (h : SoloRawG tid k) (q : Quiet k u) : SoloRawG tid u := ⟨h.1.quiet q,h.2.quiet q⟩

theorem memory {tid k u} (h : SoloRawG tid k) (m : Procs.MemoryFrame k u) : SoloRawG tid u :=
  ⟨h.1.memory m,h.2.memory m⟩

theorem changeTask {tid} (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (phase : ∀ t, (f t).phase = t.phase)
    (table : ∀ t, (f t).fileTable = t.fileTable) :
    Files.WriteActions.KernelKeeps (SoloRawG tid) (modifyCurrentTask f) :=
  fun h ran => ⟨SoloRaw.changeTask f proc phase table h.1 ran,SoloGroupLive.changeTask f phase h.2 ran⟩

theorem returning {tid k nr raw answers cpu result} {body : RawArguments → SysM (BitVec 64)}
    (h : SoloRawG tid k) (which : catalog.lookup nr = some (Handler.returning body))
    (keep : Files.WriteActions.KernelKeeps (SoloRawG tid) (body raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    SoloRawG tid result.kernel ∧ ∃ v, result.outcome = .returns v := by
  apply Walk.dispatch_rel (R := SoloRawG tid) (post := fun out => ∃ v, out = .returns v) which _ SoloRawG.quiet ran
  intro last out hit
  unfold Handler.returning at hit
  rw [StateT.run_map] at hit
  cases inner : (body raw).run {kernel := k, answers, cpu} with
  | error err => rw [inner] at hit; cases hit
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [inner] at hit
    cases hit
    exact ⟨keep h inner,v,rfl⟩

end SoloRawG

set_option maxHeartbeats 800000 in
/-- Memory, offset and clear-child-TID calls preserve the group-exit invariant. -/
theorem soloBasicReplyG {tid k nr raw ans cpu r} (h : SoloRawG tid k)
    (number : nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) :
    SoloRawG tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  rcases number with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.returning (body := fun a => LinuxUser.Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Procs.Seek.body_preserves (fun h hit _ => SoloRawG.quiet h (Quiet.openFiles _ _ (FilesKept.insert hit rfl (.refl _)))) _) ran
  · exact h.returning (body := fun a => Memory.Mmap.execute (.decode a)) rfl
      (Procs.MmapCall.body_preserves SoloRawG.memory (fun h file => SoloRawG.quiet h (Handlers.syncFile _ file)) _) ran
  · exact h.returning (body := fun a => Memory.Mprotect.execute (.decode a)) rfl
      (Procs.protect_body_preserves SoloRawG.memory _) ran
  · exact h.returning (body := fun a => Memory.Munmap.execute (.decode a)) rfl
      (Procs.unmap_body_preserves SoloRawG.memory _) ran
  · exact h.returning (body := fun a => Memory.Brk.execute (.decode a)) rfl
      (Procs.break_body_preserves SoloRawG.memory _) ran
  · exact h.returning (body := fun a => SetTidAddress.execute a.arg1) rfl
      (Procs.tid_address_preserves _ (SoloRawG.changeTask (fun t => {t with clearChildTid := raw.arg1})
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) ran

section Open
open LinuxUser.Syscalls.Files

private theorem installG {tid k} (h : SoloGroupLive tid k) (tab fd) (f : OpenFile) (closeOnExec) :
    SoloGroupLive tid (k.installOpenFile tab fd f closeOnExec) := h.ofRows rfl rfl

private theorem openedGroupLive {tid k rs req} (h : SoloGroupLive tid k) (choice : Open.Choice k rs req) :
    SoloGroupLive tid (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨eq,kind⟩ := Opens.opened_source got
    subst next
    refine installG ?_ _ _ _ _
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split
    · exact h.quiet (Opens.Quiet.truncate ..)
    · exact h
  | created =>
    refine installG ?_ _ _ _ _
    exact h.quiet Quiet.same
  | failed err why =>
    cases why <;> first | exact h | exact h.quiet Quiet.same | skip
    rename_i state
    cases state <;> first | exact h | exact h.quiet (Opens.Quiet.truncateContents ..)

set_option maxHeartbeats 600000 in
theorem soloOpenG {tid k raw ans cpu r} (h : SoloRawG tid k)
    (ran : Syscalls.execute k 2 raw ans cpu = .ok r) : SoloRawG tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  obtain ⟨raw',_⟩ := soloOpen h.1 ran
  apply h.returning (body := fun a => growingStacks (Open.execute (.decode a))) rfl _ ran
  intro c l v base inner
  refine ⟨?_,?_⟩
  · exact (Installs.retry_fields (P := SoloRaw tid) (Q := SoloRaw tid) (fun _ _ _ _ _ _ h => h.quiet (Quiet.grow ..))
      (fun held body => by
        obtain ⟨rs,choice,_,eq,_⟩ := ProvableZdr.Gate.Proof.Files.open_run_effect body
        exact eq ▸ (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloOpen
          ProvableZdr.Gate.Proof.Extra.EngineReplay.opened) held choice) base.1 inner)
  · exact Installs.retry_fields (P := (SoloGroupLive tid)) (Q := (SoloGroupLive tid)) (fun _ _ _ _ _ _ h => h.quiet (Quiet.grow ..))
      (fun held body => by
        obtain ⟨rs,choice,_,eq,_⟩ := ProvableZdr.Gate.Proof.Files.open_run_effect body
        exact eq ▸ openedGroupLive held choice) base.2 inner

end Open

section Close
open LinuxUser.Syscalls.Files

/-- The close walk, for the group-exit invariant. The selected slot names a nonsocket
description, so the release sweep is quiet. -/
theorem soloCloseBodyG {tid} (args : Close.Arguments) :
    Files.WriteActions.KernelKeeps (SoloRawG tid) (Close.execute args) := by
  intro ctx last val h actual
  refine ⟨soloCloseBody _ h.1 actual,?_⟩
  rw [Close.execute_eq] at actual; unfold Close.executeE at actual
  have rest := Transfers.run_get_bind actual
  dsimp only at rest
  obtain ⟨tab,c1,tableRan,afterTable⟩ := run_bind_ok rest
  obtain ⟨e1,tableAt⟩ := Transfers.run_getFileTable tableRan
  subst c1
  obtain ⟨fd,c2,look,afterFd⟩ := run_bind_ok afterTable
  have kept := Walk.Reads.descriptor _ _ _ look
  cases fd with
  | none => cases afterFd; exact kept ▸ h.2
  | some d =>
    obtain ⟨t,c3,taskRan,afterCaller⟩ := run_bind_ok afterFd
    obtain ⟨e3,caller⟩ := run_getCurrentTask taskRan
    subst c3
    rw [kept] at caller
    have sel := caller
    unfold KernelData.currentTask? at sel
    obtain ⟨id,current,row⟩ := Option.bind_eq_some_iff.mp sel
    obtain rfl := (h.1.1.1.owner _ _ row).1
    simp only [KernelData.currentFileTable?,caller,Option.bind_some] at tableAt
    have kind := h.1.2 row tableAt d.descriptorPresent d.openFilePresent
    split at afterCaller <;> try contradiction
    obtain ⟨choice,c4,_,tail⟩ := run_bind_ok afterCaller
    cases choice
    cases effect : Close.effectE ctx.kernel t d .complete with
    | error err =>
      simp [liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,StateT.run,Except.bind,effect] at tail
    | ok pair =>
      obtain ⟨eff,events⟩ := pair
      obtain ⟨next,rfl,release⟩ := (privconst% ProvableZdr.Gate.Proof.Files.SocketClose
        ProvableZdr.Gate.Proof.Files.close_effect_release) effect
      have base : SoloGroupLive _ (ctx.kernel.modifyFileTable t.fileTable (·.erase d.descriptor)) := h.2.ofRows rfl rfl
      have plain : ∀ f, (ctx.kernel.modifyFileTable t.fileTable (·.erase d.descriptor)).openFiles.openFiles.get?
          d.entry.openFileId = some f → ∀ n, f.target ≠ .socket n := by
        intro f hit n
        cases Option.some.inj (d.openFilePresent.symm.trans hit)
        exact kind n
      have finish := base.quiet (Resume.releasePlain plain release)
      simp [liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,StateT.run,Except.bind,effect,
        applyEffect,setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,Except.pure] at tail
      obtain ⟨_,rfl⟩ := tail
      exact finish

theorem soloCloseG {tid k raw ans cpu r} (h : SoloRawG tid k)
    (ran : Syscalls.execute k 3 raw ans cpu = .ok r) : SoloRawG tid r.kernel ∧ ∃ v, r.outcome = .returns v :=
  h.returning (body := fun a => Close.execute (.decode a)) rfl (soloCloseBodyG _) ran

end Close

set_option maxHeartbeats 600000 in
/-- An ioctl on a regular file or pipe leaves the kernel unchanged. -/
theorem soloIoctlG {tid k raw ans cpu r} (h : SoloRawG tid k) (files : SoloFileRows tid k) (cur : k.current = some tid)
    (ran : Syscalls.execute k 16 raw ans cpu = .ok r) : SoloRawG tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  apply Walk.dispatch_rel (handler := fun raw => growingStacks (Ioctl.execute (.decode raw)))
    (R := SoloRawG tid) (post := fun out => ∃ v, out = .returns v) rfl _ SoloRawG.quiet ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun out u => SoloRawG tid u ∧ ∃ v, out = .returns v) _ body
  intro c final value growth inner
  have base := h.quiet growth.quiet
  obtain ⟨same,result⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloControl
    ProvableZdr.Gate.Proof.Extra.EngineReplay.soloIoctlBody) _ (growth.quiet.current.trans cur) (files.quiet growth.quiet) inner
  exact ⟨same ▸ base,result⟩

set_option maxHeartbeats 800000 in
/-- ARCH_SET_FS changes only the saved user entry. -/
theorem soloArchG {tid k raw ans cpu r} (h : SoloRawG tid k) (call : KernelData.PendingSyscall k tid)
    (option : raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (ran : Syscalls.execute k 158 raw ans cpu = .ok r) : SoloRawG tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  apply Walk.dispatch_rel
    (handler := Handler.returning fun a => growingStacks (ArchPrctl.execute (a.arg1.setWidth 32) a.arg2))
    (R := SoloRawG tid) (post := fun out => ∃ v, out = .returns v) rfl _ SoloRawG.quiet ran
  intro last out body
  unfold Handler.returning at body
  rw [StateT.run_map] at body
  dsimp only at body
  rw [option] at body
  by_cases bound : raw.arg2.toNat < Memory.Range.taskSize
  · have exactRun := VM.archPrctl_setFS_run (cpu := cpu) (growths := some []) k tid call.task call.entry raw.arg2 ans cur row phase bound
    rw [VM.growingStacks_run_ok _ _ _ _ exactRun] at body
    cases body
    exact ⟨⟨h.1.setTask row _ rfl trivial rfl,h.2.setLive row _ (by simp [Task.exitWork,phase])⟩,_,rfl⟩
  · have scalar : (ArchPrctl.execute ArchPrctl.ARCH_SET_FS raw.arg2).run
        ⟨k,ans,[],some [],cpu⟩ = .ok (Errno.EPERM.result,⟨k,ans,[],some [],cpu⟩) := by
      simp [ArchPrctl.execute,ArchPrctl.ARCH_SET_FS,ArchPrctl.ARCH_GET_CPUID,ArchPrctl.ARCH_SET_CPUID,
        ArchPrctl.ARCH_GET_XCOMP_SUPP,ArchPrctl.ARCH_GET_XCOMP_PERM,ArchPrctl.ARCH_GET_XCOMP_GUEST_PERM,
        ArchPrctl.ARCH_REQ_XCOMP_PERM,ArchPrctl.ARCH_REQ_XCOMP_GUEST_PERM,Nat.le_of_not_gt bound]
      <;> rfl
    rw [VM.growingStacks_run_ok _ _ _ _ scalar] at body
    cases body
    exact ⟨h,_,rfl⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
