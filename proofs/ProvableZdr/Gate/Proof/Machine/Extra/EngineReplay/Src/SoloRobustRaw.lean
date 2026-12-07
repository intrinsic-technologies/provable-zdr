import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloRobust

/-! `SoloRobust` through the returning raw handlers of the allowed standalone numbers.
These follow `SoloRaw`, `SoloOpen`, `SoloClose` and `SoloControl` walks and carry
`SoloRobust` next to `SoloRaw`. No allowed number writes `robustHead`. -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

namespace SoloRobust

theorem changeTask (f : Task → Task)
    (robust : ∀ t, (f t).robustHead = t.robustHead) (phase : ∀ t, (f t).phase = t.phase) :
    Files.WriteActions.KernelKeeps SoloRobust (modifyCurrentTask f) := by
  intro ctx last v h actual
  obtain ⟨id,t,_,row,updated⟩ := run_modifyCurrentTask actual
  rw [updated]
  exact h.setSame row (f t) (robust t) (phase t)

theorem block (w : Wait) : Files.WriteActions.KernelKeeps SoloRobust (Syscalls.block w) := by
  intro c last out held ran
  obtain ⟨_,id,t,e,_,row,phase,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact held.setLive row _ (held.rows id t row).1 (fun _ => nofun)

end SoloRobust

/-- Copy of `Walk.dispatch_rel` (KernelFrame/Dispatch.lean) whose quiet callback also sees the
pending notification: the driver sweep keeps it. -/
theorem dispatchN {R : KernelData → Prop} {k : KernelData} {nr : BitVec 64}
    {raw answers cpu result} {handler : Handler} {post : Outcome → Prop}
    (which : catalog.lookup nr = some handler)
    (footprint : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      R last.kernel ∧ post out)
    (quiet : ∀ {mid u}, R mid → Quiet mid u → u.notifyingChild = mid.notifyingChild → R u)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    R result.kernel ∧ post result.outcome := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run
      { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨inner, mid, bodyRan, rest⟩ := run_bind_ok eq
    obtain ⟨held, good⟩ := footprint bodyRan
    dsimp only at rest
    split at rest
    · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
      obtain ⟨same, _⟩ := run_getCurrentTask got
      subst same
      obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
      cases tail
      exact ⟨quiet held (Resume.Quiets.driver _ sweep) (SoloNotify.driver sweep), good⟩
    · cases rest
      exact ⟨held, good⟩

/-- The raw-handler facts `SoloRaw`, with the robust-list invariant. -/
abbrev SoloRawR (tid : Tid) (k : KernelData) := SoloRaw tid k ∧ SoloRobust k

namespace SoloRawR

theorem quiet {tid k u} (h : SoloRawR tid k) (q : Quiet k u) (n : u.notifyingChild = k.notifyingChild) :
    SoloRawR tid u := ⟨h.1.quiet q,h.2.quiet q n⟩

theorem memory {tid k u} (h : SoloRawR tid k) (m : Procs.MemoryFrame k u) : SoloRawR tid u :=
  ⟨h.1.memory m,h.2.memory m⟩

theorem changeTask {tid} (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (phase : ∀ t, (f t).phase = t.phase)
    (table : ∀ t, (f t).fileTable = t.fileTable) (robust : ∀ t, (f t).robustHead = t.robustHead) :
    Files.WriteActions.KernelKeeps (SoloRawR tid) (modifyCurrentTask f) :=
  fun h ran => ⟨SoloRaw.changeTask f proc phase table h.1 ran,SoloRobust.changeTask f robust phase h.2 ran⟩

theorem returning {tid k nr raw answers cpu result} {body : RawArguments → SysM (BitVec 64)}
    (h : SoloRawR tid k) (which : catalog.lookup nr = some (Handler.returning body))
    (keep : Files.WriteActions.KernelKeeps (SoloRawR tid) (body raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    SoloRawR tid result.kernel ∧ ∃ v, result.outcome = .returns v := by
  apply dispatchN (R := SoloRawR tid) (post := fun out => ∃ v, out = .returns v) which _ SoloRawR.quiet ran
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

end SoloRawR

set_option maxHeartbeats 800000 in
/-- Memory, offset and clear-child-TID calls keep the robust head. -/
theorem soloBasicReplyR {tid k nr raw ans cpu r} (h : SoloRawR tid k)
    (number : nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) :
    SoloRawR tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  rcases number with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.returning (body := fun a => LinuxUser.Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Procs.Seek.body_preserves (fun h hit _ => SoloRawR.quiet h (Quiet.openFiles _ _ (FilesKept.insert hit rfl (.refl _))) rfl) _) ran
  · exact h.returning (body := fun a => Memory.Mmap.execute (.decode a)) rfl
      (Procs.MmapCall.body_preserves SoloRawR.memory (fun h file => SoloRawR.quiet h (Handlers.syncFile _ file) (SoloNotify.syncFile _ file)) _) ran
  · exact h.returning (body := fun a => Memory.Mprotect.execute (.decode a)) rfl
      (Procs.protect_body_preserves SoloRawR.memory _) ran
  · exact h.returning (body := fun a => Memory.Munmap.execute (.decode a)) rfl
      (Procs.unmap_body_preserves SoloRawR.memory _) ran
  · exact h.returning (body := fun a => Memory.Brk.execute (.decode a)) rfl
      (Procs.break_body_preserves SoloRawR.memory _) ran
  · exact h.returning (body := fun a => SetTidAddress.execute a.arg1) rfl
      (Procs.tid_address_preserves _ (SoloRawR.changeTask (fun t => {t with clearChildTid := raw.arg1})
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) ran

section Open
open LinuxUser.Syscalls.Files

private theorem installR {k} (h : SoloRobust k) (tab fd) (f : OpenFile) (closeOnExec) :
    SoloRobust (k.installOpenFile tab fd f closeOnExec) := h.of_tables

private theorem openedRobust {k rs req} (h : SoloRobust k) (choice : Open.Choice k rs req) :
    SoloRobust (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨eq,kind⟩ := Opens.opened_source got
    subst next
    refine installR ?_ _ _ _ _
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split
    · exact h.quiet (Opens.Quiet.truncate ..) (SoloNotify.truncate ..)
    · exact h
  | created =>
    refine installR ?_ _ _ _ _
    exact h.quiet Quiet.same rfl
  | failed err why =>
    cases why <;> first | exact h | exact h.quiet Quiet.same rfl | skip
    rename_i state
    cases state <;> first | exact h | exact h.quiet (Opens.Quiet.truncateContents ..) (SoloNotify.truncateContents ..)

set_option maxHeartbeats 600000 in
theorem soloOpenR {tid k raw ans cpu r} (h : SoloRawR tid k)
    (ran : Syscalls.execute k 2 raw ans cpu = .ok r) : SoloRawR tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  obtain ⟨raw',_⟩ := soloOpen h.1 ran
  apply h.returning (body := fun a => growingStacks (Open.execute (.decode a))) rfl _ ran
  intro c l v base inner
  refine ⟨?_,?_⟩
  · exact (Installs.retry_fields (P := SoloRaw tid) (Q := SoloRaw tid) (fun _ _ _ _ _ _ h => h.quiet (Quiet.grow ..))
      (fun held body => by
        obtain ⟨rs,choice,_,eq,_⟩ := ProvableZdr.Gate.Proof.Files.open_run_effect body
        exact eq ▸ Src.Copies.opened held choice) base.1 inner)
  · exact Installs.retry_fields (P := SoloRobust) (Q := SoloRobust) (fun _ _ _ _ _ _ h => h.quiet (Quiet.grow ..) (SoloNotify.grow ..))
      (fun held body => by
        obtain ⟨rs,choice,_,eq,_⟩ := ProvableZdr.Gate.Proof.Files.open_run_effect body
        exact eq ▸ openedRobust held choice) base.2 inner

end Open

section Close
open LinuxUser.Syscalls.Files

/-- The close walk, for the robust head. The selected slot names a nonsocket
description, so the release sweep is quiet. -/
theorem soloCloseBodyR {tid} (args : Close.Arguments) :
    Files.WriteActions.KernelKeeps (SoloRawR tid) (Close.execute args) := by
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
      obtain ⟨next,rfl,release⟩ := Src.Copies.close_effect_release effect
      have base : SoloRobust (ctx.kernel.modifyFileTable t.fileTable (·.erase d.descriptor)) := h.2.of_tables
      have plain : ∀ f, (ctx.kernel.modifyFileTable t.fileTable (·.erase d.descriptor)).openFiles.openFiles.get?
          d.entry.openFileId = some f → ∀ n, f.target ≠ .socket n := by
        intro f hit n
        cases Option.some.inj (d.openFilePresent.symm.trans hit)
        exact kind n
      have finish := base.quiet (Resume.releasePlain plain release) (SoloNotify.releasePlain plain release)
      simp [liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,StateT.run,Except.bind,effect,
        applyEffect,setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,Except.pure] at tail
      obtain ⟨_,rfl⟩ := tail
      exact finish

theorem soloCloseR {tid k raw ans cpu r} (h : SoloRawR tid k)
    (ran : Syscalls.execute k 3 raw ans cpu = .ok r) : SoloRawR tid r.kernel ∧ ∃ v, r.outcome = .returns v :=
  h.returning (body := fun a => Close.execute (.decode a)) rfl (soloCloseBodyR _) ran

end Close

set_option maxHeartbeats 600000 in
/-- An ioctl on a regular file or pipe leaves the kernel unchanged. -/
theorem soloIoctlR {tid k raw ans cpu r} (h : SoloRawR tid k) (files : SoloFileRows tid k) (cur : k.current = some tid)
    (ran : Syscalls.execute k 16 raw ans cpu = .ok r) : SoloRawR tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  apply dispatchN (handler := fun raw => growingStacks (Ioctl.execute (.decode raw)))
    (R := SoloRawR tid) (post := fun out => ∃ v, out = .returns v) rfl _ SoloRawR.quiet ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun out u => SoloRawR tid u ∧ ∃ v, out = .returns v) _ body
  intro c final value growth inner
  have base := h.quiet growth.quiet (SoloNotify.grows growth)
  obtain ⟨same,result⟩ := Src.Copies.soloIoctlBody _ (growth.quiet.current.trans cur) (files.quiet growth.quiet) inner
  exact ⟨same ▸ base,result⟩

set_option maxHeartbeats 800000 in
/-- ARCH_SET_FS changes only the saved user entry. -/
theorem soloArchR {tid k raw ans cpu r} (h : SoloRawR tid k) (call : KernelData.PendingSyscall k tid)
    (option : raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (ran : Syscalls.execute k 158 raw ans cpu = .ok r) : SoloRawR tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  apply dispatchN
    (handler := Handler.returning fun a => growingStacks (ArchPrctl.execute (a.arg1.setWidth 32) a.arg2))
    (R := SoloRawR tid) (post := fun out => ∃ v, out = .returns v) rfl _ SoloRawR.quiet ran
  intro last out body
  unfold Handler.returning at body
  rw [StateT.run_map] at body
  dsimp only at body
  rw [option] at body
  by_cases bound : raw.arg2.toNat < Memory.Range.taskSize
  · have exactRun := VM.archPrctl_setFS_run (cpu := cpu) (growths := some []) k tid call.task call.entry raw.arg2 ans cur row phase bound
    rw [VM.growingStacks_run_ok _ _ _ _ exactRun] at body
    cases body
    exact ⟨⟨h.1.setTask row _ rfl trivial rfl,h.2.setLive row _ (h.2.rows _ _ row).1 (fun _ => nofun)⟩,_,rfl⟩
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
