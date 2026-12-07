import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Driver
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentIoctl

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay

/-- The release sweep is run only for returning outcomes. -/
theorem dispatchLayout {k nr raw ans cpu r} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run ⟨k,ans,[],none,cpu⟩ = .ok (out,last) →
      out ≠ .exits → KernelLayout last.kernel)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) (active : r.outcome ≠ .exits) : KernelLayout r.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last,wrapped,eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out,mid,one,rest⟩ := run_bind_ok wrapped
  dsimp only at rest
  split at rest
  · obtain ⟨t,c,got,post⟩ := run_bind_ok rest
    obtain ⟨rfl,_⟩ := run_getCurrentTask got
    obtain ⟨⟨⟩,c2,sweep,finish⟩ := run_bind_ok post
    obtain ⟨result,rfl⟩ := Prod.mk.inj (Except.ok.inj finish)
    exact (body one (fun e => active (result.symm.trans e))).release sweep
  · cases rest; exact body one active

theorem seekReply {k raw ans cpu r} (h : KernelLayout k)
    (ran : Syscalls.execute k 8 raw ans cpu = .ok r) : KernelLayout r.kernel := by
  apply returning (f := fun a => Lseek.execute (.decode a)) rfl _ ran
  exact fun body => Procs.Seek.body_preserves (S := KernelLayout) (fun h _ _ => h.of_spaces rfl) _ h body

theorem tidReply {k raw ans cpu r} (h : KernelLayout k)
    (ran : Syscalls.execute k 218 raw ans cpu = .ok r) : KernelLayout r.kernel := by
  apply returning (f := fun a => SetTidAddress.execute a.arg1) rfl _ ran
  intro last v body
  refine Procs.tid_address_preserves (S := KernelLayout) _ ?_ h body
  intro c last v prior set
  obtain ⟨id,t,_,row,eq⟩ := run_modifyCurrentTask set
  exact eq ▸ prior.of_spaces rfl

theorem archReply {tid k raw ans cpu r} (h : KernelLayout k) (call : KernelData.PendingSyscall k tid)
    (option : raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (ran : Syscalls.execute k 158 raw ans cpu = .ok r) : KernelLayout r.kernel := by
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  apply returning (f := fun a => growingStacks (ArchPrctl.execute (a.arg1.setWidth 32) a.arg2)) rfl _ ran
  intro last v body
  rw [option] at body
  by_cases bound : raw.arg2.toNat < Memory.Range.taskSize
  · have exactRun := VM.archPrctl_setFS_run (cpu := cpu) (growths := some []) k tid call.task call.entry raw.arg2 ans cur row phase bound
    rw [VM.growingStacks_run_ok _ _ _ _ exactRun] at body
    cases body
    exact h.of_spaces rfl
  · have scalar : (ArchPrctl.execute ArchPrctl.ARCH_SET_FS raw.arg2).run
        ⟨k,ans,[],some [],cpu⟩ = .ok (Errno.EPERM.result,⟨k,ans,[],some [],cpu⟩) := by
      simp [ArchPrctl.execute,ArchPrctl.ARCH_SET_FS,ArchPrctl.ARCH_GET_CPUID,ArchPrctl.ARCH_SET_CPUID,
        ArchPrctl.ARCH_GET_XCOMP_SUPP,ArchPrctl.ARCH_GET_XCOMP_PERM,ArchPrctl.ARCH_GET_XCOMP_GUEST_PERM,
        ArchPrctl.ARCH_REQ_XCOMP_PERM,ArchPrctl.ARCH_REQ_XCOMP_GUEST_PERM,Nat.le_of_not_gt bound]
      <;> rfl
    rw [VM.growingStacks_run_ok _ _ _ _ scalar] at body
    cases body
    exact h

private theorem closeSpaces {k u : KernelData} {fd f es}
    (opened : k.openFiles.openFiles.get? fd = some f)
    (kind : (∃ p, f.target = .pipe p) ∨ ∃ i, f.target = .file i)
    (release : k.releaseOpenFileCheckedE fd = .ok (u,es)) : memoryTables u = memoryTables k := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok release
  rw [KernelData.releaseOpenFile_eq]
  split
  · rfl
  · rcases kind with ⟨p,target⟩ | ⟨i,target⟩
    all_goals
      simp only [opened,Option.map_some,target,OpenTarget.testSocket]
      simp only [VM.releasedFileResources,KernelData.releaseDriverReferences,KernelData.releaseDriverFile,
        opened,target,OpenTarget.testKvmObject,OpenTarget.testEventfd,OpenTarget.testPipe]
      repeat' first | rfl | split

private theorem closeBody {tid} (args : Close.Arguments) {ctx last : Context} {val}
    (files : SoloFileRows tid ctx.kernel) (current : ctx.kernel.current = some tid) (h : KernelLayout ctx.kernel)
    (actual : (Close.execute args).run ctx = .ok (val,last)) : KernelLayout last.kernel := by
  rw [Close.execute_eq] at actual; unfold Close.executeE at actual
  have rest := Transfers.run_get_bind actual
  dsimp only at rest
  obtain ⟨tab,c1,tableRan,afterTable⟩ := run_bind_ok rest
  obtain ⟨e1,tableAt⟩ := Transfers.run_getFileTable tableRan
  subst c1
  obtain ⟨fd,c2,look,afterFd⟩ := run_bind_ok afterTable
  have kept := Walk.Reads.descriptor _ _ _ look
  cases fd with
  | none => cases afterFd; exact kept ▸ h
  | some d =>
    obtain ⟨t,c3,taskRan,afterCaller⟩ := run_bind_ok afterFd
    obtain ⟨e3,caller⟩ := run_getCurrentTask taskRan
    subst c3
    rw [kept] at caller
    have sel := caller
    unfold KernelData.currentTask? at sel
    obtain ⟨id,selId,row⟩ := Option.bind_eq_some_iff.mp sel
    simp only [KernelData.currentFileTable?,caller,Option.bind_some] at tableAt
    cases Option.some.inj (current.symm.trans selId)
    have kind := files row tableAt d.descriptorPresent d.openFilePresent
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
      let closed := ctx.kernel.modifyFileTable t.fileTable (·.erase d.descriptor)
      have keptOpen : closed.openFiles.openFiles.get? d.entry.openFileId = some d.openFile := d.openFilePresent
      have same : memoryTables next = memoryTables closed := closeSpaces keptOpen kind release
      have finish : KernelLayout next := h.of_spaces same
      simp [liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,StateT.run,Except.bind,effect,
        applyEffect,setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,Except.pure] at tail
      obtain ⟨_,rfl⟩ := tail
      exact finish

theorem closeReply {k tid raw ans cpu r} (h : KernelLayout k) (files : SoloFileRows tid k)
    (cur : k.current = some tid) (ran : Syscalls.execute k 3 raw ans cpu = .ok r) : KernelLayout r.kernel :=
  returning (f := fun a => Close.execute (.decode a)) rfl (closeBody _ files cur h) ran

/-- A pipe or regular-file ioctl has no user-copy path, even when it stops. -/
private theorem ioctlNoGrowth {tid} (args : Ioctl.Arguments) {c : Context} {i a n rem}
    (cur : c.kernel.current = some tid) (files : SoloFileRows tid c.kernel)
    (fail : (Ioctl.execute args).run c = .error (.input (.grewStack i a n rem))) : False := by
  unfold Ioctl.execute at fail
  have fail := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
    ProvableZdr.Gate.Proof.PrefixTransfers.run_get_bind_error) fail
  dsimp only at fail
  rcases KWalk.run_bind_error fail with first | ⟨table,c1,r1,rest⟩
  · unfold getFileTable at first
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at first
    split at first <;> cases first
  obtain ⟨rfl,atTable⟩ := Transfers.run_getFileTable r1
  rcases KWalk.run_bind_error rest with first | ⟨d,c2,r2,rest⟩
  · unfold descriptorContext? at first
    repeat' first | cases first | split at first
  cases d with
  | none => cases rest
  | some d =>
    have kinds := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead
      ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.transferRows) cur files atTable d
    dsimp only at rest
    -- lean-x86: `dsimp` already reduces the descriptor match to `FileOperations.ioctl`.
    try (split at rest <;> try (solve | cases rest))
    unfold FileOperations.ioctl at rest
    rcases kinds with ⟨_,hp⟩ | ⟨_,hp⟩ <;> simp only [hp] at rest <;> split at rest <;> cases rest

theorem ioctlReply {k tid raw ans cpu r} (h : KernelLayout k) (files : SoloFileRows tid k)
    (cur : k.current = some tid) (ran : Syscalls.execute k 16 raw ans cpu = .ok r)
    (active : r.outcome ≠ .exits) : KernelLayout r.kernel := by
  apply dispatchLayout (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran active
  intro last out body _
  apply KernelFrame.stack_retries_with (S := fun v => v = k) (Q := fun _ v => KernelLayout v) rfl _ _ body
  · intro c id start count rem stack same failed _
    exact (ioctlNoGrowth _ (same ▸ cur) (same ▸ files) failed).elim
  · intro c u out same one
    obtain ⟨eq,_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloControl
      ProvableZdr.Gate.Proof.Extra.EngineReplay.soloIoctlBody) _ (same ▸ cur) (same ▸ files) one
    exact (eq.trans same) ▸ h

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
