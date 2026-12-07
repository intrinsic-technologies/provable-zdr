import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkSite
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! N1, `lseek` (8): fd 3 with offset 0 and `SEEK_CUR` or `SEEK_END`. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

expose_eqn LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekBasic as seekBasic_eq
expose_eqn LinuxUser.Syscalls.Files.Lseek LinuxUser.Syscalls.Files.Lseek.seekResult as seekResult_eq

theorem seek_gap (md : FileMetadata) :
    (∃ e, ∀ c : Context, (gapOnDeviceNodeOrDevtmpfsFile "lseek" md).run c = .error e) ∨
      ∀ c : Context, (gapOnDeviceNodeOrDevtmpfsFile "lseek" md).run c = .ok ((),c) := by
  by_cases special : md.kind.specialDevice?.isSome = true
  · left
    exact ⟨_,fun c => by simp [gapOnDeviceNodeOrDevtmpfsFile,deviceNodeGap,special]; rfl⟩
  · by_cases reaches : reachesDevtmpfsFile md = true
    · left
      exact ⟨_,fun c => by simp [gapOnDeviceNodeOrDevtmpfsFile,special,reaches]; rfl⟩
    · right
      intro c
      simp [gapOnDeviceNodeOrDevtmpfsFile,special,reaches]
      rfl

theorem seek_applyEffect (e : LinuxUser.Syscalls.Effect) (c : Context) :
    (applyEffect e).run c = .ok (e.value,{c with kernel := e.kernel}) := rfl

theorem seek_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem seek_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl

/-- The kernel after the engine's seek: unchanged, or with the description's offset moved. -/
def seekMoved (k : KernelData) (id : OpenFileId) (f : OpenFile) : Option Nat → KernelData
  | none => k
  | some offset => k.setOpenFileOffset id f offset

theorem seek_fileContext_some {k : KernelData} {table : FileTable} (d : DescriptorContext k table)
    {inode : FileId} {md : FileMetadata} (target : d.openFile.target = .file inode)
    (known : k.fileSystem.metadata.get? inode = some md) :
    fileContext? k d = some ⟨d,inode,md,target,known⟩ := by
  unfold fileContext?
  split
  · next file h =>
    rw [h] at target
    cases target
    split
    · next md' p => rw [known] at p; cases p; rfl
    · next p => rw [known] at p; cases p
  all_goals next h => rw [h] at target; cases target

theorem seek_fileContext_none {k : KernelData} {table : FileTable} (d : DescriptorContext k table)
    {inode : FileId} (target : d.openFile.target = .file inode)
    (known : k.fileSystem.metadata.get? inode = none) :
    fileContext? k d = none := by
  unfold fileContext?
  split
  · next file h =>
    rw [h] at target
    cases target
    split
    · next md' p => rw [known] at p; cases p
    · rfl
  all_goals rfl

/-- The engine's seek on a regular description, run on two kernels with the same descriptor table,
description and filesystem. The joint run's value and offset move replay on the other kernel, and
neither run consumes an answer. -/
theorem seek_transfer {k₁ k₂ : KernelData} {table : FileTable} {de : DescriptorEntry} {f : OpenFile} {inode : FileId}
    {raw : RawArguments} {answers : List Answer} {cpu : CpuInfo} {x : Outcome} {c : Context}
    (files₁ : k₁.currentFileTable? = some table) (files₂ : k₂.currentFileTable? = some table)
    (slot : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some de)
    (o₁ : k₁.openFiles.openFiles.get? de.openFileId = some f)
    (o₂ : k₂.openFiles.openFiles.get? de.openFileId = some f)
    (target : f.target = .file inode) (fs : k₂.fileSystem = k₁.fileSystem)
    (zero : raw.arg2 = 0)
    (whence : raw.arg3.setWidth 32 = Lseek.Arguments.SEEK_CUR ∨ raw.arg3.setWidth 32 = Lseek.Arguments.SEEK_END)
    (ran : (Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)).run ⟨k₁,answers,[],none,cpu⟩ = .ok (x,c)) :
    ∃ value move, x = .returns value ∧ c = ⟨seekMoved k₁ de.openFileId f move,answers,[],none,cpu⟩ ∧
      (Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)).run ⟨k₂,answers,[],none,cpu⟩ =
        .ok (.returns value,⟨seekMoved k₂ de.openFileId f move,answers,[],none,cpu⟩) := by
  obtain ⟨tgt,off,st⟩ := f
  obtain rfl : tgt = .file inode := target
  have t₁ : getFileTable.run (⟨k₁,answers,[],none,cpu⟩ : Context) = pure (table,⟨k₁,answers,[],none,cpu⟩) := by
    simp [getFileTable,StateT.run_bind,files₁]
  have t₂ : getFileTable.run (⟨k₂,answers,[],none,cpu⟩ : Context) = pure (table,⟨k₂,answers,[],none,cpu⟩) := by
    simp [getFileTable,StateT.run_bind,files₂]
  have l₁ := descriptorContext_run k₁ table _ de _ ⟨k₁,answers,[],none,cpu⟩ slot o₁
  have l₂ := descriptorContext_run k₂ table _ de _ ⟨k₂,answers,[],none,cpu⟩ slot o₂
  simp only [Lseek.execute,Lseek.Arguments.decode,StateT.run_map,StateT.run_bind,StateT.run_get,pure_bind,
    t₁,l₁] at ran
  simp only [Lseek.execute,Lseek.Arguments.decode,StateT.run_map,StateT.run_bind,StateT.run_get,pure_bind,
    t₂,l₂]
  by_cases path : OpenFile.hasFlag ⟨.file inode,off,st⟩ OpenFlags.O_PATH = true
  · simp only [path,↓reduceIte,StateT.run_pure] at ran ⊢
    cases ran
    exact ⟨_,none,rfl,rfl,rfl⟩
  simp only [path,Bool.false_eq_true,↓reduceIte] at ran ⊢
  have hw : ¬ ((raw.arg3.setWidth 32).toNat > Lseek.Arguments.SEEK_HOLE.toNat) := by
    rcases whence with w | w <;> rw [w] <;> decide
  simp only [hw,↓reduceIte,FileOperations.llseekRoute] at ran ⊢
  cases hm : k₁.fileSystem.metadata.get? inode with
  | none =>
    rw [seek_fileContext_none (k := k₁) ⟨_,de,⟨.file inode,off,st⟩,slot,o₁⟩ rfl hm] at ran
    cases ran
  | some md =>
    rw [seek_fileContext_some (k := k₁) ⟨_,de,⟨.file inode,off,st⟩,slot,o₁⟩ rfl hm] at ran
    rw [seek_fileContext_some (k := k₂) ⟨_,de,⟨.file inode,off,st⟩,slot,o₂⟩ rfl (by rw [fs]; exact hm)]
    simp only at ran ⊢
    rcases seek_gap md with ⟨e,err⟩ | okg
    · simp only [StateT.run_bind,err,seek_error_bind] at ran
      cases ran
    simp only [StateT.run_bind,okg,seek_ok_bind] at ran ⊢
    cases hk : md.kind with
    | directory => simp only [hk] at ran; cases ran
    | symbolicLink _ => simp only [hk] at ran; cases ran
    | device _ => simp only [hk] at ran; cases ran
    | regular =>
      simp only [hk] at ran ⊢
      have d1 : (Lseek.Arguments.SEEK_CUR == Lseek.Arguments.SEEK_DATA) = false := by decide
      have d2 : (Lseek.Arguments.SEEK_CUR == Lseek.Arguments.SEEK_HOLE) = false := by decide
      have d3 : (Lseek.Arguments.SEEK_END == Lseek.Arguments.SEEK_DATA) = false := by decide
      have d4 : (Lseek.Arguments.SEEK_END == Lseek.Arguments.SEEK_HOLE) = false := by decide
      have d5 : (Lseek.Arguments.SEEK_END == Lseek.Arguments.SEEK_CUR) = false := by decide
      have d6 : (Lseek.Arguments.SEEK_END == Lseek.Arguments.SEEK_SET) = false := by decide
      have d7 : (Lseek.Arguments.SEEK_CUR == Lseek.Arguments.SEEK_CUR) = true := by decide
      have z : ((0 : BitVec 64) == 0) = true := by decide
      rcases whence with w | w
      · simp only [w,zero,d1,d2,d7,z,Bool.and_self,Bool.false_eq_true,↓reduceIte,seek_applyEffect] at ran ⊢
        cases ran
        exact ⟨_,none,rfl,rfl,rfl⟩
      · simp only [w,zero,d3,d4,d5,d6,Bool.false_and,Bool.false_eq_true,↓reduceIte] at ran ⊢
        simp only [StateT.run_bind,fs] at ran ⊢
        cases hb : md.maxBytes.requireExcept MissingFact.lseekMaxBytes with
        | error fact =>
          simp only [Recorded.require,liftRequire,hb] at ran
          cases ran
        | ok bounds =>
          simp only [Recorded.require,liftRequire,hb,StateT.run_pure,pure_bind] at ran ⊢
          cases hs : (k₁.fileSystem.contents.get? inode).bind FileContents.size? with
          | none => simp only [hs] at ran; cases ran
          | some size =>
            simp only [hs,seekBasic_eq] at ran ⊢
            cases hc : Lseek.checkedOffset bounds.high size (BitVec.toInt (0 : BitVec 64)) with
            | none =>
              simp only [hc,seek_applyEffect] at ran ⊢
              cases ran
              exact ⟨_,none,rfl,rfl,rfl⟩
            | some offset =>
              by_cases hl : bounds.low < offset
              · simp only [hc,hl,↓reduceIte] at ran
                cases ran
              · simp only [hc,hl,↓reduceIte,seekResult_eq,seek_applyEffect] at ran ⊢
                cases ran
                exact ⟨_,some offset,rfl,rfl,rfl⟩

theorem seekMoved_kept (k : KernelData) (id : OpenFileId) (f : OpenFile) (move : Option Nat) :
    (seekMoved k id f move).current = k.current ∧ (seekMoved k id f move).tasks = k.tasks ∧
      (seekMoved k id f move).spaces = k.spaces ∧ (seekMoved k id f move).backing = k.backing ∧
      (seekMoved k id f move).currentTask? = k.currentTask? := by
  cases move <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem seekMoved_noKvm {k : KernelData} (no : NoKvm k) (id : OpenFileId) {f : OpenFile} {inode : FileId}
    (target : f.target = .file inode) (move : Option Nat) : NoKvm (seekMoved k id f move) := by
  cases move with
  | none => exact no
  | some offset => exact LinuxUserProofs.VM.noKvm_setOpenFileOffset no id f offset (fun o => by rw [target]; nofun)

/-- The engine's `lseek` arguments: fd 3, offset 0, and `SEEK_CUR` or `SEEK_END`. -/
theorem seekArgs {entry : SyscallEntry} (rule : ChildEngineEntry entry)
    (nr : (Engine.syscallNumber entry.context).toNat = 8)
    (fd3 : (Engine.syscallArguments entry.context).arg1 = 3) :
    ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = 3 ∧
      (Engine.syscallArguments entry.context).arg2 = 0 ∧
      ((Engine.syscallArguments entry.context).arg3.setWidth 32 = Lseek.Arguments.SEEK_CUR ∨
        (Engine.syscallArguments entry.context).arg3.setWidth 32 = Lseek.Arguments.SEEK_END) := by
  have args := rule.args
  rw [nr] at args
  change (((Engine.syscallArguments entry.context).arg1 == 3 && (Engine.syscallArguments entry.context).arg2 == 0 &&
      ((Engine.syscallArguments entry.context).arg3 == Llama2c.SEEK_CUR ||
        (Engine.syscallArguments entry.context).arg3 == Llama2c.SEEK_END)) ||
      ((Engine.syscallArguments entry.context).arg1 == 0 &&
        (Engine.syscallArguments entry.context).arg3 == Llama2c.SEEK_CUR)) = true at args
  rw [fd3] at args
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at args
  rcases args with ⟨⟨_,zero⟩,mode⟩ | ⟨bad,_⟩
  · refine ⟨by rw [fd3]; decide,zero,?_⟩
    rcases mode with m | m <;> rw [m]
    · exact .inl (by decide)
    · exact .inr (by decide)
  · exact absurd bad (by decide)

theorem networkSeekProof : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 8 := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule nr seek occupied step
    answers next events reply
  have site := networkSite src engine selected row phase quiet step
  have callNr : Engine.syscallNumber entry.context = Lseek.number := BitVec.eq_of_toNat_eq nr
  have number : entry.context.get .rax &&& 0xffffffff = Lseek.number := (maskedSyscallNumber entry).trans callNr
  obtain ⟨fd3,zero,whence⟩ := seekArgs rule nr (seek nr)
  have slot := occupied .seek callNr
  generalize hfd : ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = fd at fd3 slot
  cases tbl : s.external.fileTable? t.fileTable with
  | none => simp [descriptorId,row,tbl] at slot
  | some table =>
    cases atFd : table.descriptors.get? fd with
    | none =>
      rw [Std.TreeMap.get?_eq_getElem?] at atFd
      simp [descriptorId,row,tbl,atFd] at slot
    | some de =>
      have files : s.external.currentFileTable? = some table := by
        simp [KernelData.currentFileTable?,KernelData.currentTask?,selected,row,tbl]
      have notRead : FileDescriptorCall.seek = .read ∨ FileDescriptorCall.seek = .readv → False := by
        rintro (bad | bad) <;> cases bad
      cases opened : s.external.openFiles.openFiles.get? de.openFileId with
      | none =>
        have emptyS : NoContext s.external table fd := fun other found => by
          rw [atFd] at found; cases found; exact opened
        have emptyU : NoContext u.external table fd := fun other found => by
          rw [atFd] at found; cases found; exact site.absent opened
        exact no_descriptor_reply site.before site.after .seek number
          ⟨⟨table,site.files.trans files,by rw [hfd]; exact emptyU⟩,fun bad => (notRead bad).elim⟩
          ⟨⟨table,files,by rw [hfd]; exact emptyS⟩,fun bad => (notRead bad).elim⟩ reply
      | some f =>
        have resolved : descriptorFile? s tid fd = some f := by
          simp only [descriptorFile?,row,tbl,atFd,opened,Option.bind_eq_bind,Option.bind_some]
        obtain ⟨inode,target⟩ : ∃ inode, f.target = .file inode := by
          rcases src.machine.childFds.engine tid fd f engine.1 engine.2 resolved with
            (⟨zero,_⟩ | ⟨one | two,_⟩) | ⟨_,target | target,_⟩
          · rw [fd3] at zero; exact absurd zero (by decide)
          · rw [fd3] at one; exact absurd one (by decide)
          · rw [fd3] at two; exact absurd two (by decide)
          · exact ⟨7,target⟩
          · exact ⟨5,target⟩
        have notEpoll : ∀ st, f.target ≠ .epoll st := fun st => by rw [target]; nofun
        have slotRaw : table.descriptors.get? ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat =
            some de := by rw [hfd]; exact atFd
        have fs : s.external.fileSystem = u.external.fileSystem :=
          (congrArg (fun v : EngineSocketView => v.machine.external.fileSystem) site.view).symm
        let entryU : PendingEntry u tid t entry :=
          ⟨site.after.current,site.after.found,site.after.phase,site.after.filters⟩
        obtain ⟨r,ran,_⟩ := entryU.accepted reply
        rw [number] at ran
        let body : SysM Outcome := Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode (Engine.syscallArguments entry.context))
        have wraps (k : KernelData) : Syscalls.execute k Lseek.number (Engine.syscallArguments entry.context) answers
            (Engine.cpuInfo P) = runOutcome k answers (withDriverReleaseOnReturn body) (Engine.cpuInfo P) := rfl
        rw [wraps] at ran
        cases bodyU : body.run ⟨u.external,answers,[],none,Engine.cpuInfo P⟩ with
        | error stop =>
          rw [runOutcome_release_error _ _ _ stop bodyU] at ran
          contradiction
        | ok pair =>
          obtain ⟨x,c⟩ := pair
          obtain ⟨value,move,rfl,rfl,bodyS⟩ := seek_transfer (site.files.trans files) files slotRaw
            (site.kept opened notEpoll) opened target fs zero whence bodyU
          obtain ⟨curU,tasksU,_,_,taskU⟩ := seekMoved_kept u.external de.openFileId f move
          obtain ⟨curS,tasksS,spacesS,backingS,taskS⟩ := seekMoved_kept s.external de.openFileId f move
          have presentU : (seekMoved u.external de.openFileId f move).currentTask?.isSome = true := by
            rw [taskU]; simp [KernelData.currentTask?,site.after.current,site.after.found]
          have presentS : (seekMoved s.external de.openFileId f move).currentTask?.isSome = true := by
            rw [taskS]; simp [KernelData.currentTask?,site.before.current,site.before.found]
          have atU := runOutcome_release_rest _ _ answers answers body value bodyU
            (seekMoved_noKvm site.after.kvm de.openFileId target move).allKvmReferenced presentU
          have atS := runOutcome_release_rest _ _ answers answers body value bodyS
            (seekMoved_noKvm site.before.kvm de.openFileId target move).allKvmReferenced presentS
          by_cases empty : answers = []
          · rw [ite_eq_left empty] at atU atS
            have normal := accepted_return_normal entryU (by rw [number,wraps]; exact atU) reply
            refine ⟨_,_,engine_reply_returns _ _ _ _ _ _ _ _ _ site.before.current site.before.found
              site.before.phase site.before.filters (by rw [number,wraps]; exact atS) rfl normal
              (curS.trans site.before.current) (by simp only [KernelData.task?,tasksS]; exact site.before.found)
              site.before.phase site.before.quiet site.before.refresh (areasKept_of_memory spacesS backingS)⟩
          · rw [ite_eq_right empty] at atU
            rw [atU] at ran
            contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
