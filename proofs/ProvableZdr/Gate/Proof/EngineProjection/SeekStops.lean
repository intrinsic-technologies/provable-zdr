import ProvableZdr.Gate.Proof.EngineProjection.DescriptorStops
import ProvableZdr.Gate.Proof.Sub.KfFields.FileEndSource
import ProvableZdr.Gate.TraceProofs.RegularSeek

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay LinuxUserProofs.VM

/-- The live child can seek both launch inodes. The tokenizer keeps its boot
extent and the checkpoint keeps its recorded extent through the child's lifetime. -/
theorem engineInode {h s w id entry f n} (inv : Invariant installed h s w)
    (which : id = 7 ∨ id = 5) (opened : s.external.openFiles.openFiles.get? entry = some f)
    (target : f.target = .file id) (eof : fileEndFacts s.external 7 = (false,some n)) :
    ∃ md size pages, s.external.fileSystem.metadata.get? id = some md ∧ md.kind = .regular ∧
      md.fileSystemType = some .tmpfs ∧ md.maxBytes = .known (.exact Llama2c.maxLfsFileSize) ∧
      s.external.fileSystem.contents.get? id = some (.known size pages) := by
  rcases which with rfl | rfl
  · have src := inv.sourceFacts
    cases present : s.external.fileSystem.metadata.get? 7 with
    | none =>
      have bound := src.extra.modelCursor.refs.opened (entry,f)
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr opened)
      simp only [target,src.extra.modelCursor.absent present] at bound
      exact (Nat.lt_irrefl _ bound).elim
    | some md =>
      have flags := src.machine.file7.metadata md present
      have len := congrArg Prod.snd eof
      cases data : s.external.fileSystem.contents.get? 7 with
      | none => simp only [fileEndFacts,data,Option.bind_none,reduceCtorEq] at len
      | some content =>
        cases content with
        | unknown => simp only [fileEndFacts,data,Option.bind_some,reduceCtorEq] at len
        | known size pages => exact ⟨md,size,pages,rfl,flags.regular,flags.tmpfs,flags.maximum,rfl⟩
  · obtain ⟨md,pages,known,_,_⟩ := Files.exec_tokenizer inv.reached (fun e m => (inv.edges e m).files)
    exact ⟨_,_,pages,md,rfl,rfl,rfl,known⟩

/-- An open engine file above stderr resolves to a regular tmpfs inode with a
known length in the current kernel. -/
theorem engineRegularData {h s w tid fd f n} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (high : 3 ≤ fd)
    (visible : descriptorFile? s tid fd = some f) (eof : fileEndFacts s.external 7 = (false,some n)) :
    ∃ (table : FileTable) (file : FileContext s.external table) (size : Nat),
      s.external.currentFileTable? = some table ∧ file.descriptor = fd ∧ file.openFile = f ∧
      file.metadata.kind = .regular ∧ file.metadata.fileSystemType = some .tmpfs ∧
      file.metadata.maxBytes = .known (.exact Llama2c.maxLfsFileSize) ∧
      (∃ pages, s.external.fileSystem.contents.get? file.file = some (.known size pages)) := by
  have kind := inv.sourceFacts.machine.childFds.engine tid fd f image.1 image.2 visible
  obtain ⟨id,which,target⟩ : ∃ id, (id = 7 ∨ id = 5) ∧ f.target = .file id := by
    rcases kind with stdio | ⟨_,target | target,_⟩
    · rcases stdio with ⟨z,_⟩ | ⟨o | o,_⟩ <;> simp_all
    · exact ⟨7,.inl rfl,target⟩
    · exact ⟨5,.inr rfl,target⟩
  obtain ⟨sel,found,_⟩ := pendingSyscall_lookup call
  obtain ⟨table,tbl⟩ := pendingTable inv.sourceFacts image call
  have curr : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,sel,found,tbl]
  simp only [descriptorFile?,found,tbl,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at visible
  obtain ⟨slot,slotAt,opened⟩ := visible
  obtain ⟨md,size,pages,mdAt,regular,tmpfs,maximum,contents⟩ := engineInode inv which opened target eof
  exact ⟨table,⟨⟨fd,slot,f,slotAt,opened⟩,id,md,target,mdAt⟩,size,curr,rfl,rfl,
    regular,tmpfs,maximum,pages,contents⟩

theorem engineRegularFile {h s w tid fd f n} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (high : 3 ≤ fd)
    (visible : descriptorFile? s tid fd = some f) (eof : fileEndFacts s.external 7 = (false,some n)) :
    ∃ (table : FileTable) (file : FileContext s.external table) (size : Nat),
      s.external.currentFileTable? = some table ∧ file.descriptor = fd ∧ file.openFile = f ∧
      file.metadata.kind = .regular ∧ file.metadata.fileSystemType = some .tmpfs ∧
      file.metadata.maxBytes = .known (.exact Llama2c.maxLfsFileSize) ∧
      (s.external.fileSystem.contents.get? file.file).bind FileContents.size? = some size := by
  obtain ⟨table,file,size,curr,slot,description,regular,tmpfs,maximum,pages,content⟩ :=
    engineRegularData inv image call high visible eof
  exact ⟨table,file,size,curr,slot,description,regular,tmpfs,maximum,by rw [content]; rfl⟩

private theorem seekPathPacket {k table} (file : FileContext k table) {raw : RawArguments}
    (files : k.currentFileTable? = some table) (fd : (raw.arg1.setWidth 32).toNat = file.descriptor)
    (path : file.openFile.hasFlag OpenFlags.O_PATH = true) (no : NoKvm k)
    (current : k.currentTask?.isSome = true) (answers : List Answer) :
    Syscalls.execute k Lseek.number raw answers profileCpu =
      if answers = [] then .ok ⟨.returns Errno.EBADF.result,k,[]⟩ else .error (.input .extra) := by
  let ctx : Context := ⟨k,answers,[],none,profileCpu⟩
  let body := Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)
  have tableAt : getFileTable.run ctx = pure (table,ctx) := by
    simp [ctx,getFileTable,StateT.run_bind,files]
  have found : (descriptorContext? ctx.kernel table file.descriptor).run ctx =
      pure (some file.toDescriptorContext,ctx) :=
    descriptorContext_run _ _ _ _ _ _ file.descriptorPresent file.openFilePresent
  have ran : body.run ctx = .ok (.returns Errno.EBADF.result,ctx) := by
    simp only [body,Lseek.execute,Lseek.Arguments.decode,StateT.run_map,StateT.run_bind,StateT.run_get,
      pure_bind,tableAt,fd,found,path,ite_true]
    rfl
  exact runOutcome_release_rest k k answers answers _ _ ran no.allKvmReferenced current

/-- All seek-to-end packets and ordinary current-position queries complete at
the selected engine caller. A surplus answer always rejects. -/
theorem regularSeekSafe {h s w tid answers n} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = Lseek.number)
    (three : (Engine.syscallArguments call.entry.context).arg1 = 3)
    (eof : fileEndFacts s.external 7 = (false,some n))
    (offset : ∀ f, descriptorFile? s tid 3 = some f → f.hasFlag OpenFlags.O_PATH = false →
      (Engine.syscallArguments call.entry.context).arg3 = Llama2c.SEEK_CUR →
      Errno.restartCode? (BitVec.ofNat 64 f.offset) = none) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  have fd : (raw.arg1.setWidth 32).toNat = 3 := by change raw.arg1 = 3 at three; rw [three]; rfl
  cases visible : descriptorFile? s tid 3 with
  | none => exact missingFileSafe inv image call pending .seek number (fd ▸ visible)
  | some f =>
    obtain ⟨table,file,size,files,slot,opened,regular,tmpfs,maximum,len⟩ :=
      engineRegularFile inv image call (by decide : 3 ≤ 3) visible eof
    have site := pendingSite inv image call
    have finish {v k} (ran : Syscalls.execute s.external Lseek.number raw answers profileCpu =
        if answers = [] then .ok ⟨.returns v,k,[]⟩ else .error (.input .extra))
        (ordinary : Errno.restartCode? v = none) (cur : k.current = some tid) (found : k.task? tid = some call.task) :
        Quiet.SafeResult (Engine.step P s (.reply answers)) := by
      rw [pendingResult inv call pending,number]
      change Quiet.SafeResult (match Syscalls.execute s.external Lseek.number raw answers profileCpu with
        | .error err => .ofStop (.syscall Lseek.number.toNat) err
        | .ok r => Engine.completeSyscall P s tid r)
      by_cases empty : answers = []
      · rw [ran,ite_eq_left empty]
        obtain ⟨ref,atRef,task,_⟩ := pendingSyscall?_of cur found site.phase
        apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
          inv.sourceFacts.machine.childCalls.rseq
        exact ⟨ordinary,ref,atRef,task ▸ site.quiet,task ▸ site.refresh⟩
      · rw [ran,ite_eq_right empty]; trivial
    cases path : file.openFile.hasFlag OpenFlags.O_PATH with
    | true =>
      exact finish (seekPathPacket file files (fd.trans slot.symm) path site.kvm
        (by simp [KernelData.currentTask?,site.current,site.found]) answers) rfl site.current site.found
    | false =>
      let atFile : SeekFile s.external raw size Llama2c.maxLfsFileSize :=
        ⟨table,file,files,fd.trans slot.symm,path,regular,tmpfs,maximum,len⟩
      have valid := (inv.sourceFacts.machine.childCalls.engine.pending tid image.1 call image.2).1.args
      rw [number] at valid
      change ((raw.arg1 == 3 && raw.arg2 == 0 && (raw.arg3 == Llama2c.SEEK_CUR ||
        raw.arg3 == Llama2c.SEEK_END)) || (raw.arg1 == 0 && raw.arg3 == Llama2c.SEEK_CUR)) = true at valid
      change raw.arg1 = 3 at three
      have args : raw.arg2 = 0 ∧ (raw.arg3 = Llama2c.SEEK_CUR ∨ raw.arg3 = Llama2c.SEEK_END) := by
        simpa [three] using valid
      have byMode (origin : SeekOrigin) (mode : raw.arg3.setWidth 32 = origin.whence)
          (normal : Errno.restartCode? (origin.value file.openFile.offset size Llama2c.maxLfsFileSize) = none) :
          Quiet.SafeResult (Engine.step P s (.reply answers)) := by
        have kept := (privconst% ProvableZdr.Gate.TraceProofs.RegularSeek ProvableZdr.Gate.FrameProofs.seek_kernel) site atFile origin
        exact finish (seek_execute site atFile origin args.1 mode answers) normal kept.1 kept.2.1
      rcases args.2 with mode | mode
      · apply byMode .current (by rw [mode]; rfl)
        simpa only [SeekOrigin.value,opened] using offset f visible (opened ▸ path) mode
      · exact byMode .fileEnd (by rw [mode]; rfl) (seek_normal .fileEnd (by nofun) (fun _ => by decide))

end ProvableZdr.Gate.Proof.EngineProjectionCases
