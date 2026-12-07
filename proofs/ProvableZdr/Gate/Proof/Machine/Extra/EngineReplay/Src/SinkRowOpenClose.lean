import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkRowCalls
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkWalk
import ProvableZdr.Gate.Contracts.Sink.Close

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFrame
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk

variable {tid : Tid} {sink : PipeId} {row : LinuxUser.Pipe} {k : KernelData}

private theorem install (h : Held tid sink row k) (tab fd f flag) :
    Held tid sink row (k.installOpenFile tab fd f flag) := by
  rcases h.reader with ⟨id,rd,found,pipe,read⟩ | outside
  · have old : id ≠ k.freshOpenFile := by
      rintro rfl
      rw [VM.freshOpenFile_get?] at found
      contradiction
    exact ⟨h.queue,.inl ⟨id,rd,by rwa [openFiles_installOpenFile,ite_eq_right old],pipe,read⟩,h.quiet⟩
  · exact ⟨h.queue,.inr outside,h.quiet⟩

private theorem truncateContents (h : Held tid sink row k) (file size) :
    Held tid sink row (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  split
  · exact h
  · apply Held.sync
    exact h.tables rfl rfl rfl

private theorem truncate (h : Held tid sink row k) (file size cred) :
    Held tid sink row (k.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  split
  · exact h
  · exact (truncateContents h file size).tables rfl rfl rfl

private theorem opened {rs req} (h : Held tid sink row k) (choice : Open.Choice k rs req) :
    Held tid sink row (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨rfl,_⟩ := Opens.opened_source got
    apply install
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | exact h | exact truncate h _ _ _
  | created =>
    apply install
    exact h.tables rfl rfl rfl
  | failed err why =>
    cases why <;> first | exact h | exact h.tables rfl rfl rfl | skip
    rename_i state
    cases state <;> first | exact h | exact truncateContents h _ _

theorem openReply {raw ans cpu r} (h : Held tid sink row k)
    (ran : Syscalls.execute k 2 raw ans cpu = .ok r) : Held tid sink row r.kernel ∧ NoRestore r.outcome := by
  apply returning (body := fun a => growingStacks (Open.execute (.decode a))) rfl _ ran
  intro v last hit
  apply KernelFrame.stack_retries (Q := fun _ l => Held tid sink row l) _ hit
  intro c after val grow inner
  obtain ⟨rs,choice,_,eq,_⟩ := ProvableZdr.Gate.Proof.Files.open_run_effect inner
  exact eq ▸ opened (h.grown grow) choice

/-- lean-x86: `dropUnopenedPipes` keeps a pipe that readers outside the model hold. -/
private theorem drop_keeps_outside (s : KernelData) (queue : s.pipe? sink = some row)
    (outside : row.externalReaders ≠ 0) : s.dropUnopenedPipes.pipe? sink = some row := by
  simp only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?] at queue
  simp only [KernelData.pipe?, KernelData.dropUnopenedPipes, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_filter', queue]
  apply Option.filter_some_pos
  simp [outside]

/-- Releasing a pipe or regular-file description touches no pipe before the last filter, so a
row that readers outside the model hold stays (`Held.reader`'s `externalReaders` case). -/
private theorem release_keeps_outside {id file} (h : Held tid sink row k)
    (found : k.openFiles.openFiles.get? id = some file)
    (plain : (∃ p, file.target = .pipe p) ∨ ∃ inode, file.target = .file inode)
    (outside : row.externalReaders ≠ 0) : Held tid sink row (k.releaseOpenFile id) := by
  have c : k.openFiles.openFiles[id]? = some file := found
  have noDriver : (k.releaseDriverFile id).releaseDriverReferences id = k := by
    rcases plain with ⟨_,target⟩ | ⟨_,target⟩ <;>
      simp [KernelData.releaseDriverFile, KernelData.releaseDriverReferences, c, target,
        OpenTarget.testKvmObject, OpenTarget.testEventfd]
  unfold KernelData.releaseOpenFile
  split
  · exact h
  · rcases plain with ⟨_,target⟩ | ⟨_,target⟩
    · simp only [noDriver, found, Option.map_some, target, OpenTarget.testPipe, OpenTarget.testSocket]
      split <;> exact ⟨drop_keeps_outside _ h.queue outside, .inr outside, h.quiet⟩
    · simp only [noDriver, found, Option.map_some, target, OpenTarget.testPipe, OpenTarget.testSocket]
      exact ⟨drop_keeps_outside _ h.queue outside, .inr outside, h.quiet⟩

/-- Releasing a regular file erases its identity and any unused pipes. The extant reader
keeps this pipe out of that last filter. -/
private theorem releaseFile {id file inode} (h : Held tid sink row k)
    (found : k.openFiles.openFiles.get? id = some file) (target : file.target = .file inode) :
    Held tid sink row (k.releaseOpenFile id) := by
  rcases h.reader with ⟨rd,f,reading,pipe,read⟩ | outside
  · have different : id ≠ rd := by
      rintro rfl
      cases Option.some.inj (found.symm.trans reading)
      rw [target] at pipe
      contradiction
    obtain ⟨queue,kept,tasks⟩ :=
      ProvableZdr.Gate.Contracts.Sink.release_file_keeps_reader different found target reading pipe
    exact ⟨queue.trans h.queue,.inl ⟨rd,f,kept,pipe,read⟩,
      fun t got => h.quiet _ (by simpa only [KernelData.task?,tasks] using got)⟩
  · exact release_keeps_outside h found (.inr ⟨_,target⟩) outside

theorem closeReply {raw ans cpu r} (h : Held tid sink row k) (files : Descriptors k sink)
    (fdAllowed : (raw.arg1.setWidth 32).toNat ∈ [0,3,4]) (ran : Syscalls.execute k 3 raw ans cpu = .ok r) :
    Held tid sink row r.kernel ∧ NoRestore r.outcome := by
  apply returning (body := fun a => Close.execute (.decode a)) rfl _ ran
  intro value last hit
  apply Sub.KfFields.SinkWalk.CloseCopy.close_handler_cases _ (R := Held tid sink row) h _ hit
  intro table entry file atTab desc found task effect notes accepted
  obtain ⟨next,rfl,rel⟩ := Close.effectE_ok accepted
  refine ⟨next,rfl,?_⟩
  let base := k.modifyFileTable task.fileTable (·.erase (raw.arg1.setWidth 32).toNat)
  have before : Held tid sink row base := h.tables rfl rfl rfl
  have atFile : base.openFiles.openFiles.get? entry.openFileId = some file := found
  obtain ⟨-,rfl,-⟩ := KernelData.releaseOpenFileCheckedE_ok rel
  obtain ⟨kind,off⟩ := files atTab desc found
  rcases kind with ⟨p,pipe⟩ | ⟨i,target⟩
  · rcases before.reader with ⟨rd,f,reading,target,read⟩ | outside
    · have different : entry.openFileId ≠ rd := by
        rintro rfl
        cases Option.some.inj (atFile.symm.trans reading)
        exact off fdAllowed target
      obtain ⟨queue,kept,tasks⟩ :=
        ProvableZdr.Gate.Contracts.Sink.release_pipe_keeps_reader different atFile pipe reading target
      refine ⟨queue.trans before.queue,.inl ⟨rd,f,kept,target,read⟩,fun t got => before.quiet t ?_⟩
      unfold KernelData.task? at got ⊢
      rw [← tasks]
      exact got
    · exact release_keeps_outside before atFile (.inl ⟨_,pipe⟩) outside
  · exact releaseFile before atFile target

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFrame
