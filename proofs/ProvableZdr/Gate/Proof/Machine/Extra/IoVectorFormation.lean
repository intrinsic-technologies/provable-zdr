import ProvableZdr.Gate.Proof.Machine.Extra.IoObligationRoutes
import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
import ProvableZdr.Gate.Proof.Machine.ChildReadHandler
import ProvableZdr.Gate.Contracts.Reply.PipeWrite

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Contracts.Attempt Walk Transfers

variable {n : HandlerNo} {h} {s : KernelState} {w tid} {c : KernelData.PendingSyscall s.external tid}
    {a b : Context} {t : Task} {wait : Wait}

/-- Neither the measured parent nor the pre-exec child issues vectored I/O. -/
theorem BodyAt.vectorEngine (site : BodyAt n (h := h) (w := w) c a b t wait)
    (vector : n = .readv ∨ n = .writev) : tid ≠ pid1 ∧ childExecutable s tid = some 4 := by
  have number := site.number
  have num : (Engine.syscallNumber c.entry.context).toNat = 19 ∨
      (Engine.syscallNumber c.entry.context).toNat = 20 := by
    rw [number]; rcases vector with rfl | rfl <;> decide
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup c
    obtain ⟨_,_,regs,_,_⟩ := site.machine.pid1Ctx.pending found phase
    have accepted := regs.allowed
    rcases num with eq | eq <;> rw [eq] at accepted <;> revert accepted <;> decide
  refine ⟨child,?_⟩
  apply Classical.byContradiction
  intro gate
  have accepted := (site.machine.childCalls.gate.pending tid child c gate).allowed
  rcases num with eq | eq <;> rw [eq] at accepted <;> revert accepted <;> decide

theorem BodyAt.inputFile (site : BodyAt n (h := h) (w := w) c a b t wait)
    {table} (d : DescriptorContext a.kernel table) (tab : a.kernel.currentFileTable? = some table) :
    descriptorFile? s tid d.descriptor = some d.openFile ∧
    s.external.openFiles.openFiles.get? d.entry.openFileId = some d.openFile := by
  have grown := CopyGrowth.kernel_after_growth site.growth
  have eqTab : a.kernel.currentFileTable? = s.external.currentFileTable? := by
    exact (congrArg KernelData.currentFileTable? grown : _)
  have file : s.external.openFiles.openFiles.get? d.entry.openFileId = some d.openFile := by
    simpa only [congrArg KernelData.openFiles grown] using d.openFilePresent
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup c
  rw [eqTab] at tab
  have tableRow : s.external.fileTable? c.task.fileTable = some table := by
    simpa only [KernelData.currentFileTable?, KernelData.currentTask?,cur,row,Option.bind_some] using tab
  exact ⟨by simp only [descriptorFile?,Option.bind_eq_bind,row,Option.bind_some,tableRow,d.descriptorPresent,file],file⟩

/-- A vectored transfer selects one of the engine's inherited pipe ends or a regular file. -/
theorem BodyAt.vectorTarget (site : BodyAt n (h := h) (w := w) c a b t wait)
    (vector : n = .readv ∨ n = .writev) {table} (d : DescriptorContext a.kernel table)
    (tab : a.kernel.currentFileTable? = some table) :
    (∃ p, d.openFile.target = .pipe p ∧ d.openFile.hasFlag OpenFlags.O_NONBLOCK = false) ∨
      ∃ ino, d.openFile.target = .file ino := by
  obtain ⟨child,image⟩ := site.vectorEngine vector
  have file := site.machine.childFds.engine tid d.descriptor d.openFile child image (site.inputFile d tab).1
  rcases file with (⟨_,status,p,target⟩ | ⟨_,status,p,target⟩) | ⟨_,(target | target),_⟩
  · exact .inl ⟨p,target,by simp only [OpenFile.hasFlag,status]; decide⟩
  · exact .inl ⟨p,target,by simp only [OpenFile.hasFlag,status]; decide⟩
  all_goals exact .inr ⟨_,target⟩

private theorem vectorPipeFacts (site : BodyAt n (h := h) (w := w) c a b t wait)
    (vector : n = .readv ∨ n = .writev) {table} (d : DescriptorContext a.kernel table)
    (tab : a.kernel.currentFileTable? = some table) (flag : d.openFile.hasFlag OpenFlags.O_NONBLOCK = false)
    (refs : wait.references = [d.entry.openFileId])
    (isPipe : ∀ sw, wait ≠ .socket sw) : ParkFacts s tid c.entry b.kernel t wait := by
  obtain ⟨child,image⟩ := site.vectorEngine vector
  obtain ⟨f,row,status,_⟩ := site.descriptions.kept _ _ (site.inputFile d tab).2
  refine ⟨?_,?_,fun scope => (scope.elim child (fun no => no image)).elim⟩
  · intro id mem
    have eq := List.mem_singleton.mp (refs ▸ mem : id ∈ [d.entry.openFileId])
    subst id
    exact ⟨f,row,fun _ _ => by simpa only [OpenFile.hasFlag,status] using flag⟩
  · cases wait <;> first | trivial | exact (isPipe _ rfl).elim

/-- Importing the readv array precedes the pipe's empty/readers check. The
blocking read pass only sets the task phase and installs one of the two read waits. -/
theorem readvFormation (site : BodyAt .readv (h := h) (w := w) c a b t wait) :
    Path 19 wait ∧ ParkFacts s tid c.entry b.kernel t wait := by
  let args := Readv.Arguments.decode (Engine.syscallArguments c.entry.context)
  have run : (Readv.execute args).run a = .ok (.blocked,b) := site.run
  unfold Readv.execute at run
  have tail := Transfers.run_get_bind run
  dsimp only at tail
  obtain ⟨table,sp,d,mid,tab,fd,same,checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access,start,test,method⟩ := run_bind_ok checked
  have kernel := (checkedReadVector _ _ test).trans same
  cases access with
  | error _ => cases method
  | ok access =>
    change (FileOperations.readv d sp args.vector args.count).run start = .ok (.blocked,b) at method
    rcases site.vectorTarget (.inl rfl) d tab with ⟨p,target,flag⟩ | ⟨ino,target⟩
    · simp only [FileOperations.readv,target] at method
      obtain ⟨id,old,e,reason,cur,_,_,shape,update⟩ := ChildFds.pipe_readv_parked _ _ _ _ _ method
      have selected := site.growth.quiet.current.trans (pendingSyscall_lookup c).1
      obtain rfl : tid = id := Option.some.inj (selected.symm.trans (kernel ▸ cur))
      have row := site.row
      rw [update,task?_setTask,ite_eq_left rfl] at row
      cases Option.some.inj row
      cases site.phase
      rcases shape with ⟨addr,count,rfl⟩ | ⟨bs,count,rfl⟩
      · exact ⟨.readvPipeSingle ..,vectorPipeFacts site (.inl rfl) d tab flag rfl (fun _ h => nomatch h)⟩
      · exact ⟨.readvPipeVector ..,vectorPipeFacts site (.inl rfl) d tab flag rfl (fun _ h => nomatch h)⟩
    · simp only [FileOperations.readv,target] at method
      exact (BlockEntry.NeverBlocks.map_returns _ method).elim

/-- Pipe.vector imports the whole array before the writer's packet loop; the
remaining suffix determines which of the two writer records is installed. -/
private theorem pipeWritevResult {a b : Context} {file opened id addr count}
    (run : (Pipe.vector file opened id addr count true).run a = .ok (.blocked,b)) :
    Contracts.Reply.PipeResult file b.kernel .blocked := by
  unfold Pipe.vector at run
  obtain ⟨vec,mid,_,tail⟩ := run_bind_ok run
  cases vec with
  | empty | failed => cases tail
  | imported iter =>
    exact (privconst% ProvableZdr.Gate.Contracts.Reply.PipeWrite ProvableZdr.Gate.Contracts.Reply.write_pass_result)
      file opened id iter.buffers iter.request 0 true mid b .blocked tail

theorem writevFormation (site : BodyAt .writev (h := h) (w := w) c a b t wait) :
    Path 20 wait ∧ ParkFacts s tid c.entry b.kernel t wait := by
  let args := Writev.Arguments.decode (Engine.syscallArguments c.entry.context)
  have run : (Writev.execute args).run a = .ok (.blocked,b) := site.run
  unfold Writev.execute at run
  have tail := Transfers.run_get_bind run
  dsimp only at tail
  obtain ⟨table,sp,d,mid,tab,_,_,checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access,start,_,method⟩ := run_bind_ok checked
  cases access with
  | error _ => cases method
  | ok access =>
    change (FileOperations.writev d sp args.vector args.count access).run start = .ok (.blocked,b) at method
    rcases site.vectorTarget (.inr rfl) d tab with ⟨p,target,flag⟩ | ⟨ino,target⟩
    · unfold FileOperations.writev at method
      split at method <;> try (rename_i eq; rw [target] at eq; contradiction)
      all_goals try contradiction
      cases pipeWritevResult method with
      | blocked sel row phase shape =>
        have cur := site.rows.current.trans (pendingSyscall_lookup c).1
        cases Option.some.inj (cur.symm.trans sel)
        cases Option.some.inj (site.row.symm.trans row)
        cases site.phase.symm.trans phase
        cases shape
        · exact ⟨.writevPipeSingle ..,vectorPipeFacts site (.inr rfl) d tab flag rfl (fun _ h => nomatch h)⟩
        · exact ⟨.writevPipeVector ..,vectorPipeFacts site (.inr rfl) d tab flag rfl (fun _ h => nomatch h)⟩
    · unfold FileOperations.writev at method
      split at method <;> try (rename_i eq; rw [target] at eq; contradiction)
      all_goals try contradiction
      exact (BlockEntry.NeverBlocks.map_returns _ method).elim

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
