import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkWritev

/-! N1 `write` (1) for the network premise: an engine `write` reply accepted after a network step
is accepted before it. As for `writev` (`NetworkWritev.frame`): the engine writes to fd 1 or 2,
which is free, dangling, or the write end of its output pipe (`ChildStdio`), and a network step
changes only the socket table. On a pipe, `write` runs the same write pass as `writev`
(`NetworkWritevRun.tfq_writePass`), so the no-reader `SIGPIPE` path is the one proved there. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkWrite
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM NetworkReadNet NetworkWritevRun

variable {S : SocketTable}

/-! ## The handler on a pipe end -/

/-- `write` on a pipe end after the descriptor lookup. -/
def pipeWriteTail (file : OpenFile) (fid : OpenFileId) (p : PipeId) (buffer count : BitVec 64) : SysM Outcome :=
  if file.Writable then
    if AddressSpace.isUserRange buffer.toNat count.toNat = true then
      LinuxUser.Syscalls.Pipe.write fid file p buffer count
    else pure (.returns Errno.EFAULT.result)
  else pure (.returns Errno.EBADF.result)

theorem checkWrite_pipe_bind {K : KernelData} {table : FileTable} (d : DescriptorContext K table) {p : PipeId}
    (target : d.openFile.target = .pipe p) (space : AddressSpace) (buffer count : BitVec 64)
    (g : Except (BitVec 64) (WriteBuffer d buffer.toNat count.toNat) → SysM Outcome)
    (gErr : ∀ r, g (.error r) = pure (.returns r))
    (gOk : ∀ a, g (.ok a) = FileOperations.write d space buffer count a) :
    checkWrite "write" d buffer.toNat count.toNat >>= g =
      pipeWriteTail d.openFile d.entry.openFileId p buffer count := by
  rcases d with ⟨fd, entry, ⟨tgt, offset, status⟩, slot, opened⟩
  dsimp only at target
  subst target
  unfold checkWrite transferSupport pipeWriteTail
  by_cases w : OpenFile.Writable ⟨.pipe p, offset, status⟩
  · by_cases u : AddressSpace.isUserRange buffer.toNat count.toNat = true
    · simp only [OpenFile.writable?, w, dite_true, u, ite_true, OpenTarget.properties, pure_bind, gOk]
      rfl
    · simp only [OpenFile.writable?, w, dite_true, u, dite_false, ite_true, Bool.false_eq_true, ite_false,
        OpenTarget.properties, pure_bind, gErr]
  · simp only [OpenFile.writable?, w, dite_false, ite_false, pure_bind, gErr]

theorem tfq_pipeWrite (k0 : KernelData) (plain : Plain k0) (peer : Peer k0) (file : OpenFileId)
    (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    TFQ (WRows k0) (WDone k0) S (LinuxUser.Syscalls.Pipe.write file opened id buffer count)
      (LinuxUser.Syscalls.Pipe.write file opened id buffer count) := by
  unfold LinuxUser.Syscalls.Pipe.write
  repeat' first
    | with_reducible exact tfq_writePass k0 plain peer _ _ _ _ _ _ _
    | tfqw_step plain

theorem tfq_writeExecute (k0 : KernelData) (plain : Plain k0) (peer : Peer k0) (args : Write.Arguments)
    (pipes : ∀ table entry file, k0.currentFileTable? = some table →
      table.descriptors.get? args.descriptor.toNat = some entry →
      k0.openFiles.openFiles.get? entry.openFileId = some file → ∃ p, file.target = .pipe p) :
    TFQ (WRows k0) (WDone k0) S (Write.execute args) (Write.execute args) := by
  unfold Write.execute
  refine tfq_get_bind fun c held => ?_
  dsimp only
  cases files : k0.currentFileTable? with
  | none => exact tfq_getFileTable_none_bind fun k h => (Rows.currentFileTable h.1).trans files
  | some table =>
  refine tfq_getFileTable_bind (fun k h => (Rows.currentFileTable h.1).trans files) ?_
  refine tfq_tf_bind tf_getAddressSpace fun space => ?_
  have sameFiles : c.kernel.openFiles = k0.openFiles := held.1.2.2.2.1
  cases slot : table.descriptors.get? args.descriptor.toNat with
  | none =>
    have empty : ∀ k : KernelData, NoContext k table args.descriptor.toNat := fun _ entry found => by
      rw [slot] at found; cases found
    exact tfq_descriptorContext_none_bind (empty _) (empty _) (tfq_pure _ fun _ h => WRows.sig h)
  | some entry =>
    cases opened : k0.openFiles.openFiles.get? entry.openFileId with
    | none =>
      have empty : NoContext c.kernel table args.descriptor.toNat := fun other found => by
        rw [slot] at found; cases found; rw [sameFiles]; exact opened
      exact tfq_descriptorContext_none_bind (kj := (lift S c).kernel) empty empty
        (tfq_pure _ fun _ h => WRows.sig h)
    | some file =>
      obtain ⟨p,target⟩ := pipes table entry file files slot opened
      have openedS : c.kernel.openFiles.openFiles.get? entry.openFileId = some file := by
        rw [sameFiles]; exact opened
      refine tfq_descriptorContext_bind (kj := (lift S c).kernel) slot openedS openedS ?_
      dsimp only
      rw [checkWrite_pipe_bind _ target space _ _ _ (fun _ => rfl) (fun _ => rfl),
        checkWrite_pipe_bind _ target space _ _ _ (fun _ => rfl) (fun _ => rfl)]
      unfold pipeWriteTail
      exact tfq_ite _ (tfq_ite _ (tfq_pipeWrite k0 plain peer _ _ _ _ _) (tfq_pure _ fun _ h => WRows.sig h))
        (tfq_pure _ fun _ h => WRows.sig h)

/-- **The handler on the other socket table.** -/
theorem execute_write (k0 : KernelData) (plain : Plain k0) (noKvm : NoKvm k0) (peer : Peer k0)
    (raw : RawArguments)
    (pipes : ∀ table entry file, k0.currentFileTable? = some table →
      table.descriptors.get? (raw.arg1.setWidth 32).toNat = some entry →
      k0.openFiles.openFiles.get? entry.openFileId = some file → ∃ p, file.target = .pipe p)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute {k0 with sockets := S} Write.number raw answers cpu =
      (Syscalls.execute k0 Write.number raw answers cpu).map (liftResult S) ∧
    ∀ r, Syscalls.execute k0 Write.number raw answers cpu = .ok r → WDone k0 r.outcome r.kernel := by
  have wrap : ∀ k, Syscalls.execute k Write.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn (growingStacks (Write.execute (Write.Arguments.decode raw))))
        cpu := fun _ => rfl
  rw [wrap,wrap]
  exact runOutcome_lift (tfq_releaseW k0 noKvm (tfq_growingStacks
    (fun k _ _ _ _ _ held => grow_wrows held _ _ _ _ _)
    (tfq_writeExecute k0 plain peer _ pipes))) (WRows.refl k0) answers cpu

/-! ## The engine's completion -/

/-- A reply after a network step whose handler for call `n` runs the same on the step's socket
table and leaves `WDone` is accepted on the source side (`writev_reply`, for any call). -/
theorem call_reply {h s u tid t e answers next events} {n : BitVec 64} (src : SourceFacts h s)
    (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (number : e.context.get .rax &&& 0xffffffff = n)
    (ext : u.external = {s.external with sockets := u.external.sockets})
    (lifted : Syscalls.execute u.external n (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
      (Syscalls.execute s.external n (Engine.syscallArguments e.context) answers (Engine.cpuInfo P)).map
        (liftResult u.external.sockets))
    (done : ∀ r, Syscalls.execute s.external n (Engine.syscallArguments e.context) answers
      (Engine.cpuInfo P) = .ok r → WDone s.external r.outcome r.kernel)
    (reply : Engine.step P u (.reply answers) = .next next events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  let entryU : PendingEntry u tid t e := ⟨after.current,after.found,after.phase,after.filters⟩
  obtain ⟨r,raw,_⟩ := entryU.accepted reply
  rw [number,lifted] at raw
  cases ran : Syscalls.execute s.external n (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) with
  | error stop => rw [ran] at raw; cases raw
  | ok rs =>
    have post := done rs ran
    rcases rs with ⟨o,K,ev⟩
    have areas := Quiet.areasKept_of_source src.machine.childCalls.rseq K
    have runU : Syscalls.execute u.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
        answers (Engine.cpuInfo P) = .ok ⟨o,{K with sockets := u.external.sockets},ev⟩ := by
      rw [number,lifted,ran]; rfl
    cases o
    case returns v =>
      have normal := accepted_return_normal entryU runU reply
      obtain ⟨cur,_,_,rows⟩ := post
      obtain ⟨ps,found,pending⟩ := rows tid t before.current before.found
      exact ⟨_,_,engine_reply_returns _ _ _ {t with pendingSignals := ps} _ _ _ _ _ before.current before.found
        before.phase before.filters (by rw [number]; exact ran) rfl normal (cur.trans before.current) found
        before.phase (pending.trans before.quiet) before.refresh areas⟩
    case blocked =>
      obtain ⟨current,_,_,tid',t',en,w,selected,row,_,parked⟩ := post
      have same : tid' = tid := Option.some.inj (selected.symm.trans before.current)
      subst same
      have eqt : t' = t := Option.some.inj (row.symm.trans before.found)
      subst eqt
      exact engine_reply_blocked before.current before.found before.phase before.filters
        (by rw [number]; exact ran) rfl (current.trans before.current) parked areas
    case exits =>
      have areasU : Rseq.areasKept u.external {K with sockets := u.external.sockets} = true := by
        rw [ext]; exact areas
      obtain ⟨refU,pendingU,foundU,entryU'⟩ := pendingSyscall?_of after.current after.found after.phase
      simp only [Engine.step,after.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
        pendingU,Engine.replySyscall,Engine.seccompVerdict,foundU,after.filters,entryU',syscallNumber_eq,runU,
        Engine.completeSyscall,Rseq.guardTransition,areasU,↓reduceIte] at reply
      obtain ⟨ref,pending,found,entry⟩ := pendingSyscall?_of before.current before.found before.phase
      simp only [Engine.step,before.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
        pending,Engine.replySyscall,Engine.seccompVerdict,found,before.filters,entry,syscallNumber_eq,
        number ▸ ran,Engine.completeSyscall,Rseq.guardTransition,areas,↓reduceIte]
      split at reply
      · cases reply
      · rename_i kept
        split
        · rename_i bad
          exact absurd bad kept
        · exact ⟨_,_,rfl⟩
    all_goals exact post.elim

/-! ## The premise -/

/-- The engine's `write` argument is fd 1 or 2. -/
theorem writeFd {entry : SyscallEntry} (rule : ChildEngineEntry entry)
    (nr : (Engine.syscallNumber entry.context).toNat = 1) :
    ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = 1 ∨
      ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = 2 := by
  have args := rule.args
  rw [nr] at args
  change Llama2c.fdIn (Engine.syscallArguments entry.context).arg1 [1,2] = true at args
  simp only [Llama2c.fdIn,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at args
  rcases args with eq | eq <;> rw [eq] <;> decide

theorem scalar : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 1 := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule nr seek occupied step
    answers next events reply
  have site := networkSite src engine selected row phase quiet step
  have callNr : Engine.syscallNumber entry.context = Write.number := BitVec.eq_of_toNat_eq nr
  have number : entry.context.get .rax &&& 0xffffffff = Write.number := (maskedSyscallNumber entry).trans callNr
  have ext : u.external = {s.external with sockets := u.external.sockets} :=
    congrArg (fun x => x.external) (NetworkWrite.networkSockets src step)
  have fds := writeFd rule nr
  have pipes : ∀ table de f, s.external.currentFileTable? = some table →
      table.descriptors.get? ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = some de →
      s.external.openFiles.openFiles.get? de.openFileId = some f → ∃ p, f.target = .pipe p := by
    intro table de f files slot opened
    have tab : s.external.fileTable? t.fileTable = some table := by
      simpa [KernelData.currentFileTable?,KernelData.currentTask?,selected,row] using files
    have resolved : descriptorFile? s tid ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat =
        some f := by
      simp only [descriptorFile?,row,tab,slot,opened,Option.bind_eq_bind,Option.bind_some]
    rcases src.machine.childFds.engine tid _ f engine.1 engine.2 resolved with
      (⟨zero,_⟩ | ⟨_,_,p,target⟩) | ⟨three,_⟩
    · rcases fds with eq | eq <;> rw [eq] at zero <;> exact absurd zero (by decide)
    · exact ⟨p,target⟩
    · rcases fds with eq | eq <;> rw [eq] at three <;> exact absurd three (by decide)
  obtain ⟨lifted,done⟩ := execute_write (S := u.external.sockets) s.external (NetworkWritev.plainSource src)
    src.machine.pid1.noKvm (NetworkWritev.sourcePeer src engine selected row) _ pipes answers (Engine.cpuInfo P)
  rw [← ext] at lifted
  exact call_reply src site.before site.after number ext lifted done reply

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkWrite
