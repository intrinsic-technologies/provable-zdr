import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.TransferRelease
import ProvableZdr.Gate.Contracts.Sink.Queue

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

open Lean.Parser.Tactic in
local macro "unfold_pipe " n:ident " at " hyp:locationHyp : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe
    (`LinuxUser.Syscalls.Pipe ++ n.getId))) at $hyp:locationHyp)

/-- The file data needed after a pipe read releases the saved wait. -/
structure PipeFiles (file : OpenFileId) (k : KernelData) : Prop where
  retained : ∃ opened id, k.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id
  noEpoll : ∀ i f, k.openFiles.openFiles.get? i = some f → ∀ ep, f.target ≠ .epoll ep
  clean : VM.NoKvm k

namespace PipeFiles

theorem tables {k u : KernelData} {file} (h : PipeFiles file k)
    (rows : u.openFiles = k.openFiles) (kvm : u.drivers.kvm = k.drivers.kvm) : PipeFiles file u := by
  obtain ⟨f,id,atFile,target⟩ := h.retained
  exact ⟨⟨f,id,by simpa only [rows] using atFile,target⟩,
    fun i f hit => h.noEpoll i f (by simpa only [rows] using hit),Contracts.Attempt.noKvm_of_tables h.clean rows kvm⟩

theorem mapEpolls {k : KernelData} {file} (h : PipeFiles file k) (f : Epoll.State → Epoll.State) :
    PipeFiles file {k with openFiles := k.openFiles.mapEpolls f} := by
  have kept (key : OpenFileId) : (k.openFiles.mapEpolls f).openFiles.get? key = k.openFiles.openFiles.get? key := by
    simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
    cases row : k.openFiles.openFiles[key]? with
    | none => rfl
    | some opened =>
      have excluded := h.noEpoll key opened row
      cases shape : opened.target <;> simp [shape,OpenTarget.testEpoll] <;> exact (excluded _ shape).elim
  obtain ⟨opened,id,atFile,target⟩ := h.retained
  exact ⟨⟨opened,id,(kept file).trans atFile,target⟩,
    fun key op hit => h.noEpoll key op ((kept key).symm.trans hit),VM.noKvm_mapEpolls h.clean f⟩

theorem release {k : KernelData} {file} {wait : Wait} (h : PipeFiles file k)
    (order : wait.releaseOrder k.openFileHeld = [file].filter (fun f => !k.openFileHeld f)) :
    ∃ u es, k.releaseOpenFilesChecked (wait.releaseOrder k.openFileHeld) = .ok (u,es) ∧ VM.NoKvm u := by
  have unwatched : k.openFileWatchedByScanningEpoll file = false := by
    apply List.any_eq_false.mpr
    rintro ⟨key,opened⟩ member
    have excluded := h.noEpoll key opened (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
    cases shape : opened.target <;> simp [shape,OpenTarget.testEpoll] <;> exact (excluded _ shape).elim
  obtain ⟨opened,id,row,target⟩ := h.retained
  obtain ⟨u,es,done_,_,clean⟩ := release_single h.clean order
    (release_transfer h.clean unwatched row (.inl ⟨_,target⟩))
  exact ⟨u,es,done_,clean⟩
end PipeFiles

structure PipeReadDone (file : OpenFileId) (tid : Tid) (t : Task) (entry : SyscallEntry)
    (out : Outcome) (k : KernelData) : Prop where
  files : PipeFiles file k
  cur : k.current = some tid
  phase : match out with
    | .returns value => k.currentTask? = some t ∧ Errno.restartCode? value = none
    | .blocked => ∃ wait, k.currentTask? = some {t with phase := .blocked entry wait}
    | _ => False

private theorem read_value (pipe : LinuxUser.Pipe) (n copied : Nat) (bound : n ≤ Files.maxRwCount) :
    Errno.restartCode? (if pipe.consumedLength n copied == 0 then Errno.EFAULT.result
      else BitVec.ofNat 64 (pipe.consumedLength n copied)) = none := by
  split
  · decide
  · apply VM.restartCode?_eq_none_of_lt
    have limit := Contracts.Sink.consumedLength_bounds pipe n copied
    change n ≤ 0x7ffff000 at bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

private def afterRead (k : KernelData) (id : PipeId) (pipe : LinuxUser.Pipe) (used : Nat) : KernelData :=
  let after := pipe.consume used
  let stored := {k with pipes := k.pipes.insert id after}
  let woke := if pipe.isFull && decide (after.buffers.length < pipe.buffers.length)
    then stored.notifyPipeWriters id (Poll.writableMask.setWidth 32) else stored
  if !after.isEmpty then woke.notifyPipeReaders id (Poll.readableMask.setWidth 32) else woke

private theorem afterRead_files {k file} (files : PipeFiles file k) (id pipe used) :
    PipeFiles file (afterRead k id pipe used) := by
  let next := LinuxUser.Pipe.consume pipe used
  let stored := {k with pipes := k.pipes.insert id next}
  have first : PipeFiles file stored := files.tables rfl rfl
  unfold afterRead
  dsimp only
  split <;> split <;> first | exact first | exact first.mapEpolls _ | exact (first.mapEpolls _).mapEpolls _

private theorem afterRead_selected (k : KernelData) (id pipe used) :
    (afterRead k id pipe used).current = k.current ∧ (afterRead k id pipe used).tasks = k.tasks := by
  unfold afterRead
  dsimp only
  split <;> split <;> exact ⟨rfl,rfl⟩

theorem pipe_read_done {c : Context} {file opened id pipe tid t entry sp bs n out last}
    (pages : WriterPages c.kernel) (growth : c.failedGrowths ≠ none) (files : PipeFiles file c.kernel)
    (openedAt : c.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (live : c.kernel.pipe? id = some pipe) (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false)
    (cur : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t)
    (space : c.kernel.currentSpace? = some sp) (parent : t.space = ⟨0⟩) (saved : t.phase = .syscall entry)
    (bound : n ≤ Files.maxRwCount) (ran : (Pipe.resumeRead file bs n).run c = .ok (out,last)) :
    PipeReadDone file tid t entry out last.kernel := by
  have grab := held_pipe_run openedAt target
  unfold Pipe.resumeRead at ran
  rw [StateT.run_bind, grab, except_ok_bind] at ran
  dsimp only at ran
  unfold_pipe readPass at ran
  have atPipe := pipe_lookup_run live
  rw [StateT.run_bind,atPipe,except_ok_bind] at ran
  dsimp only at ran
  cases empty : pipe.isEmpty with
  | true =>
    simp only [empty,ite_true] at ran
    cases writers : c.kernel.pipeHasWriter id with
    | false =>
      simp [StateT.run,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,writers,pure,StateT.pure,
        Except.bind,Except.pure] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact ⟨files,cur,row,by decide⟩
    | true =>
      let waiting := match bs with
        | [b] => Wait.pipeRead file (BitVec.ofNat 64 b.address) n
        | _ => Wait.pipeReadv file bs n
      let parked := c.kernel.setTask tid {t with phase := .blocked entry waiting}
      have parkedAt : parked.currentTask? = some {t with phase := .blocked entry waiting} := by
        unfold KernelData.currentTask?
        change c.kernel.current.bind parked.task? = _
        rw [cur]; simp [parked,task?_setTask]
      simp [StateT.run,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,writers,pure,StateT.pure,
        Except.bind,Except.pure,blocking,block,getSyscallEntry,getCurrentTask,row,saved,modifyCurrentTask,
        getCurrent,cur,setKernel,modifyKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact ⟨files.tables rfl rfl,cur,waiting,parkedAt⟩
  | false =>
    simp only [empty,Bool.false_eq_true,ite_false] at ran
    obtain ⟨count,m1,r1,ran⟩ := Contracts.Attempt.run_bind_ok ran
    obtain ⟨_,m2,r2,ran⟩ := Contracts.Attempt.run_bind_ok ran
    obtain ⟨⟨copied,within⟩,mid,r3,ran⟩ := Contracts.Attempt.run_bind_ok ran
    have f1 := WriteStep.countStep c.kernel c rfl growth
    rw [r1] at f1
    have f2 := WriteStep.discardStep (WriteStep.scatter pages row parent space bs (pipe.peek n) count) m1 f1.tables f1.growth
    rw [r2] at f2
    have info := WriteStep.ofCountStep c.kernel (pipe.peek n).length count m2 f2.tables f2.growth
    rw [r3] at info
    let used := pipe.consumedLength n copied
    let value := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
    have same : mid.kernel = {c.kernel with backing := mid.kernel.backing} := info.tables
    have fields : PipeFiles file mid.kernel := by rw [same]; exact files.tables rfl rfl
    have running : mid.kernel.current = some tid := by rw [same]; exact cur
    have task : mid.kernel.currentTask? = some t := by rw [same]; exact row
    let final := {mid with kernel := afterRead mid.kernel id pipe used}
    have actual : (out,last) = (.returns value,final) := by
      dsimp only at ran
      unfold_pipe setPipe at ran
      unfold_pipe notifyWriters at ran
      unfold_pipe notifyReaders at ran
      cases full : (pipe.isFull && decide ((pipe.consume (pipe.consumedLength n copied)).buffers.length < pipe.buffers.length)) <;>
        cases emptyAfter : (pipe.consume (pipe.consumedLength n copied)).isEmpty <;>
        simp [StateT.run,modifyKernel,setKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,pure,
          modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,Except.bind,Except.pure,
          full,emptyAfter,final,value,used,afterRead,StateT.pure] at ran ⊢
      all_goals exact ⟨ran.1.symm,ran.2.symm⟩
    obtain ⟨returned,state⟩ := Prod.mk.inj actual
    subst out
    subst last
    have selected := afterRead_selected mid.kernel id pipe used
    have task' : final.kernel.currentTask? = some t := by
      change (afterRead mid.kernel id pipe used).currentTask? = some t
      unfold KernelData.currentTask? KernelData.task?
      rw [selected.1,selected.2]
      exact task
    exact ⟨afterRead_files fields _ _ _,selected.1.trans running,task',read_value pipe n copied bound⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
