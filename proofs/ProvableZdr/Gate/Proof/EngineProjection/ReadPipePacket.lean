import ProvableZdr.Gate.Proof.EngineProjection.ReadScatter
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadResult

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Extra.KernelStop

/-- What the engine's return or block path will need from a read handler. -/
structure ReadResult (tid : Tid) (t : Task) (entry : SyscallEntry) (out : Outcome) (k : KernelData) : Prop where
  current : k.current = some tid
  noKvm : VM.NoKvm k
  caller : match out with
    | .returns v => k.currentTask? = some t ∧ Errno.restartCode? v = none
    | .blocked => ∃ wait, k.currentTask? = some {t with phase := .blocked entry wait}
    | _ => False

namespace ReadPipe

open Lean.Parser.Tactic in
local macro "unfold_pipe " n:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe
    (`LinuxUser.Syscalls.Pipe ++ n.getId))))

private abbrev pass := privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
private abbrev answer := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer)

private theorem discard_eq {α : Type} (op : SysM α) : Functor.discard op = (op >>= fun _ => pure ()) := rfl

/-- The reply's count, read before the copy. -/
private theorem countStep (k : KernelData) : ReadStep k readCount := by
  unfold readCount
  refine ReadStep.of_bind (answer k) (fun a => ?_)
  split
  · exact ReadStep.of_pure _ _
  · exact ReadStep.of_invalid _
private abbrev iterator := privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator

/-- The first pass either returns EOF, blocks on the writer, or copies the bounded
queue prefix. Only the scatter can request stack growth. -/
theorem first {c : Context} {file id opened sp t entry pipe tid}
    (regions : ReadDestination.FileRegions sp) (scope : c.failedGrowths ≠ none)
    (vm : c.kernel.currentSpace? = some sp) (cur : c.kernel.current = some tid)
    (task : c.kernel.currentTask? = some t) (phase : t.phase = .syscall entry)
    (queue : c.kernel.pipe? id = some pipe) (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false)
    (no : VM.NoKvm c.kernel) (bs : List UserBuffer) (n : Nat) (bound : n ≤ Files.maxRwCount) :
    match (pass file opened id bs n true).run c with
    | .error why => ReadStop c.kernel c why
    | .ok (out,last) => ReadResult tid t entry out last.kernel := by
  unfold pass
  unfold_pipe readPass
  rw [StateT.run_bind,pipe_lookup_run queue]
  simp only [Bind.bind,Except.bind]
  cases empty : pipe.isEmpty with
  | true =>
    simp only [ite_true]
    cases writer : c.kernel.pipeHasWriter id with
    | false =>
      simp [StateT.run,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,writer,
        pure,StateT.pure,Except.bind,Except.pure]
      exact ⟨cur,no,task,rfl⟩
    | true =>
      let wait := match bs with
        | [b] => Wait.pipeRead file (BitVec.ofNat 64 b.address) n
        | _ => Wait.pipeReadv file bs n
      let parked := c.kernel.setTask tid {t with phase := .blocked entry wait}
      have atPark : parked.currentTask? = some {t with phase := .blocked entry wait} := by
        unfold KernelData.currentTask?
        change c.kernel.current.bind parked.task? = _
        rw [cur]; simp [parked,task?_setTask]
      simp only [writer,Bool.not_true,Bool.false_eq_true,ite_false,blocking,block,getSyscallEntry,
        getCurrentTask,task,phase,modifyCurrentTask,getCurrent,cur,setKernel,modifyKernel,modify,
        StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,Except.bind,
        Except.pure,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
      exact ⟨cur,Contracts.Attempt.noKvm_of_tables no rfl rfl,wait,atPark⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false,discard_eq,StateT.run,StateT.bind,bind,Except.bind]
    have counted := countStep c.kernel c rfl scope
    cases rc : readCount.run c with
    | error why =>
      rw [rc] at counted
      change readCount c = .error why at rc
      rw [rc]; exact counted
    | ok pair =>
      obtain ⟨copied,c1⟩ := pair
      rw [rc] at counted
      change readCount c = .ok (copied,c1) at rc
      rw [rc]
      dsimp only
      have widen : ∀ {why}, ReadStop c.kernel c1 why → ReadStop c.kernel c why := fun stop =>
        ⟨stop.toCopyStop, fun sid start count left eq nil => by
          have l := counted.length
          rw [nil] at l
          exact stop.packet sid start count left eq (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp l))⟩
      have scatter := ReadDestination.scatter regions task vm bs (pipe.peek n) copied c1
        (by rw [counted.kernel]) counted.activeGrowth
      cases ran : (Files.scatterWithCount bs (pipe.peek n) copied).run c1 with
      | error why =>
        rw [ran] at scatter
        change Files.scatterWithCount bs (pipe.peek n) copied c1 = .error why at ran
        rw [ran]; exact widen scatter
      | ok pair =>
        obtain ⟨ended,mid⟩ := pair
        rw [ran] at scatter
        change Files.scatterWithCount bs (pipe.peek n) copied c1 = .ok (ended,mid) at ran
        rw [ran]
        simp only [pure,StateT.pure,Except.pure,Pipe.ReadChoice.ofCount]
        by_cases within : copied ≤ (pipe.peek n).length
        rotate_left
        · simp only [within,dite_false,throw,throwThe,MonadExceptOf.throw,StateT.lift,Except.bind]
          exact widen ⟨⟨.input _, fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
        simp only [within,dite_true]
        have same : mid.kernel = {c.kernel with backing := mid.kernel.backing} := scatter.tables
        have curr : mid.kernel.current = some tid := by rw [same]; exact cur
        have row : mid.kernel.currentTask? = some t := by rw [same]; exact task
        have clean : VM.NoKvm mid.kernel := Contracts.Attempt.noKvm_of_tables no
          (by rw [same]) (by rw [same])
        have normal := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadResult
          ProvableZdr.Gate.Proof.Extra.KernelStop.read_value) pipe n copied bound
        unfold_pipe setPipe
        unfold_pipe notifyWriters
        let stored := {mid.kernel with pipes := mid.kernel.pipes.insert id (pipe.consume (pipe.consumedLength n copied))}
        have cleanStore : VM.NoKvm stored := Contracts.Attempt.noKvm_of_tables clean rfl rfl
        have cleanWake : VM.NoKvm (stored.notifyPipeWriters id (Poll.writableMask.setWidth 32)) :=
          VM.noKvm_mapEpolls cleanStore _
        cases full : pipe.isFull && decide ((pipe.consume (pipe.consumedLength n copied)).buffers.length < pipe.buffers.length) <;>
          simp only [modifyKernel,setKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,pure,
            modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,Except.bind,Except.pure,
            full,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,ite_true,StateT.pure] <;>
          exact ⟨curr,by first | exact cleanStore | exact cleanWake,row,normal⟩

/-- The initial iterator handles a zero-length request before consulting the pipe. -/
theorem packet {c : Context} {file id opened sp t entry pipe tid}
    (regions : ReadDestination.FileRegions sp) (scope : c.failedGrowths ≠ none)
    (vm : c.kernel.currentSpace? = some sp) (cur : c.kernel.current = some tid)
    (task : c.kernel.currentTask? = some t) (phase : t.phase = .syscall entry)
    (queue : c.kernel.pipe? id = some pipe) (blocking : opened.hasFlag Files.OpenFlags.O_NONBLOCK = false)
    (no : VM.NoKvm c.kernel) (bs : List UserBuffer) (n : Nat) (bound : n ≤ Files.maxRwCount) :
    match (iterator file opened id bs n).run c with
    | .error why => ReadStop c.kernel c why
    | .ok (out,last) => ReadResult tid t entry out last.kernel := by
  unfold iterator
  unfold_pipe readIterator
  cases zero : n == 0 with
  | true => exact ⟨cur,no,task,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false,blocking,Bool.and_false]
    rw [StateT.run_bind,pipe_lookup_run queue]
    exact first regions scope vm cur task phase queue blocking no bs n bound

end ReadPipe
end ProvableZdr.Gate.Proof.EngineProjectionCases
