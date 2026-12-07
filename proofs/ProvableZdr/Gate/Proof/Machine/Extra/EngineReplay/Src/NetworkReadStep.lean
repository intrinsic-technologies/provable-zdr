import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkReadRun
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkSocketTable

/-! The engine's reply on the source side of a network step, for a handler that runs the same
on the socket table the step left (`NetworkWrite.networkSockets`) and returns with the caller's
rows kept or parks the caller (`Done`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

/-- The result with the socket table `S`. -/
def liftResult (S : SocketTable) (r : Syscalls.Result) : Syscalls.Result :=
  {r with kernel := {r.kernel with sockets := S}}

theorem execute_read_pipe {S : SocketTable} (k0 : KernelData) (plain : Plain k0) (noKvm : NoKvm k0)
    {table : FileTable} {entry : DescriptorEntry} {file : OpenFile} {p : PipeId} (raw : RawArguments)
    (files : k0.currentFileTable? = some table)
    (slot : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some entry)
    (opened : k0.openFiles.openFiles.get? entry.openFileId = some file) (target : file.target = .pipe p)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute {k0 with sockets := S} Read.number raw answers cpu =
      (Syscalls.execute k0 Read.number raw answers cpu).map (liftResult S) ∧
    ∀ r, Syscalls.execute k0 Read.number raw answers cpu = .ok r → Done k0 r.outcome r.kernel := by
  have wrap : ∀ k, Syscalls.execute k Read.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn (growingStacks (Read.execute (Read.Arguments.decode raw)))) cpu :=
    fun _ => rfl
  rw [wrap,wrap]
  exact runOutcome_lift (tfq_release k0 noKvm (tfq_growingStacks
    (fun k _ _ _ _ _ held => held.trans (grow_rows _ _ _ _ _ _))
    (tfq_readExecute_pipe k0 plain _ files slot opened target))) (Rows.refl k0) answers cpu

theorem execute_readv_pipe {S : SocketTable} (k0 : KernelData) (plain : Plain k0) (noKvm : NoKvm k0)
    {table : FileTable} {entry : DescriptorEntry} {file : OpenFile} {p : PipeId} (raw : RawArguments)
    (files : k0.currentFileTable? = some table)
    (slot : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some entry)
    (opened : k0.openFiles.openFiles.get? entry.openFileId = some file) (target : file.target = .pipe p)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute {k0 with sockets := S} Readv.number raw answers cpu =
      (Syscalls.execute k0 Readv.number raw answers cpu).map (liftResult S) ∧
    ∀ r, Syscalls.execute k0 Readv.number raw answers cpu = .ok r → Done k0 r.outcome r.kernel := by
  have wrap : ∀ k, Syscalls.execute k Readv.number raw answers cpu =
      runOutcome k answers (withDriverReleaseOnReturn (growingStacks (Readv.execute (Readv.Arguments.decode raw)))) cpu :=
    fun _ => rfl
  rw [wrap,wrap]
  exact runOutcome_lift (tfq_release k0 noKvm (tfq_growingStacks
    (fun k _ _ _ _ _ held => held.trans (grow_rows _ _ _ _ _ _))
    (tfq_readvExecute_pipe k0 plain _ files slot opened target))) (Rows.refl k0) answers cpu

/-- What the engine's completion needs of a read: it returns with the caller's selection and task
rows kept, or parks the caller. -/
def Finish (k0 : KernelData) : Outcome → KernelData → Prop
  | .returns _, k => k.current = k0.current ∧ k.tasks = k0.tasks
  | .blocked, k => Parked k0 k
  | _, _ => False

theorem Done.finish {k0 : KernelData} {o : Outcome} {k : KernelData} (h : Done k0 o k) : Finish k0 o k := by
  cases o
  case returns v => exact ⟨h.1,h.2.1⟩
  case blocked => exact h
  all_goals exact h.elim

/-- **A reply whose handler parks its caller**: the engine goes on. -/
theorem engine_reply_blocked {s : KernelState} {t : Tid} {task : Task} {e en : SyscallEntry} {w : Wait}
    {answers : List Answer} {result : Syscalls.Result}
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (hphase : task.phase = .syscall e) (hfilters : task.seccompFilters = [])
    (hexec : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok result)
    (hout : result.outcome = .blocked) (hkcurrent : result.kernel.current = some t)
    (hktask : result.kernel.task? t = some {task with phase := .blocked en w})
    (areas : Rseq.areasKept s.external result.kernel = true) :
    ∃ m ev, Engine.step P s (.reply answers) = .next m ev := by
  obtain ⟨ref,pending,found,entry⟩ := pendingSyscall?_of hcurrent htask hphase
  simp only [Engine.step,hcurrent,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,Engine.seccompVerdict,found,hfilters,entry,syscallNumber_eq,hexec]
  simp only [Engine.completeSyscall,Rseq.guardTransition,areas,↓reduceIte,hout]
  split
  · exact ⟨_,_,rfl⟩
  · simp only [hktask,hkcurrent,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,_,rfl⟩

/-- A reply after a network step, for a handler that runs the same on the step's socket table and
keeps the caller's rows or parks it, is accepted on the source side. -/
theorem done_reply {h s u tid t e answers next events} {n : BitVec 64} (src : SourceFacts h s)
    (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (number : e.context.get .rax &&& 0xffffffff = n)
    (lifted : Syscalls.execute u.external n (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
      (Syscalls.execute s.external n (Engine.syscallArguments e.context) answers (Engine.cpuInfo P)).map
        (liftResult u.external.sockets))
    (done : ∀ r, Syscalls.execute s.external n (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) = .ok r →
      Finish s.external r.outcome r.kernel)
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
    cases o
    case returns v =>
      have runU : Syscalls.execute u.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
          answers (Engine.cpuInfo P) = .ok ⟨.returns v,{K with sockets := u.external.sockets},ev⟩ := by
        rw [number,lifted,ran]; rfl
      have normal := accepted_return_normal entryU runU reply
      have rows : K.current = s.external.current ∧ K.tasks = s.external.tasks := post
      have found : K.task? tid = some t := by
        rw [← before.found]; simp only [KernelData.task?,rows.2]
      exact ⟨_,_,engine_reply_returns _ _ _ _ _ _ _ _ _ before.current before.found before.phase before.filters
        (by rw [number]; exact ran) rfl normal (rows.1.trans before.current) found before.phase before.quiet
        before.refresh areas⟩
    case blocked =>
      obtain ⟨current,_,_,tid',t',en,w,selected,row,_,parked⟩ := post
      have same : tid' = tid := Option.some.inj (selected.symm.trans before.current)
      subst same
      have eqt : t' = t := Option.some.inj (row.symm.trans before.found)
      subst eqt
      exact engine_reply_blocked before.current before.found before.phase before.filters
        (by rw [number]; exact ran) rfl (current.trans before.current) parked areas
    all_goals exact post.elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
