import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteClosed
import ProvableZdr.Gate.Proof.Machine.Extra.PipeChildGroup
import ProvableZdr.Gate.Proof.Machine.Extra.PipeExitFinish
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteBroken
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteReader
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteSource
import ProvableZdr.Gate.Proof.Machine.Extra.TransferAttempt
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A scalar or vectored writer can retry, take an interrupt, or receive SIGPIPE.
The copy, caller restoration and checked release classify every raw stop. -/
theorem pipe_writer_stop {h s tid t entry wait file bs n done answers why}
    (mi : MachineInv s) (field : KernelStop h s) (inside : Extra.PipesInside s.external)
    (found : s.external.task? tid = some t)
    (blocked : t.phase = .blocked entry wait) (gate : tid = pid1 ∨ childExecutable s tid ≠ some 4)
    (kind : PipeWriter file wait bs n done)
    (raw : Syscalls.run s.external answers (resume tid) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  apply resume_stop_of_attempts _ raw
  intro k packet why grown c failed
  let caller := {t with phase := Task.Phase.syscall entry}
  let active := {c with kernel := pipeRetryCaller k tid t entry}
  have tables := grown.induct_state (A := Contracts.Attempt.SameTables s.external) (.refl _) fun v i a len r _ old =>
    old.trans (Contracts.Attempt.sameTables_grow v i a len r.permissions r.kind)
  obtain ⟨_,facts⟩ := mi.procs
  have hit : c.kernel.task? tid = some t := by simpa only [c,KernelData.task?,tables.tasks] using found
  have off : c.kernel.current ≠ some tid := tables.current ▸ Procs.blocked_off_current facts.tasks found blocked
  have ops : waitOperations tid t entry wait =
      ⟨.asCurrent (Pipe.resumeWrite file bs n done),some (Pipe.interruptWrite file done),true⟩ := by cases kind <;> rfl
  obtain ⟨opened,id,pipe,sp,fileRow,target,live,blocking,space,files,ranges,source,readers⟩ :=
    pipe_write_inputs mi field found blocked gate kind grown
  have invalidStop (e : (resumeStep tid).run c = .error (.input .invalid)) : ReadStop k c why := by
    have rejected : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .error (.input .invalid) := by
      simp only [withDriverReleaseOnCompletion,StateT.run_bind,StateT.run_get,pure_bind,hit,e]
      rfl
    cases Except.error.inj (rejected.symm.trans failed)
    exact ⟨⟨.input _,fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
  by_cases intr : packet.head? = some Answer.interrupt
  · obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp intr
    cases pending : t.signalPending with
    | false =>
      apply invalidStop
      simp [c,resumeStep,hit,blocked,off,ops,pending,readAnswer,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,bind,StateT.bind,
        get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        throw,throwThe,MonadExceptOf.throw,StateT.lift,set,MonadStateOf.set,StateT.set] at *
    | true =>
      rcases pipe_writer_interrupt_step (c := c) rfl hit blocked kind off pending fileRow target live files with denied | ⟨last,step,clean⟩
      · exact invalidStop denied
      · have ok := resume_sweep_ok hit step clean
        rw [ok] at failed
        contradiction
  have atCaller : active.kernel.currentTask? = some caller := by
    change (KernelData.setTask _ tid caller).task? tid = _; simp [task?_setTask]
  have own : active.kernel.task? tid = some caller := by change (KernelData.setTask _ tid caller).task? tid = _; simp [task?_setTask]
  have inner : match (Pipe.resumeWrite file bs n done).run active with
    | .error why => ReadStop active.kernel active why
    | .ok (out,last) => ClosedWrite file tid entry last.kernel out := by
    cases hasReader : active.kernel.pipeHasReader id with
    | true =>
      have seen := pipe_write_reader (c := active) (bs := bs) (count := n) (written := done) (by simp [active,c])
        (files.tables rfl rfl) fileRow target live hasReader blocking rfl atCaller (show caller.phase = .syscall entry from rfl) space ranges
        (.inl (pipe_write_outside inside grown live))
      cases result : (Pipe.resumeWrite file bs n done).run active with
      | error why => simpa only [result] using seen
      | ok pair => obtain ⟨out,last⟩ := pair; rw [result] at seen; exact .completed rfl seen
    | false =>
      by_cases parent : tid = pid1
      · subst tid
        obtain ⟨out,last,ran,finished⟩ := pipe_write_broken_pid1 (bs := bs) (count := n) mi found grown active
          rfl (files.tables rfl rfl) fileRow target live hasReader (Nat.le_trans (Nat.le_add_right _ _) ranges.1)
        rw [ran]; exact .completed rfl finished
      · obtain ⟨p,group,child,peer,solo⟩ := pipe_child_group mi parent found blocked grown
        exact pipe_write_closed_child (c := active) (by simp [active,c]) (files.tables rfl rfl) fileRow target live
          hasReader rfl own (show caller.phase = .syscall entry from rfl) group child peer solo
          (Nat.le_trans (Nat.le_add_right _ _) ranges.1)
  cases ran : (Pipe.resumeWrite file bs n done).run active with
  | error why' =>
    rw [ran] at inner
    change Pipe.resumeWrite file bs n done ⟨pipeRetryCaller k tid t entry,packet,[],some [],Engine.cpuInfo P⟩ = .error why' at ran
    have stopped : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .error why' := by
      simp [withDriverReleaseOnCompletion,resumeStep,hit,blocked,off,ops,show c.answers.head? ≠ some .interrupt from intr,
        readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,setKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
        StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = pipeRetryCaller k tid t entry from rfl,
        c,ran]
    cases Except.error.inj (stopped.symm.trans failed)
    exact ⟨⟨inner.quiet,inner.upper⟩,inner.packet⟩
  | ok pair =>
    obtain ⟨out,mid⟩ := pair
    rw [ran] at inner
    cases inner with
    | died retained exitRow =>
      obtain ⟨last,step,clean⟩ := pipe_exit_finish (c := c) hit blocked off intr kind ran retained exitRow
      have ok := resume_sweep_ok hit step clean
      rw [ok] at failed
      contradiction
    | completed saved done_ =>
      by_cases bad : out = .blocked ∧ t.signalPending = true
      · obtain ⟨rfl,pending⟩ := bad
        obtain ⟨next,seen⟩ := done_.phase
        change Pipe.resumeWrite file bs n done ⟨pipeRetryCaller k tid t entry,packet,[],some [],Engine.cpuInfo P⟩ =
          .ok (.blocked,mid) at ran
        apply invalidStop
        cases kind <;>
          simp [resumeStep,hit,blocked,off,waitOperations,intr,setKernel,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,getCurrentTask,
            pending,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
            StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
            show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = pipeRetryCaller k tid t entry from rfl,
            c,ran,seen,throw,throwThe,MonadExceptOf.throw,StateT.lift]
      have quiet (blocked : out = .blocked) : t.signalPending = false := by
        cases pending : t.signalPending
        · rfl
        · exact (bad ⟨blocked,pending⟩).elim
      obtain ⟨last,step,clean⟩ := pipe_retry_finish_as (c := c) hit blocked off intr quiet
        ops (by intro k; cases kind <;> rfl) ran saved done_
      have ok := resume_sweep_ok hit step clean
      rw [ok] at failed
      contradiction

end ProvableZdr.Gate.Proof.Extra.KernelStop
