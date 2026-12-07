import ProvableZdr.Gate.Proof.Sub.PreExec.WriteNormal
import ProvableZdr.Gate.Proof.Sub.PreExec.WriteFatal
import ProvableZdr.Gate.Proof.Sub.PreExec.WriteInterrupt
import ProvableZdr.Gate.Proof.Sub.PreExec.WritePass

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra Extra.KernelStop Extra.ChildTrack ChildExecPath

theorem marker_attempt {h s tid t p e file} (src : SourceFacts h s) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (hit : s.external.task? tid = some t)
    (marker : MarkerWriteEntry s tid p e)
    (blocked : t.phase = .blocked e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0))
    (packet : List Answer) :
    WriteAttempt s.external tid e ⟨s.external,packet,[],some [],Engine.cpuInfo P⟩ := by
  let buf := (Engine.syscallArguments e.context).arg2
  let bs : List UserBuffer := [⟨buf.toNat,1⟩]
  let wait := Wait.pipeWrite file buf 1 0
  let c : Context := ⟨s.external,packet,[],some [],Engine.cpuInfo P⟩
  let caller := {t with phase := Task.Phase.syscall e}
  let active := {c with kernel := pipeRetryCaller s.external tid t e}
  have kind : PipeWriter file wait bs 1 0 := .scalar buf 1 0
  have off := Procs.blocked_off_current src.machine.procs.choose_spec.tasks hit blocked
  have ops : waitOperations tid t e wait =
      ⟨.asCurrent (Pipe.resumeWrite file bs 1 0),some (Pipe.interruptWrite file 0),true⟩ := rfl
  obtain ⟨opened,id,pipe,sp,fileRow,target,live,blocking,space,files,ranges,_⟩ :=
    pipe_write_inputs src.machine src.extra.stop hit blocked (.inr gate) kind KernelFrame.Grows.refl
  change WriteAttempt s.external tid e c
  by_cases intr : packet.head? = some Answer.interrupt
  · obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp intr
    cases pending : t.signalPending with
    | true => exact interrupted_write (c := c) rfl hit blocked kind off pending fileRow target live files
    | false =>
      apply invalid_write (c := c) hit
      simp [c,resumeStep,hit,blocked,off,waitOperations,pending,readIfNext,peekAnswer?,discard,
        Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,readAnswer,bind,StateT.bind,
        get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        throw,throwThe,MonadExceptOf.throw,StateT.lift,set,MonadStateOf.set,StateT.set]
  have cur : active.kernel.currentTask? = some caller := by
    change (KernelData.setTask _ tid caller).task? tid = _
    simp [task?_setTask]
  have own : active.kernel.task? tid = some caller := by
    change (KernelData.setTask _ tid caller).task? tid = _
    simp [task?_setTask]
  have ⟨noGrowth,mem⟩ := write_pass (c := active) src.machine hit marker rfl fileRow target
  cases ran : (Pipe.resumeWrite file bs 1 0).run active with
  | error why =>
    have stopped : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .error why := by
      change Pipe.resumeWrite file bs 1 0 ⟨pipeRetryCaller s.external tid t e,packet,[],some [],Engine.cpuInfo P⟩ = _ at ran
      simp [withDriverReleaseOnCompletion,resumeStep,hit,blocked,off,waitOperations,intr,
        readIfNext,peekAnswer?,setKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
        StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
        show ({s.external with current := some tid}.setTask tid {t with phase := .syscall e}) = pipeRetryCaller s.external tid t e from rfl,
        c,bs,buf] at ran ⊢
      rw [ran]
    unfold WriteAttempt
    rw [stopped]
    rintro sid a n rem rfl
    exact noGrowth _ _ _ _ ran
  | ok pair =>
    obtain ⟨out,mid⟩ := pair
    have result : ClosedWrite file tid e mid.kernel out := by
      cases readers : active.kernel.pipeHasReader id with
      | true =>
        have seen := pipe_write_reader (c := active) (bs := bs) (count := 1) (written := 0) (by simp [active,c])
          (files.tables rfl rfl) fileRow target live readers blocking rfl cur (show caller.phase = .syscall e from rfl) space ranges
          (.inl (pipe_write_outside src.extra.pipesInside KernelFrame.Grows.refl live))
        rw [ran] at seen
        exact .completed rfl seen
      | false =>
        obtain ⟨proc,group,child,peer,solo⟩ := pipe_child_group src.machine other hit blocked KernelFrame.Grows.refl
        have seen := pipe_write_closed_child (c := active) (bs := bs) (n := 1) (written := 0)
          (by simp [active,c]) (files.tables rfl rfl) fileRow target live readers rfl own
          (show caller.phase = .syscall e from rfl) group child peer solo (Nat.zero_le _)
        simpa only [ran] using seen
    cases result with
    | died retained dead => exact fatal_write (c := c) hit blocked off intr kind ran retained dead
    | completed saved finished =>
      by_cases bad : out = .blocked ∧ t.signalPending = true
      · obtain ⟨rfl,pending⟩ := bad
        obtain ⟨next,seen⟩ := finished.phase
        change Pipe.resumeWrite file bs 1 0 ⟨pipeRetryCaller s.external tid t e,packet,[],some [],Engine.cpuInfo P⟩ = _ at ran
        apply invalid_write (c := c) hit
        dsimp only [bs,buf] at ran
        simp [resumeStep,hit,blocked,off,waitOperations,intr,readIfNext,peekAnswer?,setKernel,getCurrentTask,
          pending,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
          StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
          show ({s.external with current := some tid}.setTask tid {t with phase := .syscall e}) = pipeRetryCaller s.external tid t e from rfl,
          c,ran,seen,throw,throwThe,MonadExceptOf.throw,StateT.lift]
      have quiet (row : out = .blocked) : t.signalPending = false := by
        cases pending : t.signalPending
        · rfl
        · exact (bad ⟨row,pending⟩).elim
      exact normal_write (c := c) hit blocked off intr quiet ops (fun _ => rfl)
        ran saved finished (mem ran)

end ProvableZdr.Gate.Proof.Sub.PreExec
