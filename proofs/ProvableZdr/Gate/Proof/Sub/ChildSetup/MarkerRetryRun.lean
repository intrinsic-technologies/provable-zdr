import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetryInterrupt
import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetryFinish

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude LinuxUser.Syscalls Extra Extra.ChildTrack
open Sub.ChildExecPath KernelFrame ReporterStep Extra.KernelStop SealSite.ChildGate

/-- Follow the retry of the physical marker byte, including a closed reader and a
full pipe. The case split follows ChildGate.markerRetry. -/
theorem run {h s u tid p t e file answers es} (src : SourceFacts h s) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (was : s.external.task? tid = some t)
    (wait : t.phase = .blocked e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0))
    (pkt : MarkerWriteEntry s tid p e) (slot : Slotted s.external file)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Post s.external u.external tid t e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0) := by
  by_cases intr : answers.head? = some Answer.interrupt
  · obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp intr
    exact interrupt src gate was wait slot step
  obtain ⟨r,run,rfl⟩ := Resume.resume_cases step
  apply first (post := fun k => Post s.external k tid t e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0)) was run
  let c : Context := ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩
  let buf := (Engine.syscallArguments e.context).arg2
  let bs : List UserBuffer := [⟨buf.toNat,1⟩]
  let wait_ := Wait.pipeWrite file buf 1 0
  let caller := {t with phase := Task.Phase.syscall e}
  let active := {c with kernel := pipeRetryCaller s.external tid t e}
  have kind := PipeWriter.scalar (file := file) buf 1 0
  have off := Procs.blocked_off_current src.machine.procs.choose_spec.tasks was wait
  obtain ⟨opened,id,pipe,sp,fileRow,target,live,blocking,space,files,ranges,source,readers⟩ :=
    pipe_write_inputs src.machine src.extra.stop was wait (.inr gate) kind .refl
  have memory := RetryCopy.body (e := e) was pkt.byte fileRow target src.machine active rfl
  have own : active.kernel.task? tid = some caller := by change (KernelData.setTask _ tid caller).task? tid = _; simp [task?_setTask]
  have atCaller : active.kernel.currentTask? = some caller := own
  have ops : waitOperations tid t e wait_ = ⟨.asCurrent (Pipe.resumeWrite file bs 1 0),some (Pipe.interruptWrite file 0),true⟩ := rfl
  cases ran : (Pipe.resumeWrite file bs 1 0).run active with
  | error why =>
    left
    refine ⟨why,?_,fun i a n rem eq => memory.1 i a n rem (eq ▸ ran)⟩
    change (resumeStep tid).run c = _
    change Pipe.resumeWrite file bs 1 0 ⟨pipeRetryCaller s.external tid t e,answers,[],some [],Engine.cpuInfo P⟩ = .error why at ran
    simp [c,resumeStep,was,wait,off,waitOperations,intr,readIfNext,peekAnswer?,setKernel,get,getThe,MonadStateOf.get,StateT.get,
      bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,StateT.run,
      Except.bind,Except.pure,show ({s.external with current := some tid}.setTask tid {t with phase := .syscall e}) =
        pipeRetryCaller s.external tid t e from rfl,bs,buf] at ran ⊢
    rw [ran]
  | ok pair =>
    obtain ⟨out,mid⟩ := pair
    have shape : ClosedWrite file tid e mid.kernel out := by
      cases reader : active.kernel.pipeHasReader id with
      | true =>
        have body := pipe_write_reader (c := active) (bs := bs) (count := 1) (written := 0) (by simp [active,c])
          (files.tables rfl rfl) fileRow target live reader blocking rfl atCaller (show caller.phase = .syscall e from rfl) space ranges
          (.inl (pipe_write_outside src.extra.pipesInside .refl live))
        rw [ran] at body
        exact .completed rfl body
      | false =>
        obtain ⟨g,group,child,peer,solo⟩ := pipe_child_group src.machine other was wait (.refl)
        have body := pipe_write_closed_child (c := active) (bs := bs) (n := 1) (written := 0) (by simp [active,c])
          (files.tables rfl rfl) fileRow target live reader rfl own (show caller.phase = .syscall e from rfl)
          group child peer solo (by decide)
        rw [ran] at body
        exact body
    obtain ⟨spaces,back⟩ := memory.2 ran
    obtain ⟨_,vsock,sid⟩ := RetryFiles.body was src.machine rfl ran
    cases shape with
    | died retained exitRow => exact .inr (exited (c := c) was wait off intr kind ran retained vsock exitRow)
    | completed saved done_ =>
      by_cases bad : out = .blocked ∧ t.signalPending = true
      · obtain ⟨rfl,pending⟩ := bad
        obtain ⟨next,seen⟩ := done_.phase
        left
        refine ⟨.input .invalid,?_,by intro _ _ _ _ eq; cases eq⟩
        change (resumeStep tid).run c = _
        change Pipe.resumeWrite file bs 1 0 ⟨pipeRetryCaller s.external tid t e,answers,[],some [],Engine.cpuInfo P⟩ = .ok (.blocked,mid) at ran
        simp only [bs,buf] at ran
        simp [c,resumeStep,was,wait,off,waitOperations,intr,setKernel,readIfNext,peekAnswer?,getCurrentTask,
          get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
          StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
          show ({s.external with current := some tid}.setTask tid {t with phase := .syscall e}) =
            pipeRetryCaller s.external tid t e from rfl,ran,seen,throw,throwThe,MonadExceptOf.throw,StateT.lift,pending]
      · have quiet (blocked : out = .blocked) : t.signalPending = false := by
          cases signal : t.signalPending
          · rfl
          · exact (bad ⟨blocked,signal⟩).elim
        have resources (alive : out ≠ .exits) : MarkerResources c.kernel mid.kernel :=
          (start was e).trans (body fileRow target ran alive)
        have exactWait (blocked : out = .blocked) : ∃ who b entry, mid.kernel.current = some who ∧
            mid.kernel.task? who = some b ∧ b.phase = .blocked entry wait_ := by
          subst out
          exact marker_resume_wait file buf ran
        exact .inr (recorded (c := c) was wait off intr quiet ops (fun _ => rfl) ran saved
          slot resources exactWait spaces back sid done_)

end ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetry
