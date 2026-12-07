import ProvableZdr.Gate.Proof.Sub.SealSite.ChildReporterArchive
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildRetryCopy
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildRetryRecorded
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildRetryFiles
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteStop

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude LinuxUser.Syscalls Extra Extra.ChildTrack
open Sub.ChildExecPath KernelFrame ReporterStep Extra.KernelStop

/-- Borrow the child's blocked marker entry, perform the actual one-byte copy and restore the
scheduler's selection. Invalid packets and spurious interrupts cannot produce an accepted edge. -/
theorem markerRetryRaw {h s u tid p j t e file answers es} (src : SourceFacts h s)
    (other : tid ≠ pid1) (inside : ¬ Outside s tid) (held : Holds rules tid p (.reporter j) s)
    (old : ReporterState s tid p) (was : s.external.task? tid = some t)
    (wait : t.phase = .blocked e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0))
    (step : Engine.step P s (.resume tid answers) = .next u es) : RawRetry s.external u.external tid t e := by
  by_cases intr : answers.head? = some Answer.interrupt
  · obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp intr
    exact markerInterruptRaw src (fun eq => inside (fun _ _ => .inl eq)) was wait step
  obtain ⟨r,run,rfl⟩ := Resume.resume_cases step
  apply firstRetry was run
  let c : Context := ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩
  let buf := (Engine.syscallArguments e.context).arg2
  let bs : List UserBuffer := [⟨buf.toNat,1⟩]
  let wait_ := Wait.pipeWrite file buf 1 0
  let caller := {t with phase := Task.Phase.syscall e}
  let active := {c with kernel := pipeRetryCaller s.external tid t e}
  have kind := PipeWriter.scalar (file := file) buf 1 0
  have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
  have off := Procs.blocked_off_current src.machine.procs.choose_spec.tasks was wait
  have nr : Engine.syscallNumber e.context = 1 := by
    rcases held.1.2 gate t e wait_ was wait with ⟨_,_,bad⟩ | ⟨_,one,_⟩
    · exact (show Wait.pipeWrite file buf 1 0 ≠ .pause from nofun) bad |>.elim
    · exact one
  have atTask : taskResume? s tid = some (entryView e) := by simp [taskResume?,was,wait,entryView]
  have pkt := markerWriteEntry held old.2.1.2 atTask nr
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
    obtain ⟨fs,vsock,sid⟩ := RetryFiles.body was src.machine rfl ran
    cases shape with
    | died retained exitRow => exact .inr (exitedRetry (c := c) was wait off intr kind ran retained vsock exitRow)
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
        exact .inr (recordedRetry (c := c) was wait off intr quiet ops (fun _ => rfl) ran saved
          spaces fs back vsock sid done_)

theorem markerRetry : MarkerRetry := by
  intro h s w u tid p j t e file answers es inv src other index inside held old was wait step
  have raw := markerRetryRaw src other inside held old was wait step
  obtain ⟨_,_,rfl⟩ := Resume.resume_cases step
  exact retryTargetOfRaw old held was wait rfl raw

theorem issue {h s w tid i mid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (owner : KernelData.UserExecution s.external tid) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (issued : Attempt.run P s owner i = .syscall mid) :
    ∃ site ∈ ChildCases.preExecSites, AtSite s i site :=
  issueOfMarkerRetry markerRetry inv src owner other gate issued

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
