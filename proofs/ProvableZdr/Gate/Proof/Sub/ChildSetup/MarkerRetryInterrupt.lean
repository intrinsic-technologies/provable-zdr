import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetryResources
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserPrelude LinuxUser.Syscalls Extra Extra.ChildTrack
open Sub.ChildExecPath KernelFrame ReporterStep Extra.KernelStop SealSite.ChildGate

/-- Interrupting the reporter cannot release its descriptor or lose the saved entry.
Adapted from ChildGate.interruptStep. -/
private theorem interruptStep {c : Context} {tid t entry wait file bs count written tail opened id pipe}
    (packet : c.answers = .interrupt :: tail) (row : c.kernel.task? tid = some t)
    (blocked : t.phase = .blocked entry wait) (kind : PipeWriter file wait bs count written) (off : c.kernel.current ≠ some tid)
    (signal : t.signalPending = true) (zero : written = 0) (lookup : c.kernel.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .pipe id) (live : c.kernel.pipe? id = some pipe) (files : PipeFiles file c.kernel) (slot : Slotted c.kernel file) :
    (resumeStep tid).run c = .error (.input .invalid) ∨
      ∃ last, (resumeStep tid).run c = .ok (0,last) ∧ VM.NoKvm last.kernel ∧ Post c.kernel last.kernel tid t entry wait := by
  let caller := {t with phase := Task.Phase.syscall entry}
  let calling := {c.kernel with current := some tid}.setTask tid caller
  let on : Context := {c with kernel := calling, answers := tail}
  let woke := calling.notifyPipeReaders id (Poll.readableMask.setWidth 32)
  have action := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt ProvableZdr.Gate.Proof.Extra.KernelStop.interrupt_body) (c := on) written lookup target live
  have atCall : calling.currentTask? = some caller := by
    change calling.task? tid = some caller
    simp [calling,task?_setTask]
  have seen : woke.currentTask? = some caller := atCall
  have cur : woke.current = some tid := rfl
  have fileFacts : PipeFiles file woke := (files.tables (u := calling) rfl rfl).mapEpolls _
  let value := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt ProvableZdr.Gate.Proof.Extra.KernelStop.writeValue) written
  by_cases ready : pipe.isFull && calling.pipeHasReader id
  · have good : Pipe.interruptWrite file written ⟨calling,tail,c.events,c.failedGrowths,c.cpu⟩ =
        .ok (.returns value,{on with kernel := woke}) := by
      simpa [on,StateT.run,value,woke,ready] using action
    let phase := match Errno.restartCode? value with
      | some code => Task.Phase.interrupted entry code
      | none => .parked (entry.complete value)
    let finished := {caller with phase, restartBlock :=
      if value = Errno.ERESTART_RESTARTBLOCK.result then some wait.restartBlock else caller.restartBlock}
    let after := {woke.setTask tid finished with current := c.kernel.current}
    obtain ⟨released,events,release,clean⟩ := (fileFacts.tables (u := after) rfl rfl).release (wait := wait) (by cases kind <;> rfl)
    obtain ⟨fold,-⟩ := KernelData.releaseOpenFilesChecked_ok release
    let last : Context :=
      {on with kernel := released, events := c.events ++ KernelData.releaseOutputs woke released}
    right
    refine ⟨last,?_,clean,?_⟩
    rotate_left
    · have wake : MarkerResources calling woke := (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources
            ProvableZdr.Gate.Proof.Sub.ChildSetup.pipeResources) (IoFrames.PipeEdit.epolls _ _)
      have active := (start row entry).trans wake
      have was : woke.task? tid = some caller := seen
      have rows : MarkerResources c.kernel after := ((active.trans (MarkerResources.setTask was finished rfl)).trans
        (current _ c.kernel.current))
      have order : wait.releaseOrder after.openFileHeld = [file].filter (fun id => !after.openFileHeld id) := by cases kind <;> rfl
      have eq := release_eq (slot.transfer rows.tables) order release
      change Post c.kernel released tid t entry wait
      rw [eq]
      have hit : after.task? tid = some finished := by change (woke.setTask tid finished).task? tid = _; simp [task?_setTask]
      refine .inr ⟨rows,rfl,rfl,finished,hit,rfl,.inr (.inr ⟨.ERESTARTSYS,?_⟩)⟩
      subst written
      rfl
    cases kind <;> simp [resumeStep,row,blocked,off,waitOperations,packet,signal,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,
      Function.comp_apply,Function.const_apply,readAnswer,set,MonadStateOf.set,StateT.set,
      setKernel,setReleased_eq,getCurrent,getCurrentTask,modifyCurrentTask,modifyKernel,
      get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,liftM,MonadLiftT.monadLift,
      MonadLift.monadLift,StateT.lift,show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = calling from rfl,
      good,seen,cur,caller,last,on]
    <;> erw [fold] <;> rfl
  · have bad : Pipe.interruptWrite file written ⟨calling,tail,c.events,c.failedGrowths,c.cpu⟩ =
        .error (.input .invalid) := by
      simpa [on,StateT.run,ready] using action
    left
    cases kind <;> simp [resumeStep,row,blocked,off,waitOperations,packet,signal,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,
      Function.comp_apply,Function.const_apply,readAnswer,set,MonadStateOf.set,StateT.set,
      setKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
      show ({c.kernel with current := some tid}.setTask tid {t with phase := .syscall entry}) = calling from rfl,bad]


/-- The outer syscall runner uses the direct attempt whenever it returns or reports a
non-growth error. Its final check only consumes the packet and keeps this kernel. -/
theorem first {k tid t answers cpu r} {post : KernelData → Prop} (was : k.task? tid = some t)
    (run : Syscalls.run k answers (resume tid) cpu = .ok r)
    (one : let c : Context := ⟨k,answers,[],some [],cpu⟩
      (∃ why, (resumeStep tid).run c = .error why ∧ ∀ id a n rem, why ≠ .input (.grewStack id a n rem)) ∨
      ∃ last, (resumeStep tid).run c = .ok (0,last) ∧ VM.NoKvm last.kernel ∧ post last.kernel) :
    post r.kernel := by
  let initial : Context := ⟨k,answers,[],none,cpu⟩
  let c : Context := {initial with failedGrowths := some []}
  obtain ⟨v,last,outer,finish⟩ := Resume.run_value run
  change (growingStacks (withDriverReleaseOnCompletion tid (resumeStep tid))).run initial = .ok (v,last) at outer
  rcases one with ⟨why,bad,quiet⟩ | ⟨last_,done_,free,post⟩
  · have failed : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .error why := by
      have hit : c.kernel.task? tid = some t := was
      simp only [withDriverReleaseOnCompletion,StateT.run_bind,StateT.run_get,pure_bind,hit]
      change (resumeStep tid).run c = _ at bad
      rw [bad]; rfl
    have rejected := VM.growingStacks_run_error _ initial _ failed quiet
    cases rejected.symm.trans outer
  · have accepted := VM.growingStacks_run_ok _ initial _ _ (resume_sweep_ok was done_ free)
    cases Option.some.inj (congrArg Except.toOption (accepted.symm.trans outer))
    exact finish ▸ post

theorem interrupt {h s u tid t e file tail es} (src : SourceFacts h s)
    (gate : childExecutable s tid ≠ some 4)
    (was : s.external.task? tid = some t) (wait : t.phase = .blocked e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0))
    (slot : Slotted s.external file)
    (step : Engine.step P s (.resume tid (.interrupt :: tail)) = .next u es) :
    Post s.external u.external tid t e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0) := by
  obtain ⟨r,run,rfl⟩ := Resume.resume_cases step
  apply first (post := fun k => Post s.external k tid t e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0)) was run
  let c : Context := ⟨s.external,.interrupt :: tail,[],some [],Engine.cpuInfo P⟩
  let buf := (Engine.syscallArguments e.context).arg2
  have kind := PipeWriter.scalar (file := file) buf 1 0
  have off := Procs.blocked_off_current src.machine.procs.choose_spec.tasks was wait
  obtain ⟨opened,id,pipe,sp,lookup,target,live,_,_,files,_⟩ :=
    pipe_write_inputs src.machine src.extra.stop was wait (.inr gate) kind .refl
  cases signal : t.signalPending with
  | false =>
    left
    refine ⟨.input .invalid,?_,by intro _ _ _ _ eq; cases eq⟩
    change (resumeStep tid).run c = _
    simp [c,resumeStep,was,wait,off,waitOperations,signal,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,
      Function.comp_apply,Function.const_apply,readAnswer,bind,StateT.bind,
      get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
      throw,throwThe,MonadExceptOf.throw,StateT.lift,set,MonadStateOf.set,StateT.set]
  | true =>
    rcases interruptStep (c := c) rfl was wait kind off signal rfl lookup target live files slot with bad | good
    · exact .inl ⟨_,bad,by intro _ _ _ _ eq; cases eq⟩
    · exact .inr good

end ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetry
