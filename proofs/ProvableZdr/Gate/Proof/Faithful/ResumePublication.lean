import ProvableZdr.Gate.Proof.Faithful.PublicationTransfer
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan

namespace ProvableZdr.Gate.Proof.Frame.Publication
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

private theorem memory_rows {base k u : KernelData} (rows : Rows base k)
    (frame : Procs.MemoryFrame k u) : Rows base u := by
  cases frame
  exact rows.tables rfl rfl

private theorem wait_rows {base} {c last : Context} {target status usage out}
    (prior : Rows base c.kernel) (ran : (Wait4.resume target status usage).run c = .ok (out,last)) :
    Rows base last.kernel := by
  cases Procs.WaitCall.scan ran with
  | unchanged v same => exact same ▸ prior
  | parked blockRun =>
    obtain ⟨_,tid,t,e,_,found,_,eq⟩ := Contracts.Attempt.block_run_frame blockRun
    exact eq ▸ prior.set found _ rfl
  | reaped v caller pid g usage _ _ _ _ copies =>
    let accounted := (c.kernel.reapProcess pid).modifyProcess caller.process
      (fun p => {p with reapedUsage := p.reapedUsage.add usage})
    have kept : Rows base accounted := by
      apply prior.of_views
      · intro id
        have eq := congrArg (Option.map Prod.fst) (reap_task_signalView c.kernel pid id)
        have same : accounted.task? id = (c.kernel.reapProcess pid).task? id := rfl
        rw [same]
        simpa only [Option.map_map,Function.comp_def,taskSignalView] using eq
      · intro q p hit
        obtain ⟨old,was,_,group,leader⟩ := wait4_retained_signals _ _ _ _ _ hit
        exact ⟨old,was,group,leader⟩
    exact memory_rows kept copies

private theorem body_rows {base tid t e wait body} {c mid : Context} {out}
    (gate : GateWait wait) (pick : Resume.ChosenBody tid t e wait body)
    (prior : Rows base c.kernel) (ready : MaskSteps.ReadyRows c.kernel)
    (ran : body.run c = .ok (out,mid)) : Rows base mid.kernel := by
  cases wait <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w with
    | connect => cases pick <;> rename_i eq <;> cases eq <;> exact prior.setter (SetterFrame.VsockCall.resume _ _ ran)
    | send => cases pick <;> rename_i eq <;> cases eq <;> exact (resumeSend _ _ ⟨prior,ready⟩ ran).1
    | receive => cases pick <;> rename_i eq <;> cases eq <;> exact (resumeReceive _ _ ⟨prior,ready⟩ ran).1
  case pipeRead | pipeReadv =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact prior.setter (SetterFrame.PipeIO.interrupt_read _ ran)
    | retry eq => cases eq; exact prior.setter (SetterFrame.PipeIO.resume_read _ _ _ ran)
  case pipeWrite | pipeWritev =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact prior.setter (SetterFrame.PipeIO.interrupt_write _ _ ran)
    | retry eq => cases eq; exact (resumePipeWrite _ _ _ _ ⟨prior,ready⟩ ran).1
  case child =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact prior
    | retry eq => cases eq; exact wait_rows prior ran
  case pause => cases pick <;> rename_i eq <;> cases eq <;> cases ran <;> exact prior
  case sleep =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact prior.setter (SetterFrame.ClockRead.sleep_interrupt _ ran)
    | retry eq => cases eq; exact prior.setter (SetterFrame.ClockRead.sleep_resume _ ran)

private theorem traced {base k u : KernelData} {tid t e wait}
    (prior : Rows base k) (masks : MaskSteps.Rows k) (ready : Files.DeliveryReady k) (socks : OnlyVsockSockets k)
    (row : k.task? tid = some t) (phase : t.phase = .blocked e wait) (gate : GateWait wait)
    (trace : Resume.RetryTrace k u tid t e wait) : Rows base u := by
  cases trace with
  | @intro body c mid out committed es pick src ran rec release =>
    have start : Rows base (Resume.started k tid t e) :=
      (prior.tables (u := {k with current := some tid}) rfl rfl).set row _ rfl
    have initialMasks : MaskSteps.Rows (Resume.started k tid t e) := by
      apply (masks.tables (u := {k with current := some tid}) rfl rfl).set row
      exact ⟨id,(fun _ => by simp [Task.exitWork,phase]),fun _ _ mem _ => mem⟩
    have prepared : Files.DeliveryReady c.kernel := src ▸
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready
    have acted := body_rows gate pick (src ▸ start) ⟨src ▸ initialMasks,prepared⟩ ran
    have license := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.MasksResume
      ProvableZdr.Gate.Proof.MaskSteps.release_ok) gate pick prepared (src ▸ socks) ran
    have recorded : Rows base committed := by
      cases rec with
      | returns tid task value current hit => exact acted.set hit _ rfl
      | blocked | exits => exact acted
    let final := {committed with current := Resume.restoredSelection k committed out}
    have moved : Resume.ReleaseOk wait.references final :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.ReleaseOk.moved) license
        (by cases rec <;> rfl) (by cases rec <;> rfl)
    have order : Resume.ReleaseOk (wait.releaseOrder final.openFileHeld) final := by
      rcases moved with vsock | plain
      · exact .inl vsock
      · exact .inr (fun f mem => plain f
          ((privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.releaseOrder_sub) gate _ mem))
    have quiet := Resume.releaseMany order release
    exact (recorded.tables (u := final) rfl rfl).tables quiet.tasks quiet.processes

/-- A retry may stage SIGPIPE or reap a child, but each published status
still present afterward was already published before this decision. -/
theorem resume_rows {s u : KernelState} {es tid answers} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Rows s.external u.external := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨v,last,body,kernel⟩ := Resume.run_value ran
  change Rows s.external r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  refine Installs.retry_fields (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
    (Q := Rows s.external) (fun g id start count perm kind held => ?_)
    (fun held run => ?_) ⟨.refl _,mi.sockets⟩ body
  · refine ⟨held.1.trans (Quiet.grow g id start count perm kind),?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · unfold withDriverReleaseOnCompletion at run
    have tail := Transfers.run_get_bind run
    split at tail
    rotate_left
    · cases tail
    obtain ⟨value,mid,act,tail⟩ := run_bind_ok tail
    have prior := (Rows.initial mi).tables held.1.tasks held.1.processes
    have masks := (MaskSteps.Rows.of_fields mi.masks).tables held.1.tasks held.1.processes
    have safe := (Handled.of_quiet held.1).ready ready
    have waits := facts.waits.of_tasks held.1.tasks
    obtain ⟨t,e,w,found,phase,_,_,trace⟩ := Resume.resumeStep_trace safe held.2 (waits tid) act
    have done_ := traced prior masks safe held.2 found phase (waits tid _ _ _ found phase) trace
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_,c,sweep,fin⟩ := run_bind_ok tail
      cases fin
      have quiet := Resume.Quiets.driver _ sweep
      exact done_.tables quiet.tasks quiet.processes
    · cases tail; exact done_

end ProvableZdr.Gate.Proof.Frame.Publication
