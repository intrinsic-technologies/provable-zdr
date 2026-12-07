import ProvableZdr.Gate.Proof.Sub.SealSite.ChildParentCall
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildParentRetry
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildParentComplete
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildReporterTrace

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath KernelFrame CallSetup ReporterStep

private def observed (s : KernelState) (tid : Tid) : ParentRows.Observations :=
  ⟨SwitchContext.StoredContext s tid, SwitchContext.StoredEntry s tid,
    fun e code => SwitchContext.StoredEntry s tid e ∧ ∃ t, s.external.task? tid = some t ∧ t.phase = .interrupted e code⟩

private theorem observed_iff {s tid k} : ParentRows.Rows (observed s tid) tid k ↔ SwitchContext.StoredRows s tid k := by
  have same (p : Task.Phase) : (observed s tid).phase p = SwitchContext.StoredPhase s tid p := by cases p <;> rfl
  simp only [ParentRows.Rows,SwitchContext.StoredRows,same]

private theorem parentFrame {s u tid p j t} (mi : MachineInv s) (other : tid ≠ pid1)
    (old : ReporterState s tid p) (held : Holds rules tid p (.reporter j) s)
    (files : ParentFileMemory s.external u.external) (row : u.external.task? tid = some t)
    (contexts : SwitchContext.ThreadRows s u tid) : ReporterState u tid p := by
  obtain ⟨space,⟨frame,saved⟩,normal⟩ := old
  have reads := files.task_read mi.peerPages.2 other frame.memory space.regions space.mapped row
  obtain ⟨stack,session,args⟩ := context_operands held (fun _ hr => contexts.context hr)
    (fun _ _ => reads) normal frame.stack frame.session saved
  refine ⟨space.fileFrame frame.memory mi.peerPages.2 other files,
    ⟨⟨files.fork_memory mi.peerPages.2 other space.regions space.mapped frame.memory,contexts.processor,stack,session⟩,args⟩,?_⟩
  intro b e found ph
  have stored := contexts.stored _ found
  rw [ph] at stored
  obtain ⟨prior,was,interrupted⟩ := stored.2
  exact normal prior e was interrupted

theorem reporterParentReply {h s w u tid p j a es} (old : ReporterState s tid p)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (held : Holds rules tid p (.reporter j) s)
    (parent : s.external.current = some pid1) (step : Engine.step P s (.reply a) = .next u es) :
    Outside u tid ∨ ReporterState u tid p := by
  cases target : u.external.task? tid with
  | none => exact .inl (fun _ hit => by rw [target] at hit; contradiction)
  | some t =>
    cases KernelFrame.reply src.machine step with
    | @syscall id call r pending ran done_ =>
      cases Option.some.inj (parent.symm.trans call.selected)
      let files := ParentFileMemory.complete src.machine call pending ran done_ (parent_handler_memory inv src index call ran)
      obtain ⟨_,was,_⟩ := (files.pages src.machine.peerPages.2).tasks _ _ target
      have initial := SwitchContext.ThreadRows.source old.2.1.1.cpu was
      have stored := ParentRows.stored_parent_call inv src index other (observed_iff.mpr initial.stored) call ran
      obtain ⟨⟨_,ready,restores⟩,executes⟩ := KernelFrame.handlerKept src.machine pending ran
      exact .inr (parentFrame src.machine other old held files target (SwitchContext.thread_parent_complete initial
        (observed_iff.mp stored) ready (handler_unregistered src.machine call ran pid1) restores (executes rfl) done_))
    | @exit id task work r selected found phase =>
      cases Option.some.inj (parent.symm.trans selected)
      obtain ⟨_,first,_,alive,_⟩ := src.machine.pid1.pid1Process.task
      cases Option.some.inj (first.symm.trans found)
      simp [Task.exitWork,phase] at alive
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

theorem reporterParentResume {h s u tid p j a es} (old : ReporterState s tid p)
    (src : SourceFacts h s) (other : tid ≠ pid1) (held : Holds rules tid p (.reporter j) s)
    (step : Engine.step P s (.resume pid1 a) = .next u es) : Outside u tid ∨ ReporterState u tid p := by
  cases target : u.external.task? tid with
  | none => exact .inl (fun _ hit => by rw [target] at hit; contradiction)
  | some t =>
    let files := parent_resume_memory src.machine (src.extra.prefixData src.machine) step
    obtain ⟨_,_,_,_,_,_,_,_,_,history,_,_⟩ := (KernelFrame.resume src.machine step).trace
    obtain ⟨_,was,_⟩ := history.others _ _ other target
    have initial := SwitchContext.ThreadRows.source old.2.1.1.cpu was
    obtain ⟨r,_,eq⟩ := Resume.resume_cases step
    apply Or.inr
    apply parentFrame src.machine other old held (.of_parent files) target
    refine ⟨eq ▸ initial.cpu.external _,eq ▸ initial.setup.external _,observed_iff.mp
      (ParentRows.stored_parent_resume src.machine other (observed_iff.mpr initial.stored) step),?_⟩
    intro task hit user current
    obtain ⟨prev,row,_,phase,_⟩ := history.tasks _ _ hit
    obtain ⟨ready,regs⟩ := initial.live _ row (phase user) (history.current _ current)
    rw [eq]
    exact ⟨EngineProjection.ready_replaceKernel s r.kernel 0 true ready,regs⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
