import ProvableZdr.Gate.Proof.Sub.PreExec.ReporterHistory
import ProvableZdr.Gate.Proof.Sub.PreExec.NormalAt

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack ChildExecPath KernelFrame ReporterStep

/-- Raw PID-1 handlers preserve the reporter's restorable registers while the
child is outstanding. The source and target rows contain no setup-only stack words. -/
def ParentCallStored : Prop :=
  ∀ {h s w tid answers r}, Invariant installed h s w → SourceFacts h s → outstandingChild h = some tid →
    tid ≠ pid1 → SwitchContext.StoredRows s tid s.external → ∀ call : KernelData.PendingSyscall s.external pid1,
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    SwitchContext.StoredRows s tid r.kernel

def ParentResumeStored : Prop :=
  ∀ {h s u answers es tid}, SourceFacts h s → tid ≠ pid1 → SwitchContext.StoredRows s tid s.external →
    Engine.step P s (.resume pid1 answers) = .next u es → SwitchContext.StoredRows s tid u.external

private theorem complete_parent {s u tid r es} (before : SwitchContext.ThreadRows s s tid) (other : tid ≠ pid1)
    (saved : SwitchContext.StoredRows s tid r.kernel) (ready : Files.DeliveryReady r.kernel)
    (unreg : ∀ t, r.kernel.task? pid1 = some t → t.rseq = none)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp) (noExec : ∀ ip sp, r.outcome ≠ .executes ip sp)
    (step : Engine.completeSyscall P s pid1 r = .next u es) : SwitchContext.ThreadRows s u tid := by
  have idle {k : KernelData} (rows : SwitchContext.StoredRows s tid k) (off : k.current = none) :
      SwitchContext.ThreadRows s {s with external := k} tid :=
    .inactive before.cpu before.setup rows (fun _ _ eq => nomatch off.symm.trans eq)
  cases out : r.outcome with
  | returns val =>
    obtain ⟨call,delivery⟩ := returning_delivery out step
    obtain ⟨_,row,_⟩ := pendingSyscall_lookup call
    let resumed := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry val)
    have live : SwitchContext.ThreadRows s resumed tid :=
      before.install saved call.task _ call.selected (fun eq => (other eq.symm).elim)
    have ok : Files.DeliveryReady resumed.external := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Schedule
      ProvableZdr.Gate.Proof.Extra.KernelStop.ready_set) ready row rfl
    apply live.delivery (intr := none) (fun _ _ eq => nomatch eq) ok _ delivery
    intro t hit
    change (r.kernel.setTask pid1 {call.task with phase := .user}).task? pid1 = some t at hit
    simp only [task?_setTask,ite_true,Option.some.injEq] at hit
    subst t
    exact unreg call.task row
  | executes ip sp => exact (noExec ip sp out).elim
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | blocked =>
    have refreshed : SwitchContext.StoredRows s tid (Rseq.scheduleRefreshFor r.kernel pid1) :=
      (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContexts
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContext.phase_stored)
        (PhaseFrame.modify r.kernel pid1 Rseq.scheduleRefresh (fun _ _ => rfl)) saved
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at step
    repeat' first | contradiction | (cases step; first | exact idle saved rfl | exact idle refreshed rfl) | split at step
  | exits =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i gone
    cases step
    apply idle saved
    cases cur : r.kernel.current <;> first | rfl | simp [cur] at gone

private theorem of_parent_memory {s u tid p j t} (old : ReporterState s tid p)
    (mi : MachineInv s) (other : tid ≠ pid1) (held : Holds rules tid p (.reporter j) s)
    (normal : ∀ t e, s.external.task? tid = some t → t.phase ≠ .interrupted e Syscalls.Errno.ERESTART_RESTARTBLOCK)
    (mem : ParentFileMemory s.external u.external) (cpu : SwitchContext.ThreadRows s u tid)
    (present : u.external.task? tid = some t) : ReporterState u tid p := by
  have physical := old.operands.1
  have reads a := mem.task_read mi.peerPages.2 other physical.memory old.pages.regions old.pages.mapped present a
  obtain ⟨stack,session,saved⟩ := context_operands held (fun _ hr => cpu.context hr) (fun _ _ a => reads a)
    normal physical.stack physical.session old.operands.2
  exact ⟨⟨⟨mem.fork_memory mi.peerPages.2 other old.pages.regions old.pages.mapped physical.memory,
    cpu.processor,stack,session⟩,saved⟩,old.pages.fileFrame physical.memory mi.peerPages.2 other mem⟩

theorem ReporterState.parent_reply_at {h s w u tid p j ans es} (old : ReporterState s tid p)
    (raw : ParentCallStored) (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (held : Holds rules tid p (.reporter j) s)
    (parent : s.external.current = some pid1) (step : Engine.step P s (.reply ans) = .next u es) (normal : NormalAt s tid) :
    Outside u tid ∨ ReporterState u tid p ∧ NormalAt u tid := by
  cases hit : u.external.task? tid with
  | none => exact .inl (fun _ found => by rw [hit] at found; contradiction)
  | some t =>
    cases KernelFrame.reply src.machine step with
    | @syscall id call r pending ran done_ =>
      cases Option.some.inj (parent.symm.trans call.selected)
      let mem := ParentFileMemory.complete src.machine call pending ran done_ (parent_handler_memory inv src index call ran)
      obtain ⟨_,was,_⟩ := (mem.pages src.machine.peerPages.2).tasks _ _ hit
      have before := SwitchContext.ThreadRows.source old.operands.1.cpu was
      obtain ⟨⟨_,ready,restores⟩,executes⟩ := KernelFrame.handlerKept src.machine pending ran
      have cpu := complete_parent before other (raw inv src index other before.stored call ran) ready
        (handler_unregistered src.machine call ran pid1) restores (executes rfl) done_
      exact .inr ⟨of_parent_memory old src.machine other held normal mem cpu hit,normal.stored cpu.stored⟩
    | @exit id task work r selected found phase =>
      cases Option.some.inj (parent.symm.trans selected)
      obtain ⟨t,row,_,alive,_⟩ := src.machine.pid1.pid1Process.task
      cases Option.some.inj (row.symm.trans found)
      simp [Task.exitWork,phase] at alive
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

theorem ReporterState.parent_resume_at {h s u tid p j ans es} (old : ReporterState s tid p)
    (raw : ParentResumeStored) (src : SourceFacts h s) (other : tid ≠ pid1)
    (held : Holds rules tid p (.reporter j) s)
    (step : Engine.step P s (.resume pid1 ans) = .next u es) (normal : NormalAt s tid) :
    Outside u tid ∨ ReporterState u tid p ∧ NormalAt u tid := by
  cases hit : u.external.task? tid with
  | none => exact .inl (fun _ found => by rw [hit] at found; contradiction)
  | some t =>
    let mem := ParentFileMemory.of_parent (parent_resume_memory src.machine (src.extra.prefixData src.machine) step)
    obtain ⟨_,_,_,_,_,_,_,_,_,history,_,_⟩ := (KernelFrame.resume src.machine step).trace
    obtain ⟨_,was,_⟩ := history.others _ _ other hit
    have before := SwitchContext.ThreadRows.source old.operands.1.cpu was
    obtain ⟨r,_,eq⟩ := Resume.resume_cases step
    have kept := raw src other before.stored step
    apply Or.inr (And.intro (of_parent_memory old src.machine other held normal mem ?_ hit) (normal.stored kept))
    refine ⟨eq ▸ before.cpu.external _,eq ▸ before.setup.external _,kept,?_⟩
    intro task found user current
    obtain ⟨prev,row,_,phase,_⟩ := history.tasks _ _ found
    obtain ⟨ready,regs⟩ := before.live _ row (phase user) (history.current _ current)
    rw [eq]
    exact ⟨EngineProjection.ready_replaceKernel s r.kernel 0 true ready,regs⟩

end ProvableZdr.Gate.Proof.Sub.PreExec
