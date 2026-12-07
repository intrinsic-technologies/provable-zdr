import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsCore
import ProvableZdr.Gate.Proof.Machine.ParentReadFirst
import ProvableZdr.Gate.Proof.Sub.KfFields.CallReferences
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame ForkHistory Extra.KernelStop

/-- The open-file ID in the wait belongs to PID 1's own descriptor table. -/
def OwnSlot (k : KernelData) (task : Task) (file : OpenFileId) : Prop :=
  ∃ table fd desc, k.fileTable? task.fileTable = some table ∧ table.descriptors.get? fd = some desc ∧ desc.openFileId = file

def InWait (t : Task) (e : SyscallEntry) (it : SocketTransfer) :=
  t.phase = .blocked e (.socket (.vsock (.receive it))) ∨ t.phase = .blocked e (.socket (.vsock (.send it)))

def OwnsWait (k : KernelData) : Prop :=
  ∀ {t e it}, k.task? pid1 = some t → InWait t e it → OwnSlot k t it.file

theorem OwnSlot.forth {k u : KernelData} (frame : Pid1FdsEq k u) {t t' file}
    (before : k.task? pid1 = some t) (after_ : u.task? pid1 = some t') (held : OwnSlot k t file) :
    OwnSlot u t' file := by
  obtain ⟨table,fd,d,row,entry,id⟩ := held
  obtain ⟨next,found,same,_⟩ := frame.task _ before
  cases Option.some.inj (found.symm.trans after_)
  obtain ⟨tbl,table',«slots»,_⟩ := frame.table _ _ before row
  exact ⟨tbl,fd,d,same ▸ table',«slots» ▸ entry,id⟩

theorem OwnsWait.of_kept {k u : KernelData} (old : OwnsWait k)
    («slots» : Pid1FdsEq k u) (waits : Coverage.WaitsKept k u) : OwnsWait u := by
  rintro t e it found (recv | send)
  · obtain ⟨b,was,phase⟩ := waits pid1 e _ ⟨t,found,recv⟩
    exact OwnSlot.forth «slots» was found (old was (.inl phase))
  · obtain ⟨b,was,phase⟩ := waits pid1 e _ ⟨t,found,send⟩
    exact OwnSlot.forth «slots» was found (old was (.inr phase))

/-- Newly parked scalar reads resolve the receive iterator in the issuing
task's table, through stack-growth retries and the optional completion refresh. -/
theorem read_reply {s u : KernelState} {answers es r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 0)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) (blocked : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : OwnsWait u.external := by
  have selected := (pendingSyscall_lookup call).1
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have listed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by rw [number]; decide
  obtain ⟨handler,normal⟩ := Handlers.closed ready mi.sockets (ChildCases.callerTargets mi call)
    (ChildCases.ioctlSite mi call) listed ran
  have raw : OwnsWait r.kernel := by
    rw [number] at ran
    obtain ⟨ctx,table,desc,tables,tabled,slot,effect⟩ :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ParentReadFirst ProvableZdr.Gate.Proof.read_dispatch_parks)
        (ChildCases.callerTargets mi call) mi.sockets ran blocked
    have current := tables.current.trans selected
    intro t e it found waiting
    rcases effect with ⟨tid,b,en,w,chosen,row,phase,pipe,update⟩ | ⟨iter,name,effect⟩
    · cases Option.some.inj (current.symm.trans chosen)
      rw [update,task?_setTask,ite_eq_left rfl] at found
      cases found
      rcases pipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rcases waiting with h | h <;> cases h
    · cases effect with
      | @blocked tid b en chosen row phase update =>
        cases Option.some.inj (current.symm.trans chosen)
        rw [update,task?_setTask,ite_eq_left rfl] at found
        cases found
        rcases waiting with read | write
        · cases read
          exact ⟨table,_,desc,by rw [update]; change ctx.kernel.fileTable? b.fileTable = some table; simpa only [KernelData.currentFileTable?,KernelData.currentTask?,current,row,Option.bind_some] using tabled,slot,name.symm⟩
        · cases write
  have quiet := ScheduleRows.complete (handler.ready ready) normal.1 done_
  have task := ChildKept.complete (handler.ready ready) normal.1 done_
  rintro t e it found wait
  obtain ⟨b,was,kept⟩ := task.tasks pid1 t found
  have same (w : Wait) (ph : t.phase = .blocked e w) : b.phase = .blocked e w := by
    obtain ⟨prev,prior,before⟩ := quiet.waits pid1 e w ⟨t,found,ph⟩
    cases Option.some.inj (prior.symm.trans was)
    exact before
  obtain ⟨table,fd,d,row,slot,id⟩ := raw was (wait.imp (same _) (same _))
  exact ⟨table,fd,d,by simpa only [KernelData.fileTable?,quiet.tables,kept.2.1] using row,slot,id⟩

theorem resume {s u es tid answers} (mi : MachineInv s) (old : OwnsWait s.external)
    (step : Engine.step P s (.resume tid answers) = .next u es) : OwnsWait u.external := by
  intro t e it found wait
  have frame := KernelFrame.resume mi step
  have move {b file} (was : s.external.task? pid1 = some b) (prior : OwnSlot s.external b file) :
      OwnSlot u.external t file := by
    obtain ⟨_,_,actor,_,_,_,_,before,_,history,_,_⟩ := frame.trace
    have same : t.fileTable = b.fileTable := by
      by_cases active : pid1 = tid
      · subst tid
        cases Option.some.inj (before.symm.trans was)
        exact (history.self t found).2.1
      · obtain ⟨prev,hit,kept⟩ := history.others pid1 t active found
        cases Option.some.inj (was.symm.trans hit)
        exact kept.2.1
    simpa only [OwnSlot,KernelData.fileTable?,frame.passive.tables,same] using prior
  by_cases active : tid = pid1
  · subst tid
    obtain ⟨_,_,actor,entry,w,_,_,was,ph,_,_,_⟩ := (KernelFrame.resume mi step).trace
    rcases wait with recv | send
    all_goals
      first
        | have ref := (pid1_retry_references mi was ph step found recv).2 false
        | have ref := (pid1_retry_references mi was ph step found send).2 true
      obtain ⟨origin,id,kind⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.CallReferences
        ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors.session_of_file) ref
      exact id ▸ move was (old was (kind.imp (fun eq => ph.trans (congrArg _ eq)) (fun eq => ph.trans (congrArg _ eq))))
  · rcases wait with recv | send
    · obtain ⟨_,⟨b,was,ph⟩,chg⟩ := (KernelFrame.resume mi step).passive.waits pid1 e
        (.socket (.vsock (.receive it))) (Ne.symm active) ⟨t,found,recv⟩
      cases chg
      exact move was (old was (.inl ph))
    · obtain ⟨_,⟨b,was,ph⟩,chg⟩ := (KernelFrame.resume mi step).passive.waits pid1 e
        (.socket (.vsock (.send it))) (Ne.symm active) ⟨t,found,send⟩
      cases chg
      exact move was (old was (.inr ph))

/-- All non-reply steps of the archive have a table frame. A newly created
or changed wait can only come from a reply or the reference-preserving retry. -/
theorem of_replies {h s} (reached : Reached installed h s) (sources : ∀ e ∈ h, MachineInv e.before)
    (replies : ∀ e ∈ h, ∀ ans, e.decision = .reply ans → OwnsWait e.before.external → OwnsWait e.after.external) :
    OwnsWait s.external := by
  induction reached with
  | boot b loaded =>
    obtain ⟨_,t,found,user⟩ := boot_pid1_process loaded
    rintro b e it hit (read | write) <;> cases Option.some.inj (found.symm.trans hit) <;> rw [user] at * <;> contradiction
  | @snoc h k d u es _ step ih =>
    let edge := Edge.mk k d u es
    have member : edge ∈ h ++ [edge] := by simp
    have mi := sources edge member
    have old : OwnsWait k.external := ih (fun x mem => sources x (List.mem_append_left _ mem))
      (fun x mem => replies x (List.mem_append_left _ mem))
    intro t e it found phase
    cases d with
    | reply ans => exact replies edge member ans rfl old found phase
    | run inputs => exact OwnsWait.of_kept old (Pid1FdsEq.TablesOpenEq.run mi step).toPid1FdsEq (Coverage.WaitsKept.run mi step) found phase
    | schedule tid =>
      have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      exact OwnsWait.of_kept old (Pid1FdsEq.TablesOpenEq.schedule ready step).toPid1FdsEq
        (ScheduleRows.schedule ready step).waits found phase
    | resume tid ans => exact resume mi old step found phase
    | network id ev => exact OwnsWait.of_kept old (Pid1FdsEq.pid1FdsEq_network step) (Coverage.WaitsKept.network step) found phase
    | trigger id ans => rw [VM.engine_trigger_unarmed id ans mi.timers.unarmed] at step; contradiction
    | externalPipeEnd _ => external_pipe_end
    | reapExternal pid =>
      obtain ⟨_,facts⟩ := mi.procs
      rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
      contradiction

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
