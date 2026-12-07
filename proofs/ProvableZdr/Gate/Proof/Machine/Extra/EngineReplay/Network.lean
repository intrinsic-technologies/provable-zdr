import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SinkPipe
import ProvableZdr.Gate.TraceProofs.EntryEnvironment
import ProvableZdr.Gate.Proof.Network
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Skipped

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A child of PID 1 holds no epoll description: before its exec it holds copies of PID 1's
close-on-exec pipe, socket and file descriptors and its three inherited pipe ends, and after it
the engine's pipes and regular files. -/
private theorem childNotEpoll {j : KernelState} {tid : Tid} (mi : MachineInv j) (other : tid ≠ pid1)
    {fd : Nat} {file : OpenFile} (seen : descriptorFile? j tid fd = some file) (state : Epoll.State) :
    file.target ≠ .epoll state := by
  by_cases image : childExecutable j tid = some 4
  · rcases mi.childFds.engine tid fd file other image seen with stdio | ⟨_,regular | regular,_⟩
    · obtain ⟨_,pipe⟩ := stdio.pipe
      rw [pipe]; nofun
    · rw [regular]; nofun
    · rw [regular]; nofun
  · simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
    obtain ⟨task,row,table,tab,entry,slot,opened⟩ := seen
    obtain ⟨kept,copied⟩ := mi.childFds.gate tid task table fd entry file other row image tab slot opened
    cases flag : entry.closeOnExec
    · obtain ⟨_,pipe⟩ := (kept flag).pipe
      rw [pipe]; nofun
    · exact (copied flag).not_epoll state

/-- A network event changes sockets and the payload of epoll descriptions. A child's descriptor
table, the objects behind its descriptors and every pipe are as before. -/
theorem fileRowsOfNetwork {j u : KernelState} {id event log} {tid : Tid} (source : PipeId)
    (mi : MachineInv j) (other : tid ≠ pid1)
    (step : Engine.step P j (.network id event) = .next u log) : FileRows tid source j u := by
  have view := network_view step
  obtain ⟨tasks,_,_,_,tables,files⟩ := network_child_tables step
  refine ⟨by simp only [KernelData.task?,tasks,KernelData.fileTable?,tables],fun fd => ?_,
    congrArg (fun v : EngineSocketView => v.machine.external.pipe? source) view⟩
  have split (x : KernelState) : descriptorFile? x tid fd =
      (((x.external.task? tid).bind fun t => x.external.fileTable? t.fileTable).bind
        fun table => table.descriptors.get? fd).bind
        fun entry => x.external.openFiles.openFiles.get? entry.openFileId := by
    simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_assoc]
  have «slots» : (((u.external.task? tid).bind fun t => u.external.fileTable? t.fileTable).bind
        fun table => table.descriptors.get? fd) =
      (((j.external.task? tid).bind fun t => j.external.fileTable? t.fileTable).bind
        fun table => table.descriptors.get? fd) := by
    simp only [KernelData.task?,tasks,KernelData.fileTable?,tables]
  cases slot : (((j.external.task? tid).bind fun t => j.external.fileTable? t.fileTable).bind
      fun table => table.descriptors.get? fd) with
  | none => rw [split,split,«slots»,slot]; rfl
  | some entry =>
    have before := split j
    rw [slot,Option.bind_some] at before
    rw [split u,«slots»,slot,Option.bind_some,before]
    have erased := congrArg (fun v : EngineSocketView => v.file entry.openFileId) view
    simp only [engineSocketView] at erased
    cases atU : u.external.openFiles.openFiles.get? entry.openFileId with
    | none =>
      rw [atU,Option.map_none] at erased
      rw [Option.map_eq_none_iff.mp erased.symm]
    | some after =>
      obtain ⟨old,atJ,_,target⟩ := files _ _ atU
      rcases target with ⟨a,b,_,epoll⟩ | target
      · exact (childNotEpoll mi other (before.trans atJ) b epoll).elim
      · rw [atJ,Option.map_some,Option.map_some,target]

/-- A recorded run belongs to a child of PID 1. -/
theorem recordedChild {h j w i q run joint} (inv : Invariant installed h j w)
    (record : Recorded h i q run joint) : run.tid ≠ pid1 := by
  have lo := ((inv.endpoint.refined.attempts.processes i q record.attempt).child run.tid record.channels.1).1
  intro eq
  rw [eq] at lo
  exact Nat.lt_irrefl 1 lo

/-- All state read by the engine's saved context and its pipe observations is
preserved by a network event. The two decision-dependent obligations are explicit. -/
private theorem networkSource {run past j u solo id event log} (mi : MachineInv j) (other : run.tid ≠ pid1)
    (source : NextSource run past j solo) (step : Engine.step P j (.network id event) = .next u log)
    (enabled : ∀ (_ : KernelData.PendingSyscall u.external run.tid) ans next events,
      Engine.step P u (.reply ans) = .next next events → ∃ v es, Engine.step P solo (.reply ans) = .next v es)
    (exit : ∀ last status, run.steps.getLast? = some last →
      past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId status] →
      PendingWork run.tid last.after status → ∀ e : Edge, e.before = u → ChildSink.selected run.tid e = true →
      Engine.step P e.before e.decision = .next e.after e.events → PendingExitStep run last e status) :
    NextSource run past u solo := by
  have view := network_view step
  have tables := (network_child_tables step).1
  have prior {task} (atNew : u.external.task? run.tid = some task) : j.external.task? run.tid = some task := by
    simpa only [KernelData.task?,tables] using atNew
  refine ⟨fun _ row => source.live _ (prior row),?_,enabled,fun _ entry row => source.waits _ entry (prior row),
    fun _ cause row => source.trap _ cause (prior row),?_,fun _ work row => source.exitWork _ work (prior row),exit,
    fun _ row live => (source.sinkPair (prior row) live).jointView view,
    fun _ row live => (source.files _ (prior row) live).joint (fileRowsOfNetwork run.source mi other step)⟩
  · intro t row active; rw [view]; exact source.context _ (prior row) active
  · intro t row user; exact (bytes_of_socket_view view _).trans (source.input _ (prior row) user)

/-- No decision can select an absent task and advance the machine when no idle
notification is queued. This includes an old attempt waiting for a parent wait. -/
theorem absentSource {run past j solo} (gone : j.external.task? run.tid = none)
    (clear : j.external.notifyingChild = none) : NextSource run past j solo := by
  constructor
  any_goals intro t row; rw [gone] at row; contradiction
  any_goals intro t a row; rw [gone] at row; contradiction
  · intro c
    obtain ⟨row,_⟩ := Contracts.Attempt.ref_task c
    rw [gone] at row
    contradiction
  · rintro last status hit paid work ⟨base,d,u,log⟩ rfl selected accepted
    change base.external.notifyingChild = none at clear
    change base.external.task? run.tid = none at gone
    have absent : base.external.taskAt? run.tid = none := by simp [KernelData.taskAt?,gone]
    cases d with
    | schedule id =>
      cases beq_iff_eq.mp selected
      rw [VM.engine_schedule_absent gone] at accepted
      contradiction
    | resume id ans =>
      cases beq_iff_eq.mp selected
      have noBlock : ∀ t, base.external.task? run.tid = some t → ∀ entry w, t.phase ≠ .blocked entry w := by simp [gone]
      rw [VM.engine_resume_notBlocked _ ans noBlock] at accepted
      contradiction
    | run i =>
      have cur : base.external.current = some run.tid := beq_iff_eq.mp selected
      simp [Engine.step,cur,KernelData.userExecution?,absent] at accepted
    | reply answers =>
      have cur : base.external.current = some run.tid := by simpa [ChildSink.selected,clear] using selected
      simp [Engine.step,cur,KernelData.pendingSyscall?,absent,gone] at accepted
    | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => contradiction

/-- All archive, launch and location obligations transport across an accepted network event.
The only per-prefix input concerns the new joint source of the current attempt. -/
theorem networkStep {h j id ev u log} (mi : MachineInv j) (held : EngineReplay h j)
    (step : Engine.step P j (.network id ev) = .next u log)
    (current : ∀ {i q run joint past solo}, Recorded h i q run joint → Current h i q run.tid →
      NextSource run past j solo → NextSource run past u solo) :
    EngineReplay (h ++ [⟨j,.network id ev,u,log⟩]) u := by
  let e := Edge.mk j (.network id ev) u log
  have quiet := network_no_events mi.sockets step
  have mon := (network_observations (h := h) (network_silent step quiet) quiet).2
  obtain ⟨tasks,spaces,_⟩ := network_child_tables step
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  apply skippedStepAt (e := e) held attempts active
  · rw [outstandingChild_snoc]
    rfl
  · intro i q _
    apply skippedObserverAt
    · intro tid; rfl
    · intro tid
      apply noDeliveryOfRows quiet
      · simp only [e,KernelData.task?,tasks]
      · exact congrArg (fun v : EngineSocketView => v.machine.external.process? tid.toProcessId) (network_view step)
    · intro tid; rfl
    · intro tid _; rfl
  · intro tid; simp only [KernelData.task?,tasks,e]
  · intro tid
    exact unkilled_congr (congrArg (fun v : EngineSocketView => v.machine.external.process? tid.toProcessId)
      (network_view step))
  · exact childExecutable_congr tasks spaces
  · exact current

/-- From the old replay plus the accepted edge, only a saved syscall's enabled
answers and an outstanding exit's next selected stage can read network-sensitive state. -/
theorem networkStepOfSources {h j id ev u log} (mi : MachineInv j) (held : EngineReplay h j)
    (step : Engine.step P j (.network id ev) = .next u log)
    (child : ∀ {i q run joint}, Recorded h i q run joint → run.tid ≠ pid1)
    (pending : ∀ {i q run joint past solo t entry}, Recorded h i q run joint → Current h i q run.tid →
      NextSource run past j solo → j.external.task? run.tid = some t → t.phase = .syscall entry →
      ∀ (_ : KernelData.PendingSyscall u.external run.tid) ans v events,
        Engine.step P u (.reply ans) = .next v events → ∃ next es, Engine.step P solo (.reply ans) = .next next es)
    (exiting : ∀ {i q run joint past solo t work}, Recorded h i q run joint → Current h i q run.tid →
      NextSource run past j solo → j.external.task? run.tid = some t → t.phase = .exiting work →
      ∀ last status, run.steps.getLast? = some last →
        past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId status] →
        PendingWork run.tid last.after status →
        ∀ e : Edge, e.before = u → ChildSink.selected run.tid e = true →
          Engine.step P e.before e.decision = .next e.after e.events → PendingExitStep run last e status) :
    EngineReplay (h ++ [⟨j,.network id ev,u,log⟩]) u := by
  have view := network_view step
  have tables := (network_child_tables step).1
  have notified : u.external.notifyingChild = j.external.notifyingChild :=
    congrArg (fun v : EngineSocketView => v.machine.external.notifyingChild) view
  obtain ⟨_,procs⟩ := mi.procs
  apply networkStep mi held step
  intro i q run joint past solo record current source
  have nextRow : u.external.task? run.tid = j.external.task? run.tid := by simp only [KernelData.task?,tables]
  apply networkSource mi (child record) source step
  · intro c
    obtain ⟨row,ph,_⟩ := Contracts.Attempt.ref_task c
    exact pending record current source (nextRow ▸ row) ph c
  · cases old : j.external.task? run.tid with
    | none => exact (absentSource (solo := solo) (nextRow.trans old) (notified.trans procs.noNotification)).paid
    | some t =>
      cases work : t.exitWork with
      | none =>
        intro last code _ paid
        have seen : Event.exit run.tid.toProcessId code ∈ past.flatMap Edge.events := by simp [paid]
        obtain ⟨edge,member,hit⟩ := List.mem_flatMap.mp seen
        exact nomatch List.findSome?_eq_none_iff.mp (source.live t old work edge member) _ hit
      | some w =>
        have phase : t.phase = .exiting w := by
          cases ph : t.phase <;> simp [Task.exitWork,ph] at work
          cases work; rfl
        exact exiting record current source old phase

/-- The only registers a switch to an exiting thread can inspect belong to an
outgoing user thread. They are part of the socket-erased machine. -/
private def exitSwitch (s : KernelState) (tid : Tid) : Prop :=
  match s.external.current with
  | none => True
  | some other => other = tid ∨ ∃ peer, s.external.task? other = some peer ∧
      match peer.phase with
      | .user => (Machine.ThreadContext.capture s).inShadow = false ∧ Machine.debugPending s = false ∧ s.CPL = 3
      | .starting .. | .exiting _ | .exec => True
      | _ => False

private theorem exitSwitch_iff {j tid t work} (clear : j.external.notifyingChild = none)
    (found : j.external.task? tid = some t) (phase : t.phase = .exiting work) :
    (∃ u ev, Engine.step P j (.schedule tid) = .next u ev) ↔ exitSwitch (engineSocketView j).machine tid := by
  change _ ↔ exitSwitch j tid
  unfold exitSwitch
  obtain ⟨ref,registered,target⟩ := taskAt?_of_task? found
  have workFound : t.exitWork = some work := by simp [Task.exitWork,phase]
  cases active : j.external.current with
  | none => simp [VM.engine_schedule_exiting j tid t work active clear found phase]
  | some other =>
    simp only [Engine.step,active,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false]
    unfold Engine.schedule
    by_cases same : other = tid
    · subst other; simp [registered,target,active,phase]
    · cases existsPeer : j.external.task? other with
      | none => simp [registered,target,active,same,phase,existsPeer]
      | some peer =>
        cases running : peer.phase <;> simp [registered,target,active,same,phase,existsPeer,running,workFound]
        by_cases shadow : (Machine.ThreadContext.capture j).inShadow = true
        · simp [shadow]
        by_cases debug : Machine.debugPending j = true
        · simp [shadow,debug]
        by_cases ring : j.CPL = 3 <;> simp [shadow,debug,ring]

/-- A selected, preemptible user peer can always schedule the exiting child.
The old replay can use this decision to recover its last output and group status. -/
theorem scheduleExitingFromPeer {j : KernelState} {tid t work peer parent}
    (clear : j.external.notifyingChild = none) (row : j.external.task? tid = some t)
    (phase : t.phase = .exiting work) (selected : j.external.current = some peer)
    (different : peer ≠ tid) (found : j.external.task? peer = some parent) (user : parent.phase = .user)
    (shadow : (Machine.ThreadContext.capture j).inShadow = false) (debug : Machine.debugPending j = false)
    (ring : j.CPL = 3) : ∃ u es, Engine.step P j (.schedule tid) = .next u es := by
  apply (exitSwitch_iff clear row phase).mpr
  change exitSwitch j tid
  simp only [exitSwitch,selected,different,false_or]
  exact ⟨parent,found,by simpa only [user] using And.intro shadow (And.intro debug ring)⟩

/-- A network event preserves the replay when the selected child has no pending reply.
For a solo-paid exit, any enabled subsequent child edge must schedule the child.
The same schedule at the old source therefore exposes the saved sink and status. -/
theorem networkWithoutPendingReply {h j id ev u log} (mi : MachineInv j) (held : EngineReplay h j)
    (child : ∀ {i q run joint}, Recorded h i q run joint → run.tid ≠ pid1)
    (noReply : ∀ tid t, outstandingChild h = some tid → j.external.current = some tid →
      j.external.task? tid = some t → (∀ entry, t.phase ≠ .syscall entry) ∧ ∀ work, t.phase ≠ .exiting work)
    (step : Engine.step P j (.network id ev) = .next u log) :
    EngineReplay (h ++ [⟨j,.network id ev,u,log⟩]) u := by
  have view := network_view step
  have sel : u.external.current = j.external.current :=
    congrArg (fun v : EngineSocketView => v.machine.external.current) view
  obtain ⟨_,procs⟩ := mi.procs
  have clear : u.external.notifyingChild = none :=
    (congrArg (fun v : EngineSocketView => v.machine.external.notifyingChild) view).trans procs.noNotification
  apply networkStepOfSources mi held step child
  · intro i q run joint past solo t entry _ current _ row ph caller
    exact ((noReply run.tid t current.2.1 (sel.symm.trans caller.selected) row).1 entry ph).elim
  · intro i q run joint past solo t work _ current source row ph last status seen paid workAt e atU picked actual
    obtain ⟨before,decision,after,events⟩ := e
    change before = u at atU
    subst before
    have atNew : u.external.task? run.tid = some t := by simpa only [KernelData.task?,(network_child_tables step).1] using row
    rcases selected_exiting atNew ph (fun _ _ _ => by simp [clear]) picked actual with schedule | ⟨_,_,on⟩
    · change decision = .schedule run.tid at schedule
      subst decision
      have enabled := (exitSwitch_iff clear atNew ph).mp ⟨after,events,actual⟩
      rw [view] at enabled
      obtain ⟨probe,es,sched⟩ := (exitSwitch_iff procs.noNotification row ph).mpr enabled
      have saved := source.paid last status seen paid workAt ⟨j,.schedule run.tid,probe,es⟩ rfl
        (by simp [ChildSink.selected]) sched
      refine ⟨(bytes_of_socket_view view run.sink).trans saved.sink,.work atNew ph (fun _ => nofun),?_⟩
      intro other w hit phase
      have old : j.external.task? run.tid = some other := by simpa only [KernelData.task?,(network_child_tables step).1] using hit
      obtain ⟨code,committed⟩ := saved.work other w old phase
      have group : u.external.process? other.process = j.external.process? other.process :=
        congrArg (fun v : EngineSocketView => v.machine.external.process? other.process) view
      exact ⟨code,group ▸ committed⟩
    · exact ((noReply run.tid t current.2.1 (sel.symm.trans on) row).2 work ph).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay
