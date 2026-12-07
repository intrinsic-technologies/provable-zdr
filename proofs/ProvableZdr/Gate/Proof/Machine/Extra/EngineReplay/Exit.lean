import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Steps
import ProvableZdr.Gate.Proof.Machine.ProcessExitNotify

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection LinuxUser.Syscalls

private theorem onlyInitPeer {s tid t id other} (mi : MachineInv s) (child : tid ≠ pid1)
    (found : s.external.task? tid = some t) (different : id ≠ tid)
    (peer : s.external.task? id = some other) : id = pid1 := by
  obtain ⟨_,f⟩ := mi.procs
  have tracked := (f.domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (Option.isSome_of_eq_some found))).resolve_left child
  rcases f.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some peer))
    with parent | same
  · exact parent
  · exact (different (Option.some.inj (same.trans tracked.symm))).elim

/-- The parent, process identity and single-threadedness for the notification
stage follow from the reached process tables. Only its committed status is read. -/
theorem lastThreadOfProcs {k tid t status tracked} (f : Procs.Facts k tracked) (child : tid ≠ pid1)
    (found : k.task? tid = some t)
    (committed : ((k.process? t.process).bind (·.groupExit)).getD status = status) :
    LastChildThread k tid t status := by
  have leader := f.leaders tid t found
  obtain ⟨p,group⟩ := Procs.row_process f.tasks found
  apply LastChildThread.of_private_group leader (fun eq => child (congrArg ProcessId.leaderTid (leader.symm.trans eq)))
    group (by simpa only [group,Option.bind_some] using committed)
  · intro pid p row
    by_cases init : pid = .namespaceInit
    · subst pid
      simp [f.initParent p row]
    · rw [f.parents _ _ row init]
      exact fun eq => child (Option.some.inj eq).symm
  · intro id task row same
    exact congrArg ProcessId.leaderTid ((f.leaders id task row).symm.trans (same.trans leader))

theorem lastThread {s tid t status} (mi : MachineInv s) (child : tid ≠ pid1)
    (found : s.external.task? tid = some t)
    (committed : ((s.external.process? t.process).bind (·.groupExit)).getD status = status) :
    LastChildThread s.external tid t status := by
  obtain ⟨_,facts⟩ := mi.procs
  exact lastThreadOfProcs facts child found committed

private theorem retireBacking (k : KernelData) (tid : Tid) (pid : ProcessId) :
    (retireExitTask k tid pid).backing = k.backing := by
  have signal : (k.retireSignalTarget pid tid).backing = k.backing := by
    unfold KernelData.retireSignalTarget
    split <;> rfl
  have leader (v : KernelData) : (v.rememberLeader pid).backing = v.backing := by
    unfold KernelData.rememberLeader
    split <;> rfl
  unfold retireExitTask
  split
  · exact (leader _).trans signal
  · exact signal

/-- At the last child thread the gate's SIGCHLD disposition permits immediate publication.
The empty packet returns the committed status, and every nonempty packet is rejected. -/
theorem notificationOnly {s tid t work} (mi : MachineInv s) (child : tid ≠ pid1)
    (current : s.external.current = some tid) (found : s.external.task? tid = some t)
    (phase : t.phase = .exiting work) (stage : work.stage = .notify)
    (committed : ((s.external.process? t.process).bind (·.groupExit)).getD work.status = work.status) :
    ∃ u, u.external.task? tid = none ∧ u.external.notifyingChild = none ∧ ∀ answers, Engine.step P s (.reply answers) = if answers = [] then
      .next u [.exit tid.toProcessId work.status] else .reject := by
  obtain ⟨_,f⟩ := mi.procs
  have last := lastThread mi child found committed
  let retired := retireExitTask s.external tid tid.toProcessId
  obtain ⟨g,group⟩ := Procs.row_process f.tasks found
  have r : Procs.Retirement s.external retired tid :=
    Procs.Retirement.retire _ _ t g found (last.identity ▸ group)
  have other : tid.toProcessId ≠ .namespaceInit := fun eq => child (congrArg ProcessId.leaderTid eq)
  have groupAt := r.other .namespaceInit other
  have initAt : retired.task? pid1 = s.external.task? pid1 := by rw [r.task,ite_eq_right child]
  have tables := r.rest
  simp only [Procs.restView,Prod.mk.injEq] at tables
  have root := mi.pid1.pid1Process
  have newRoot : Pid1ProcessFacts retired := by
    refine ⟨r.root.trans root.rootNamespace,tables.2.2.2.2.2.2.1.trans root.reaper,?_,?_⟩
    · rw [initAt]; exact root.task
    · rw [groupAt]; exact root.group
  have quiet : Cleanup.Pid1SignalsQuiet retired :=
    ⟨fun t hit => mi.pid1.pid1Quiet.task t (initAt.symm.trans hit),
      fun p hit => mi.pid1.pid1Quiet.group p (groupAt.symm.trans hit)⟩
  obtain ⟨proc,atProc,status⟩ := last.committed
  obtain ⟨next,publish,kind⟩ := Procs.finish_child_cases
    ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitNotify ProvableZdr.Gate.Proof.Procs.Retirement.parents) r f.parents) newRoot quiet
    (fun p row => mi.defaultActions .namespaceInit p (groupAt.symm.trans row) _) other
    (last.identity ▸ atProc) work.status work.status
  obtain ⟨kept,removed⟩ := r.finish_removed f root mi.pid1.pid1Quiet mi.defaultActions child mi.childCalls.gate.noExec publish
  have idle : next.current = none := by rcases kind with rfl | rfl <;> exact r.idle
  have areas : Rseq.areasKept s.external next = true := by
    rcases kind with rfl | rfl <;> exact areasKept_of_memory tables.1 (retireBacking ..)
  refine ⟨{s with external := next},removed,kept.noNotification,?_⟩
  intro answers
  have body := (privconst% ProvableZdr.Gate.TraceProofs.JointRetirement ProvableZdr.Gate.FrameProofs.retirement_body)
    current found stage last.ordinary last.children last.siblings atProc status answers (Engine.cpuInfo P)
  have raw : (Exit.advance work).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ =
      .ok (.exits,⟨next,answers,[.exit tid.toProcessId work.status],some [],Engine.cpuInfo P⟩) := by
    apply body.trans
    simp only [last.identity]
    rw [show (retireExitTask s.external tid tid.toProcessId).finishProcess tid.toProcessId work.status work.status = _ from publish]
  have wrapped := growingStacks_run_ok _ ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ _ _ raw
  cases answers with
  | nil =>
    apply exit_reply P s tid current found phase _ areas idle (by simp [removed])
    simp only [runOutcome,advanceExit,wrapped,bind,Except.bind]
    rfl
  | cons a rest =>
    have stop : runOutcome s.external (a :: rest) (advanceExit work) (Engine.cpuInfo P) = .error (.input .extra) := by
      simp only [runOutcome,advanceExit,wrapped,bind,Except.bind]
      rfl
    obtain ⟨ref,refAt,task⟩ := taskAt?_of_task? found
    have noCall : s.external.pendingSyscall? tid = none := by
      simp [KernelData.pendingSyscall?,refAt,task,phase,Task.Phase.syscallEntry?]
    simp [Engine.step,current,noCall,found,phase,stop,Step.Result.ofStop]

/-- After the kernel marks the child for notification, only init holds resources.
The child's table is private and contains no sockets. Its lifetime supplies the
reader that survives release and the absence of an outstanding wait. -/
theorem releaseFiles {s tid t work table reader file sink} (mi : MachineInv s) (image : EngineAt s tid)
    (found : s.external.task? tid = some t) (tab : s.external.fileTable? t.fileTable = some table)
    (opened : s.external.openFiles.openFiles.get? reader = some file) (pipe : file.target = .pipe sink)
    (unheld : t.heldWait = none)
    (separate : ∀ p ∈ table.descriptors.toList, p.2.openFileId ≠ reader) :
    ChildReleaseFiles (finishExitStage s.external tid work .notify) t table reader file sink := by
  let marked := finishExitStage s.external tid work .notify
  obtain ⟨root,init,_,live,_⟩ := mi.pid1.pid1Process.task
  have kept : marked.task? pid1 = some root := by
    simp [marked,finishExitStage_task,image.1,init]
  have rootHolds : root.holdsResources = true := by simp [Task.holdsResources,live]
  have member : (pid1,root) ∈ marked.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr kept
  have holds : (pid1,root) ∈ marked.tasks.toList.filter (·.2.holdsResources) := List.mem_filter.mpr ⟨member,rootHolds⟩
  refine ⟨⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩,opened,pipe,?_,?_,unheld,tab,separate,?_⟩
  · change (marked.tasks.toList.filter _).isEmpty = false
    cases xs : marked.tasks.toList.filter (·.2.holdsResources) with
    | nil => rw [xs] at holds; contradiction
    | cons => rfl
  · apply List.any_eq_false.mpr
    rintro ⟨id,peer⟩ present eq
    obtain ⟨row,keeps⟩ := List.mem_filter.mp present
    have atPeer : marked.task? id = some peer := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp row
    rw [show marked.task? id = _ from finishExitStage_task ..] at atPeer
    by_cases same : tid = id
    · subst id
      simp only [ite_true,found,Option.map_some,Option.some.injEq] at atPeer
      subst peer
      simp [Task.holdsResources,Task.exitWork] at keeps
    · simp only [same,ite_false] at atPeer
      cases onlyInitPeer mi image.1 found (Ne.symm same) atPeer
      exact (mi.childFds.own tid t peer image.1 found atPeer) (beq_iff_eq.mp eq).symm
  · rintro ⟨fd,entry⟩ member other atFile sid
    have slot : table.descriptors.get? fd = some entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    change s.external.openFiles.openFiles.get? entry.openFileId = some other at atFile
    have desc : LinuxUserPrelude.descriptorFile? s tid fd = some other := by
      simpa only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,found,Option.bind_some,tab,slot] using atFile
    exact (mi.childFds.engine tid fd other image.1 image.2 desc).not_socket sid

end ProvableZdr.Gate.Proof.Extra.EngineReplay
