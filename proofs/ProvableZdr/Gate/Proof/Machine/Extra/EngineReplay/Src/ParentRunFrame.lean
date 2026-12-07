import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Retained
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Sub.GenModel.UserStep
import ProvableZdr.Gate.Contracts.Sink.Syscall

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs
open LinuxUserProofs.EngineProjection LinuxUserProofs.TwoProcessFrame X86Proofs

/-- The measured instruction either completes with its certified write footprint or saves a syscall. -/
inductive ParentInstruction (s : KernelState) (i : StepInputs) : Prop where
  | ordinary {cs} (cert : CertifiedRun s pid1 i cs)
  | syscall {t} (site : SyscallSite s pid1 t i) (code : CodeAt s.external s.RIP [0x0f,0x05])
      (bound : s.RIP.toNat + 2 ≤ LinuxUserProofs.Memory.userLimit)

private theorem parentSpace {h s} (mc : Control.MachineControl h s) (active : Control.selected s) :
    s.external.space? ⟨0⟩ = some (LinuxUserProofs.Memory.space s.external) := by
  obtain ⟨ref,_,sid⟩ := mc.user active
  obtain ⟨sp,vm⟩ := Option.isSome_iff_exists.mp ref.spacePresent
  have zero : s.external.space? ⟨0⟩ = some sp := sid ▸ vm
  simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,ref.selected,
    TaskAt.lookup ref.toTaskAt,vm,zero]

private theorem ParentInstruction.activity {h s w i c} (kind : ParentInstruction s i)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Control.selected s)
    (other : c.tid ≠ pid1) {t : Task} (task : s.external.task? c.tid = some t)
    (sid : t.space = c.task.space) (space : s.external.space? c.task.space = some c.space) :
    ParkedActivity pid1 c (.unknown none) s (.run i) := by
  cases kind with
  | syscall site code bound => exact .syscall site code bound
  | ordinary cert =>
    apply ParkedActivity.ofCertifiedRun cert
    · intro addr part _ a _ cell atParent atChild
      obtain ⟨pb,off⟩ := cell
      have loc := VM.location_backing_page atChild
      change LinuxUserProofs.Memory.location _ a.toNat = some (pb,off) at atParent
      rw [VM.location_eq_backingPage] at atParent
      obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp atParent
      cases congrArg Prod.fst eq
      obtain ⟨m,found,back⟩ := Option.bind_eq_some_iff.mp hp
      have isolated := src.extra.parentIsolation _ (parentSpace inv.endpoint.refined.machine active)
        _ m pb found back
      exact (isolated.1.peer _ t other task).2 c.space (sid ▸ space) _ loc
    · intro page member
      cases member

private theorem ParentInstruction.ready {s i} (kind : ParentInstruction s i) :
    ReadyToStepAt i.tsc i.pageFaultPresent s := by
  cases kind with
  | syscall site _ _ => exact site.ready
  | ordinary cert => cases cert with | ofStepEffect _ ready _ _ _ _ => exact ready

private structure ParentTables (s u : KernelState) (es : List Event) : Prop where
  silent : es = []
  kernel : u.external = {s.external with tasks := u.external.tasks, backing := u.external.backing}
  peer : ∀ tid, tid ≠ pid1 → u.external.task? tid = s.external.task? tid
  work : ∀ tid, (u.external.task? tid).map Task.exitWork = (s.external.task? tid).map Task.exitWork

private theorem ParentInstruction.tables {s i u es} (kind : ParentInstruction s i)
    (step : Engine.step P s (.run i) = .next u es) : ParentTables s u es := by
  cases kind with
  | ordinary cert =>
    obtain ⟨quiet,_,agrees⟩ := cert.agrees step
    obtain ⟨b,ext⟩ := agrees.grow
    exact ⟨quiet,by rw [ext],fun _ _ => by rw [ext]; rfl,fun _ => by rw [ext]; rfl⟩
  | @syscall t site code bound =>
    have actual := Syscall.engineStep_syscall s pid1 t i site.current site.task site.user site.space
      site.ready site.lstar site.sce code bound
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
    refine ⟨rfl,rfl,?_,?_⟩
    · intro tid other
      simp [Syscall.pending,task?_setTask,Ne.symm other]
    · intro tid
      by_cases same : tid = pid1
      · subst tid
        simp [Syscall.pending,task?_setTask,site.task,Task.exitWork,site.user]
      · simp [Syscall.pending,task?_setTask,Ne.symm same]

private theorem parentContext {h s w u i es run solo} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (kind : ParentInstruction s i)
    (step : Engine.step P s (.run i) = .next u es) (other : run.tid ≠ pid1)
    (old : runSem run (engineSocketView s) solo) : runSem run (engineSocketView u) solo := by
  have off : s.external.current ≠ some run.tid := by simp [active.1,Ne.symm other]
  cases old with
  | user entry _ => exact (off entry.ext.jointSelected).elim
  | syscall _ _ _ rel _ => exact (off rel.ext.jointSelected).elim
  | exited dying =>
    exact .exited fun t row => dying t (((kind.tables step).peer _ other).symm.trans row)
  | @parked before parked gate c parent ctx template log f child different owned user away view controls frame
      boot ring valid entry files host cursor =>
    have task : s.external.task? c.tid = some {c.task with phase := .parked (Machine.ThreadContext.capture before)} :=
      by
      have same : s.external.task? c.tid = parked.external.task? c.tid := congrArg (fun v => v.1.1) view
      rw [same,child,away.parked]
    have space : s.external.space? c.task.space = some c.space := by
      have same : s.external.space? c.task.space = parked.external.space? c.task.space :=
        congrArg (fun v => v.1.2.2.1) view
      rw [same,away.tables]
      exact owned.2.2.2.2.1
    have act := kind.activity inv src active (child ▸ other) task rfl space
    have previous : parkedView (engineSocketView s) c run.source run.sink (.unknown none) =
        parkedView (engineSocketView parked) c run.source run.sink (.unknown none) :=
      by
      have tables := congrArg Prod.fst view
      have memory := congrArg (fun v => v.2.1) view
      exact Prod.ext tables (Prod.ext memory rfl)
    have prior : HostControls template s (Machine.initialState P {}) :=
      Eq.trans controls (Eq.trans (hostControls_switch away template) boot)
    have kept := parked_hostControls frame prior act step
    have kernel := (kind.tables step).kernel
    have grows := ((KernelFrame.run src.machine step).pages src.machine.peerPages.2).cursor
    exact .parked child different owned user away
      ((parked_activity_frame (Ne.symm (child ▸ other)) act step run.source run.sink).1.trans previous)
      (Eq.trans kept controls) frame boot ring valid entry files ((congrArg KernelData.hostFacts kernel).trans host)
      (Nat.le_trans cursor grows)

/-- While PID 1 runs, the old joint state can schedule an exiting engine. Its solo-paid exit
evidence therefore transports on the same standalone prefix. -/
private theorem parentSource {h s w u i es run past solo} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (kind : ParentInstruction s i)
    (step : Engine.step P s (.run i) = .next u es) (other : run.tid ≠ pid1)
    (source : NextSource run past s solo) : NextSource run past u solo := by
  have tables := kind.tables step
  have row := tables.peer _ other
  have kernel := tables.kernel
  have cur : u.external.current = s.external.current := by have eq := congrArg KernelData.current kernel; exact eq
  have off : s.external.current ≠ some run.tid := by simp [active.1,Ne.symm other]
  have off' : u.external.current ≠ some run.tid := cur ▸ off
  have pipes : u.external.pipes = s.external.pipes := by have eq := congrArg KernelData.pipes kernel; exact eq
  have bytes (pipe : PipeId) : Llama2c.pipeBytes u pipe = Llama2c.pipeBytes s pipe := by
    simp only [Llama2c.pipeBytes,KernelData.pipe?,pipes]
  obtain ⟨_,facts⟩ := src.machine.procs
  have clear := (congrArg KernelData.notifyingChild kernel).trans facts.noNotification
  refine ⟨fun t found => source.live t (row.symm.trans found),
    fun t found ph => parentContext inv src active kind step other (source.context t (row.symm.trans found) ph),
    fun c => (off' c.selected).elim,fun t en found => source.waits t en (row.symm.trans found),
    fun t cause found => source.trap t cause (row.symm.trans found),
    fun t found ph => (bytes _).trans (source.input t (row.symm.trans found) ph),
    fun t wk found => source.exitWork t wk (row.symm.trans found),?_,
    fun t found live => (source.sinkPair (row.symm.trans found) live).jointTables pipes
      (by have eq := congrArg KernelData.openFiles kernel; exact eq),
    fun t found live => (source.files t (row.symm.trans found) live).joint
      (.ofTables (congrArg (Option.map Task.fileTable) row)
        (by have eq := congrArg KernelData.fileTables kernel; exact eq)
        (by have eq := congrArg KernelData.openFiles kernel; exact eq) pipes)⟩
  apply awayPaid source _ clear row (by have eq := congrArg KernelData.processes kernel; exact eq) (bytes _) off'
  intro t w rowT ph
  obtain ⟨ref,_,_⟩ := inv.endpoint.refined.machine.user active
  have user := Procs.user_of_isUser ref.user
  letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
  letI := Attempt.translation i.pageFaultPresent
  letI := Attempt.delivery
  letI := memoryModel i.tsc i.pageFaultPresent
  have ready := kind.ready
  have shadow : (Machine.ThreadContext.capture s).inShadow = false := by
    change (s.Event_Blocked.MOVSS_BLOCKING || s.Event_Blocked.STI_BLOCKING) = false
    rw [ready.ready.movss,ready.ready.sti]; rfl
  obtain ⟨v,events,sched⟩ := scheduleExitingFromPeer facts.noNotification rowT ph ref.selected
    (Ne.symm other) (TaskAt.lookup ref.toTaskAt) user shadow
    (src.extra.stop.liveDebug ref.selected (TaskAt.lookup ref.toTaskAt) user)
    (ReadyToStep.model (s := s) ready).cpl
  exact ⟨v,(switchBackFrame inv src off rowT ph sched).2.2.1 ▸ sched⟩

theorem ParentInstruction.replay {h s w u i es} (kind : ParentInstruction s i)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) : EngineReplay (h ++ [⟨s,.run i,u,es⟩]) u := by
  let edge := Edge.mk s (.run i) u es
  have tables := kind.tables step
  have mon := monitorAtSilent (h := h) (e := edge) rfl tables.silent (by have eq := congrArg (fun k : KernelData => k.drivers.nsmRequests) tables.kernel; exact eq)
  apply retainedStep (e := edge) inv src.extra.replay (by have eq := congrArg Monitor.attempts mon; exact eq) (by have eq := congrArg Monitor.active mon; exact eq)
  · rw [outstandingChild_snoc]; rfl
  · intro tid win
    exact ignoredCut win rfl (noDeliveryOfWork tables.silent (tables.work tid)
      (by have eq := congrArg (fun k => KernelData.process? k tid.toProcessId) tables.kernel; exact eq))
  · intro tid; rfl
  · intro tid t ne row live image
    have peer := tables.peer _ ne
    have space : u.external.spaces = s.external.spaces := by have eq := congrArg KernelData.spaces tables.kernel; exact eq
    refine ⟨t,peer.symm.trans row,live,?_,unkilled_congr (by have eq := congrArg (fun k => KernelData.process? k tid.toProcessId) tables.kernel; exact eq),
      fun ctx ph => ⟨ctx,ph⟩⟩
    simpa only [edge,childExecutable,peer,KernelData.space?,space] using image
  · intro tid lo picked
    have eq : pid1 = tid := Option.some.inj (active.1.symm.trans (beq_iff_eq.mp picked))
    subst tid
    exact (Nat.lt_irrefl 1 lo).elim
  · intro idx q run joint b req weights loaded past solo rec _ launch pre source
    have ne : run.tid ≠ pid1 := by
      intro eq
      have lo := launch.2.1.child.1
      rw [eq] at lo
      exact Nat.lt_irrefl 1 lo
    have keep : appendSelected run edge = run := by simp [appendSelected,ChildSink.selected,edge,active.1,Ne.symm ne]
    rw [keep]
    exact ⟨past,solo,pre,parentSource inv src active kind step ne source⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
