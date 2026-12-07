import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay
import ProvableZdr.Gate.TraceProofs.GeneratedRun
import ProvableZdr.Gate.TraceProofs.PrefixReplies
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.TrapFiles
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess
import ProvableZdr.Gate.Proof.Machine.RunTrap

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A reached edge list is the actual deterministic trace of its decisions from the head
state, and running a suffix starts that suffix at the reached state. -/
private theorem traceSuffix {h s} (reach : Reached installed h s) (ds : List Decision) :
    (trace ((h.head?.map Edge.before).getD s) (h.map Edge.decision ++ ds)).edges =
      h ++ (trace s ds).edges := by
  induction reach generalizing ds with
  | boot => rfl
  | @snoc h s d u es prior actual ih =>
    have prev := ih (d :: ds)
    simp only [trace,actual] at prev
    have head : (((h ++ [⟨s,d,u,es⟩] : List Edge).head?).map Edge.before).getD u =
        (h.head?.map Edge.before).getD s := by cases h <;> rfl
    simpa only [head,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append] using prev

/-- A stopped engine run must have reached an unrepaired trap. The admitted solo prefix
rules out both kinds of stop for an ordinary instruction, including a lost syscall caller. -/
theorem stoppedRunTrap {h j i tid} (held : EngineReplay h j) (safe : Llama2c.PrefixConfined engineElf)
    (selected : j.external.current = some tid) (image : EngineAt j tid)
    (retry : TrapRetryUser P tid i.tsc i.pageFaultPresent)
    (stopped : (∃ g, Engine.step P j (.run i) = .gap g) ∨
      ∃ why, Engine.step P j (.run i) = .brokenInvariant why) :
    ∃ (jr : KernelData.UserExecution j.external tid) (trap : Trap) (mid : KernelState),
      j.external.userExecution? tid = some jr ∧ Attempt.run P j jr i = .trap trap mid := by
  cases found : j.external.userExecution? tid with
  | none =>
    rcases stopped with ⟨_,eq⟩ | ⟨_,eq⟩ <;> simp [Engine.step,selected,found] at eq
  | some jr =>
    have user : jr.task.phase = .user := by
      have u := jr.user
      change jr.task.phase.isUser = true at u
      cases ph : jr.task.phase <;> first | rfl | simp [ph,Task.Phase.isUser] at u
    have row := TaskAt.lookup jr.toTaskAt
    obtain ⟨n,q,run,joint,b,req,weights,loaded,id,rec,current,origin,launch⟩ :=
      held.locateAwake (t := jr.task) image.1 row (by simp [Task.exitWork,user]) image.2 (by simp [user])
    obtain rfl := id
    obtain ⟨past,solo,walk,atCurrent⟩ := held.walk rec origin launch
    have source := atCurrent current
    have cpu := ChildMode.user_entry (source.context _ row (.inl user)) (by rw [row]; exact congrArg some user)
    have view : RunView run.tid run.sink soloPorts.sink j solo :=
      ⟨congrArg (@Machine.ThreadContext.capture Unit) cpu.view,cpu.ext.sink,
        cpu.ext.jointSelected.trans cpu.ext.soloSelected.symm,cpu.ext.phase,cpu.ext.pages⟩
    obtain ⟨sr,atSolo⟩ := view.caller jr
    have pair := profile_run jr sr cpu (profileStepPair_of_hooks (liveOpen_hooks ..)) (liveOpen_repairs ..) retry
    apply Classical.byContradiction
    intro absent
    have ordinary : ∀ trap mid, Attempt.run P j jr i ≠ .trap trap mid :=
      fun trap mid tr => absent ⟨jr,trap,mid,rfl,tr⟩
    have alive : jr.task.exitWork = none := by rw [Task.exitWork,user]
    have result := paired_run_no_stop found atSolo pair ordinary (safe _ _ _ _ _ _ _ _ launch.2.1)
      walk.history.admitted (source.live jr.task row alive)
    rcases stopped with ⟨g,eq⟩ | ⟨why,eq⟩
    · exact result.1 g eq
    · exact result.2 why eq

/-- Once the child has selected a signal, init is a surviving peer, so fatal delivery
is accepted. A stopped trap must therefore be one of the model's two routing gaps. -/
theorem jointTrapResult {j mid tid trap i} (mi : MachineInv j) (child : tid ≠ pid1)
    (jr : KernelData.UserExecution j.external tid) (ran : Attempt.run P j jr i = .trap trap mid)
    (ref : KernelData.TaskAt mid.external tid) :
    (∃ g, trapRoute mid ref.task trap = .error g ∧ Engine.trapped P mid ref trap i.failingFrameGrowths = .gap g) ∨
      ∃ u, Engine.trapped P mid ref trap i.failingFrameGrowths = .next u [.trap tid trap] := by
  obtain ⟨_,groups,threads⟩ := Files.attempt_processes generatedPlatformFrame i jr (.inr (.inr ⟨trap,ran⟩))
  have src := TaskAt.lookup jr.toTaskAt
  have dst := TaskAt.lookup ref
  have same := threads tid
  rw [dst,src] at same
  have group := Option.some.inj same
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨proc,was⟩ := Procs.row_process facts.tasks src
  have present : mid.external.process? ref.task.process = some proc := by
    simpa only [KernelData.process?,groups,group] using was
  have noninit : ref.task.process ≠ .namespaceInit := by
    rw [group,facts.leaders tid _ src]
    exact fun eq => child (congrArg ProcessId.leaderTid eq)
  have actions := mi.defaultActions _ proc was
  obtain ⟨_,root,init,_,_⟩ := mi.pid1.pid1Process.task
  have peer := threads pid1
  rw [root] at peer
  obtain ⟨_,lookup,identity⟩ := Option.map_eq_some_iff.mp peer
  cases unresolved : Signal.pastEndGap mid.external ref.task trap with
  | true => exact .inl ⟨.feature KernelData.pastEndGapReason,by simp [trapRoute,unresolved],
      by simp [Engine.trapped,present,unresolved]⟩
  | false =>
    cases sig : (if Signal.pastEndFault mid.external ref.task trap then some Signal.SIGBUS
        else Signal.trapSignal trap mid) with
    | none =>
      have file : Signal.pastEndFault mid.external ref.task trap = false := by
        cases f : Signal.pastEndFault mid.external ref.task trap <;> first | rfl | simp [f] at sig
      simp only [file,Bool.false_eq_true,ite_false] at sig
      exact .inl ⟨.feature s!"trap vector {trap.vector}",by simp [trapRoute,unresolved,file,sig],
        by simp [Engine.trapped,present,unresolved,file,sig]⟩
    | some signal =>
      have delivery := unhandled_child_trap ref trap i.failingFrameGrowths present noninit
        (Procs.fatal_has_peer lookup (identity.trans init) noninit)
        (by simp [ProcessId.requireNotGlobalInit,noninit]) unresolved sig
        (forcedHandler_of_disposition (task := ref.task) (actions signal))
      exact .inr ⟨_,delivery.1⟩

/-- No accepted kernel trap route of a reached child produces a broken-invariant stop.
This also covers malformed instruction inputs and a missing successor task. -/
theorem runNotBroken {j tid i} (mi : MachineInv j) (selected : j.external.current = some tid)
    (child : tid ≠ pid1) (why : String) : Engine.step P j (.run i) ≠ .brokenInvariant why := by
  intro stopped
  simp only [Engine.step,selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at stopped
  cases atTask : j.external.userExecution? tid with
  | none => rw [atTask] at stopped; contradiction
  | some jr =>
    simp only [atTask] at stopped
    cases ran : Attempt.run P j jr i <;> simp only [ran] at stopped <;> try contradiction
    case syscall mid =>
      cases ready : mid.external.userExecution? tid <;> simp [ready,Engine.enterSyscall] at stopped
    case trap trap mid =>
      cases found : mid.external.taskAt? tid with
      | none => rw [found] at stopped; contradiction
      | some ref =>
        simp only [found] at stopped
        rcases jointTrapResult mi child jr ran ref with ⟨g,_,eq⟩ | ⟨u,eq⟩ <;> rw [eq] at stopped <;> contradiction

/-- An unrepaired trap preserves the selected task's process lookup. A remaining run
gap is exactly the trap route's reported gap on this intermediate kernel. -/
theorem stoppedRunRoute {h j i tid gap} (mi : MachineInv j) (held : EngineReplay h j)
    (safe : Llama2c.PrefixConfined engineElf) (selected : j.external.current = some tid) (image : EngineAt j tid)
    (retry : TrapRetryUser P tid i.tsc i.pageFaultPresent) (stopped : Engine.step P j (.run i) = .gap gap) :
    ∃ (jr : KernelData.UserExecution j.external tid) (trap : Trap) (mid : KernelState)
      (ref : KernelData.TaskAt mid.external tid), j.external.userExecution? tid = some jr ∧
        Attempt.run P j jr i = .trap trap mid ∧ mid.external.taskAt? tid = some ref ∧
        trapRoute mid ref.task trap = .error gap := by
  obtain ⟨jr,trap,mid,found,ran⟩ := stoppedRunTrap held safe selected image retry (.inl ⟨gap,stopped⟩)
  have rows := (Files.attempt_processes generatedPlatformFrame i jr (.inr (.inr ⟨trap,ran⟩))).2.2 tid
  rw [TaskAt.lookup jr.toTaskAt] at rows
  obtain ⟨task,here,_⟩ := Option.map_eq_some_iff.mp rows
  obtain ⟨ref,registered,_⟩ := taskAt?_of_task? here
  simp only [Engine.step,selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
    found,ran,registered] at stopped
  rcases jointTrapResult mi image.1 jr ran ref with ⟨g,reason,eq⟩ | ⟨u,eq⟩
  · rw [eq] at stopped
    cases stopped
    exact ⟨jr,trap,mid,ref,found,ran,registered,reason⟩
  · rw [eq] at stopped
    contradiction

private theorem routeGap {s tid trap gap proc} (ref : KernelData.TaskAt s.external tid)
    (process : s.external.process? ref.task.process = some proc) (route : trapRoute s ref.task trap = .error gap)
    (fails : List Nat) : Engine.trapped P s ref trap fails = .gap gap := by
  cases unknown : Signal.pastEndGap s.external ref.task trap with
  | true =>
    simp [trapRoute,unknown] at route
    simp [Engine.trapped,process,unknown,← route]
  | false =>
    cases eof : Signal.pastEndFault s.external ref.task trap <;>
      cases sig : Signal.trapSignal trap s <;> simp [trapRoute,unknown,eof,sig] at route
    simp [Engine.trapped,process,unknown,eof,sig,← route]

/-- Reflection of a joint trap-routing gap at the matched live source. The generated
step pairs the precise fault. Only the mapped-file end test and the presence of
the solo process are read before the failure. -/
theorem reflectRoute {run past j s i gap trap mid}
    (source : NextSource run past j s) (jr : KernelData.UserExecution j.external run.tid)
    (retry : TrapRetryUser P run.tid i.tsc i.pageFaultPresent)
    (ran : Attempt.run P j jr i = .trap trap mid) (ref : KernelData.TaskAt mid.external run.tid)
    (route : trapRoute mid ref.task trap = .error gap)
    (present : ∀ (sr : KernelData.UserExecution s.external run.tid),
      ∃ proc, s.external.process? sr.task.process = some proc)
    (only : ∀ sr : KernelData.UserExecution s.external run.tid, CheckpointRegions sr.space 7)
    (checkpoint : fileEndFacts j.external 7 = fileEndFacts s.external 7) :
    Engine.step P s (.run i) = .gap gap := by
  have row := TaskAt.lookup jr.toTaskAt
  have phase : jr.task.phase = .user := by
    have user := jr.user
    change jr.task.phase.isUser = true at user
    cases ph : jr.task.phase <;> first | rfl | simp [ph,Task.Phase.isUser] at user
  have cpu := ChildMode.user_entry (source.context _ row (.inl phase)) (by rw [row]; exact congrArg some phase)
  have start : RunView run.tid run.sink soloPorts.sink j s :=
    ⟨congrArg (@Machine.ThreadContext.capture Unit) cpu.view,cpu.ext.sink,
      cpu.ext.jointSelected.trans cpu.ext.soloSelected.symm,cpu.ext.phase,cpu.ext.pages⟩
  obtain ⟨sr,atSolo⟩ := start.caller jr
  have pair := profile_attempt jr sr cpu (profileStepPair_of_hooks (liveOpen_hooks ..)) (liveOpen_repairs ..) retry
  rw [ran] at pair
  generalize eq : Attempt.run P s sr i = outcome at pair
  cases pair with
  | @trap _ _ other paired =>
    obtain ⟨proc,registered⟩ := present sr
    obtain ⟨_,groups,threads⟩ := Files.attempt_processes generatedPlatformFrame i sr (.inr (.inr ⟨trap,eq⟩))
    have sameTask := threads run.tid
    rw [TaskAt.lookup sr.toTaskAt] at sameTask
    obtain ⟨t,found,sameGroup⟩ := Option.map_eq_some_iff.mp sameTask
    obtain ⟨soloRef,lookup,target⟩ := taskAt?_of_task? found
    have group : other.external.process? soloRef.task.process = some proc := by
      rw [target,sameGroup]
      change other.external.processes.get? sr.task.process = some proc
      rw [groups]
      exact registered
    obtain ⟨a,b,rho,jsp,ssp,spaces⟩ := paired.ext.pages
    have left : mid.external.space? ref.task.space = some a := by
      simpa only [KernelData.currentSpace?,KernelData.currentTask?,paired.ext.jointSelected,
        Option.bind_some,TaskAt.lookup ref] using jsp
    have right : other.external.space? soloRef.task.space = some b := by
      simpa only [KernelData.currentSpace?,KernelData.currentTask?,paired.ext.soloSelected,
        Option.bind_some,TaskAt.lookup soloRef] using ssp
    have jf := (Files.attempt_frame (Files.generatedStepFrame_of_platform generatedPlatformFrame) i jr (.inr (.inr ⟨trap,ran⟩))).filesystem
    have sf := (Files.attempt_frame (Files.generatedStepFrame_of_platform generatedPlatformFrame) i sr (.inr (.inr ⟨trap,eq⟩))).filesystem
    have atEnd := trapRegions sr eq (only sr) (TaskAt.lookup soloRef) right
    have bounds := mappedEndsOfCheckpoint spaces.regions atEnd
      (show fileEndFacts mid.external 7 = fileEndFacts other.external 7 from by simpa only [fileEndFacts,jf,sf] using checkpoint)
    have sameRoute := spaces.trapRoute bounds left right
      (congrArg (@Machine.ThreadContext.capture Unit) paired.view) trap
    have result := routeGap soloRef group (sameRoute.symm.trans route) i.failingFrameGrowths
    simp [Engine.step,sr.selected,atSolo,eq,lookup,result]

/-- The checkpoint named by the loader has a known tmpfs length, and every
admitted live solo prefix retains that filesystem. -/
private theorem prefixCheckpoint {loaded tid launch lim body sys user ports past solo}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports)
    (safe : Llama2c.PrefixSafe loaded tid ports) (admitted : AdmittedEdges loaded past solo)
    (noExit : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    fileEndFacts solo.external ports.model = (false,some (Llama2c.ckptBytes body).length) := by
  obtain ⟨md,pages,metadata,_,tmp,rest⟩ := stand.files.regular ports.model (Llama2c.ckptBytes body) (.inl ⟨rfl,rfl⟩)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,contents,_⟩ := rest
  have eq := (extend_solo_prefix admitted noExit []).1
  simp only [List.append_nil,Ladder.trace] at eq
  have fs := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).files.1
  rw [eq] at fs
  simp only [fileEndFacts,fs,metadata,Option.any_some,tmp,contents,Option.bind_some]
  rfl

end ProvableZdr.Gate.Proof.Extra.EngineReplay
