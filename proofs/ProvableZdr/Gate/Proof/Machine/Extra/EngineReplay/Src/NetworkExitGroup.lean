import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitGroupPacket
import ProvableZdr.Gate.Proof.MachineProcsNetwork

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUserProofs.VM ExitGroupPacket

private theorem caller {k tid t} {child : Option Tid} (facts : Procs.Facts k child)
    (current : k.current = some tid) (row : k.task? tid = some t) (off : tid ≠ pid1) :
    Nonempty (ExitCaller k tid t) := by
  obtain ⟨p,atP⟩ := Procs.row_process facts.tasks row
  have ordinary : t.process ≠ .namespaceInit := by
    rw [facts.leaders _ _ row]
    intro eq; apply off; cases tid; cases eq; rfl
  exact ⟨⟨p,current,row,atP,Procs.ExitGroupCall.members facts.leaders row,
    by simp [ProcessId.requireNotGlobalInit,ordinary]⟩⟩

private theorem positive {k tid t} {child : Option Tid} (facts : Procs.Facts k child)
    (row : k.task? tid = some t) : 0 < tid.val := by
  have valid := facts.tasks
  unfold KernelData.tasksValid at valid
  have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row
  have atRow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 (tid,t) member
  simp only [Bool.and_eq_true,decide_eq_true_eq] at atRow
  exact atRow.1.1.1.1.1.1.1

private theorem beforeExit {s tid t e child answers} (site : ExitCaller s.external tid t)
    (pending : StartupCall.Pending s tid t e) (off : tid ≠ pid1) (pos : 0 < tid.val)
    (active : Procs.ExitGroupCall.Active child s.external) (tables : KernelStop.ReleaseTables s.external)
    (robust : t.robustHead = 0) (separate : ∀ id v, id ≠ tid → s.external.task? id = some v → v.space ≠ t.space)
    (unregistered : NoRseq s) (number : e.context.get .rax &&& 0xffffffff = ExitGroup.number)
    (packet : answers = [.yield] ∨ answers = [.value tid.val]) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  let raw := Engine.syscallArguments e.context
  let status := ExitStatus.exited (raw.arg1.setWidth 8).toNat
  let actual := site.proc.groupExit.getD status
  let work : Task.ExitWork := ⟨actual,.cleanup,none,none,false⟩
  let marked := Rseq.clear {t with phase := .exiting work, pendingSignals := []}
  have hit := startGroupExit_task s.external tid t site.proc status e site.found pending.phase pending.quiet tid
  rcases packet with rfl | rfl
  · let k := startGroupExit s.external tid t site.proc status
    have exec : Syscalls.execute s.external ExitGroup.number raw [.yield] profileCpu =
        .ok ⟨.exits,k,[]⟩ := by simpa [k,status] using yieldResult site raw [] profileCpu
    change Syscalls.execute s.external ExitGroup.number (Engine.syscallArguments e.context) [.yield] (Engine.cpuInfo P) = .ok ⟨.exits,k,[]⟩ at exec
    obtain ⟨ref,atRef,task,saved⟩ := pendingSyscall?_of pending.current pending.found pending.phase
    have stopped : (k.task? tid).any (·.exitWork.isNone) = false := by
      dsimp only [k]; rw [hit]; simp [Task.exitWork,Rseq.clear]
    have idle : k.current = none := rfl
    have areas := Quiet.areasKept_of_source unregistered k
    refine ⟨{s with external := k},[],?_⟩
    simp only [Engine.step,pending.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
      atRef,Engine.replySyscall,Engine.seccompVerdict,task,pending.filters,saved,syscallNumber_eq,number,exec,
      Engine.completeSyscall,Rseq.guardTransition,areas,ite_true,stopped,idle,Option.isSome_none,Bool.or_self]
  · have row : (committed s.external tid t site.proc status).task? tid = some marked := by
      change (committed s.external tid t site.proc status).task? tid = (if tid = tid then some marked else s.external.task? tid) at hit
      simpa only [ite_true] using hit
    obtain ⟨next,ev,idle,gone,done_⟩ := JointStages.finish (committedActive site status off active)
      (committedTables site status pending.quiet tables) off row (show marked.robustHead = 0 from robust)
      actual rfl [] profileCpu
    have ran := valueResult site raw [] profileCpu e pending.phase pending.quiet pos separate done_
    exact ⟨_,_,engine_reply_exits s tid t e _ _ pending.current pending.found pending.phase pending.filters
      (number ▸ ran) rfl gone idle (Quiet.areasKept_of_source unregistered _)⟩

theorem exitGroup {h s w u tid t e id event log answers finish events}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (engine : EngineAt s tid)
    (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (net : Engine.step P s (.network id event) = .next u log)
    (number : e.context.get .rax &&& 0xffffffff = ExitGroup.number)
    (reply : Engine.step P u (.reply answers) = .next finish events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  have mi := src.machine
  obtain ⟨child,facts⟩ := mi.procs
  have fresh := Procs.network_step net facts
  obtain ⟨sc⟩ := caller facts before.current before.found engine.1
  obtain ⟨uc⟩ := caller fresh after.current after.found engine.1
  have active : Procs.ExitGroupCall.Active child s.external :=
    ⟨.of_machine mi facts,mi.sockets,mi.pid1.pid1Process,mi.pid1.pid1Quiet⟩
  have root := Fields.Pid1.step_network inv mi net
  have actions := Fields.DefaultActions.step_network inv mi net
  have vs := Fields.Sockets.step_network inv mi net
  have stop := src.extra.stop
  have stopU := KernelStop.network_step stop mi.sockets net
  have view := network_view net
  have empty : u.external.pendingExecs.isEmpty = s.external.pendingExecs.isEmpty :=
    congrArg (fun v : EngineSocketView => v.machine.external.pendingExecs.isEmpty) view
  have activeU : Procs.ExitGroupCall.Active child u.external :=
    ⟨⟨fresh,root.noKvm,.of_process root.pid1Process actions,empty.trans mi.childCalls.gate.noExec⟩,
      vs,root.pid1Process,root.pid1Quiet⟩
  have tables : KernelStop.ReleaseTables s.external :=
    ⟨stop.files,stop.ownership.1,stop.ownership.2,mi.sockets,mi.pid1.noKvm⟩
  have tablesU : KernelStop.ReleaseTables u.external :=
    ⟨stopU.files,stopU.ownership.1,stopU.ownership.2,vs,root.noKvm⟩
  have sep (id v) (ne : id ≠ tid) (row : s.external.task? id = some v) : v.space ≠ t.space :=
    KernelStop.separate_spaces inv mi ne row before.found
  have pos := positive facts before.found
  have robust := (stop.exitWork _ _ before.found).1
  let entry : PendingEntry u tid t e := ⟨after.current,after.found,after.phase,after.filters⟩
  obtain ⟨r,ran,_⟩ := entry.accepted reply
  rw [number] at ran
  apply beforeExit sc before engine.1 pos active tables robust sep mi.childCalls.rseq number
  apply acceptedJointPacket uc engine.1 activeU tablesU robust before.phase before.quiet pos _ ran
  intro id v ne row
  exact sep id v ne (by simpa only [KernelData.task?,(network_child_tables net).1] using row)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap
