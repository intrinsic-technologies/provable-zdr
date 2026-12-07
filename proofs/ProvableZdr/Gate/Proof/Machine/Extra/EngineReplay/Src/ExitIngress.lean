import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineInput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkPackets
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitGroupPacket

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem waitAtGroupEntry {k : KernelData} {tid t proc status work}
    (row : k.task? tid = some t) (live : t.exitWork = none) (empty : t.heldWait = none)
    (after : ((VM.startGroupExitMembers k t.process proc status (k.threadsInOrder t.process)).task? tid).bind
      Task.exitWork = some work) : work.wait = none := by
  rcases groupExitWaitOrigin after with prior | ⟨member,listed,wait⟩
  · simp [row,live] at prior
  · unfold KernelData.threadsInOrder at listed
    have atMember : k.task? tid = some member :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_filter.mp (List.mem_mergeSort.mp listed)).1
    cases Option.some.inj (atMember.symm.trans row)
    exact wait.trans empty

/-- The trap attempt records the selected child's trapped phase before staging its group exit. -/
theorem runExitIngress {s u tid pipe inputs es t work}
    (mi : MachineInv s) (old : EngineInput s tid pipe) (selected : s.external.current = some tid)
    (step : Engine.step P s (.run inputs) = .next u es)
    (after : u.external.task? tid = some t) (phase : t.phase = .exiting work) :
    ExitResources u tid pipe work := by
  have input := old.run mi step after
  refine ⟨input.image,input.stdin,?_⟩
  have staged : (u.external.task? tid).bind Task.exitWork = some work := by simp [after,Task.exitWork,phase]
  simp only [Engine.step,selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
  cases user : s.external.userExecution? tid with
  | none => simp [user] at step
  | some caller =>
    simp only [user] at step
    cases ran : Attempt.run P s caller inputs <;> simp only [ran] at step
    case reject => contradiction
    case gap => contradiction
    case completed mid =>
      cases step
      have v := attempt_signalFrame ProvableZdr.Gate.FrameProofs.generatedPlatformFrame.signalFrame tid inputs caller (.inl ran)
      have eq := congrArg (fun obs => obs.bind fun v => v.2.1) v
      simp only [Option.bind_map,Function.comp_def,taskSignalView] at eq
      have before : s.external.task? tid = some caller.task := Option.get_mem caller.present
      have running : caller.task.phase = .user := Procs.user_of_isUser caller.user
      simp [before,Task.exitWork,running,after,phase] at eq
    case syscall mid =>
      cases hit : mid.external.userExecution? tid with
      | none => simp [hit] at step
      | some ref =>
        rw [hit] at step
        cases step
        change ((mid.external.setTask tid _).task? tid).bind Task.exitWork = some work at staged
        simp [task?_setTask,Task.exitWork] at staged
    case trap trap mid =>
      cases hit : mid.external.taskAt? tid with
      | none => simp [hit] at step
      | some ref =>
        rw [hit] at step
        obtain ⟨proc,sig,_,_,eq⟩ := accepted_trap_groupExit mi caller ran ref step
        have row : mid.external.task? tid = some ref.task := Option.get_mem ref.present
        obtain ⟨b,found,ph⟩ := Procs.attempt_trap_phase inputs caller ran
        cases Option.some.inj (found.symm.trans row)
        exact waitAtGroupEntry row (by simp [Task.exitWork,ph]) (by simp [Task.heldWait,ph]) (eq ▸ staged)

open ExitGroupPacket LinuxUser.Syscalls in
theorem exitGroupIngress {h s w tid pipe answers r u es t work}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (old : EngineInput s tid pipe)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external ExitGroup.number (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es)
    (after : u.external.task? tid = some t) (phase : t.phase = .exiting work) :
    ExitResources u tid pipe work := by
  have quiet : call.task.signalPending = false := by
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    have live : call.task.exitWork = none := by simp [Task.exitWork,phase]
    obtain ⟨_,_,_,_,_,_,_,_,rfl,rec,cur,_,_⟩ := src.extra.replay.locateAwake old.image.1 found live old.image.2 (by simp [phase])
    exact currentEngineQuiet inv src rec cur found live old.image.2
  obtain ⟨child,facts⟩ := src.machine.procs
  obtain ⟨selected,row,ph⟩ := pendingSyscall_lookup call
  obtain ⟨proc,group⟩ := Procs.row_process facts.tasks row
  have off := old.image.1
  have notInit : call.task.process ≠ .namespaceInit := by
    rw [facts.leaders tid _ row]; intro eq; apply off; cases tid; cases eq; rfl
  let site : ExitCaller s.external tid call.task :=
    ⟨proc,selected,row,group,Procs.ExitGroupCall.members facts.leaders row,by simp [ProcessId.requireNotGlobalInit,notInit]⟩
  have active : Procs.ExitGroupCall.Active child s.external :=
    ⟨⟨facts,src.machine.pid1.noKvm,.of_process src.machine.pid1.pid1Process src.machine.defaultActions,
      src.machine.childCalls.gate.noExec⟩,src.machine.sockets,src.machine.pid1.pid1Process,src.machine.pid1.pid1Quiet⟩
  have tables : KernelStop.ReleaseTables s.external :=
    ⟨src.extra.stop.files,src.extra.stop.ownership.1,src.extra.stop.ownership.2,src.machine.sockets,src.machine.pid1.noKvm⟩
  have robust := (src.extra.stop.exitWork _ _ row).1
  have positive : 0 < tid.val := by
    have out := ChildFds.outstanding_of_image inv off old.image.2
    obtain ⟨_,_,_,_,_,_,birth,_⟩ := src.extra.childTrack.2 tid out
    exact Nat.lt_trans Nat.zero_lt_one birth.2.1
  have separate := fun id b ne (hit : s.external.task? id = some b) => KernelStop.separate_spaces inv src.machine ne hit row
  let raw := Engine.syscallArguments call.entry.context
  let status := ExitStatus.exited (raw.arg1.setWidth 8).toNat
  rcases acceptedJointPacket site off active tables robust ph quiet positive separate ran with rfl | rfl
  · rw [yieldResult site raw []] at ran
    cases ran
    have ext := KernelFrame.completed_exit rfl done_
    have groupEq : u.external = VM.startGroupExitMembers s.external call.task.process proc status (s.external.threadsInOrder call.task.process) := by
      rw [site.members]; simpa [VM.startGroupExit,status,site] using ext
    have fresh : call.task.exitWork = none := by simp [Task.exitWork,ph]
    obtain ⟨slot,exe⟩ := groupExitKeepsStdin facts.leaders row fresh groupEq
    obtain ⟨f,at0,target⟩ := old.stdin
    refine ⟨⟨off,exe.trans old.image.2⟩,⟨f,slot.trans at0,target⟩,?_⟩
    apply waitAtGroupEntry row fresh (syscallHeldWaitNone ph)
    rw [←groupEq,after]; simp [Task.exitWork,phase]
  · let actual := site.proc.groupExit.getD status
    let staged := Rseq.clear {call.task with phase := .exiting ⟨actual,.cleanup,none,none,false⟩, pendingSignals := []}
    have eq := VM.startGroupExit_task s.external tid call.task site.proc status call.entry row ph quiet tid
    have stagedRow : (committed s.external tid call.task site.proc status).task? tid = some staged := by
      change (committed s.external tid call.task site.proc status).task? tid = (if tid = tid then some staged else _) at eq
      simpa only [ite_true] using eq
    obtain ⟨next,ev,_,gone,stages⟩ := JointStages.finish (committedActive site status off active)
      (committedTables site status quiet tables) off stagedRow (show staged.robustHead = 0 from robust) actual rfl [] (Engine.cpuInfo P)
    rw [valueResult site raw [] _ call.entry ph quiet positive separate stages] at ran
    cases ran
    have ext := KernelFrame.completed_exit rfl done_
    have absent : u.external.task? tid = none := ext ▸ gone
    cases absent.symm.trans after

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
