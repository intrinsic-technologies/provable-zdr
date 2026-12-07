import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.CallActor
import ProvableZdr.Gate.Proof.Engine

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem childCaller {s d u es} (turn : engineTurn s d = true) {c}
    (seen : (Edge.mk s d u es).call = some c) : c.tid ≠ pid1 := by
  have who := call_actor seen
  intro parent
  simp [engineTurn,who,parent] at turn

private theorem runLog {k u} (edits : KernelFrame.RunEdits k u) : u.drivers.nsmRequests = k.drivers.nsmRequests := by
  induction edits with
  | generated frame =>
    obtain ⟨_, rfl | ⟨_,_,_,_,_,_,rfl⟩⟩ := frame.changes <;> rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  | growth grew =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grew
    unfold StackGrowth.grow
    split <;> rfl
  | syscall => rfl
  | @groupExit k pid proc sig _ _ =>
    have keep := KernelFrame.Stored.groupExit k pid proc (.killed sig true) (k.threadsInOrder pid)
    have eq := congrArg (fun k : KernelData => k.drivers.nsmRequests) keep.fields
    exact eq
  | trans _ _ h k => exact k.trans h

private theorem trapEvents {s mid u : KernelState} {i tid trap es} (mi : MachineInv s)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .trap trap mid) (ref : KernelData.TaskAt mid.external tid)
    (edge : Engine.trapped P mid ref trap i.failingFrameGrowths = .next u es) :
    es = [.trap tid trap] := by
  obtain ⟨proc,_,found,child,_⟩ := accepted_trap_groupExit mi task ran ref edge
  obtain ⟨_,groups,threads⟩ := Files.attempt_processes FrameProofs.generatedPlatformFrame i task (.inr (.inr ⟨trap,ran⟩))
  have actions := mi.defaultActions _ proc (by simpa only [KernelData.process?,groups] using found)
  obtain ⟨init,initAt,root,_,_⟩ := mi.pid1.pid1Process.task
  have first := threads pid1
  rw [initAt] at first
  obtain ⟨top,lookup,group⟩ := Option.map_eq_some_iff.mp first
  cases gap : Signal.pastEndGap mid.external ref.task trap with
  | true => simp [Engine.trapped,found,gap] at edge
  | false =>
    cases sig : (if Signal.pastEndFault mid.external ref.task trap then some Signal.SIGBUS
        else Signal.trapSignal trap mid) with
    | none => simp [Engine.trapped,found,gap,sig] at edge
    | some signal =>
      obtain ⟨model,_,_,_⟩ := unhandled_child_trap ref trap _ found child
        (Procs.fatal_has_peer lookup (group.trans root) child)
        (by simp [ProcessId.requireNotGlobalInit,child]) gap sig
        (forcedHandler_of_disposition (task := ref.task) (actions signal))
      exact (Step.Result.next.inj (edge.symm.trans model)).2

/-- An accepted instruction leaves the event list empty or reports its synchronous trap. -/
theorem runEvents {s u tid i es} (mi : MachineInv s) (current : s.external.current = some tid)
    (step : Engine.step P s (.run i) = .next u es) : es = [] ∨ ∃ trap, es = [.trap tid trap] := by
  simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
  cases user : s.external.userExecution? tid with
  | none => simp [user] at step
  | some task =>
    simp only [user] at step
    cases ran : Attempt.run P s task i <;> simp only [ran] at step
    case reject => contradiction
    case gap => contradiction
    case completed => cases step; exact .inl rfl
    case syscall next =>
      cases caller : next.external.userExecution? tid with
      | none => rw [caller] at step; contradiction
      | some nextTask => rw [caller] at step; cases step; exact .inl rfl
    case trap trap mid =>
      cases reached : mid.external.taskAt? tid with
      | none => rw [reached] at step; contradiction
      | some ref =>
        rw [reached] at step
        exact .inr ⟨trap,trapEvents mi task ran ref step⟩

/-- A direct child SYSCALL uses its actual kernel entry. Other accepted instruction
outcomes carry at most the local trap event, and all instruction edits preserve the NSM log. -/
theorem runFrame {s u tid i es} (mi : MachineInv s) (child : tid ≠ pid1)
    (current : s.external.current = some tid) (step : Engine.step P s (.run i) = .next u es) :
    ChildFrame ⟨s,.run i,u,es⟩ := by
  classical
  by_cases direct : ∃ caller : KernelData.UserExecution s.external tid, Engine.enterSyscall s caller = .next u es
  · obtain ⟨caller,entry⟩ := direct
    exact .enter caller child entry
  have frame : KernelFrame.Run s.external u.external := KernelFrame.accepted mi step
  apply ChildFrame.other _ (runLog frame.edits)
  change es.filterMap installed.vsock.output = []
  rcases runEvents mi current step with rfl | ⟨trap,rfl⟩ <;> rfl

end ProvableZdr.Gate.Proof.Extra.EngineReplay
