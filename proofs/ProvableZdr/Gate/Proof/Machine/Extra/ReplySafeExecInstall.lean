import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCases
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDelivery
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkRelease
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecRead
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExec

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Sub.ExecIsolation

/-- Installing the image keeps the child's process, clears rseq and permits
delivery from both the child and shared signal queues. -/
theorem execInstalled {h s tid answers r ip sp} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : execute s.external 59 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .executes ip sp) (ready : Files.DeliveryReady r.kernel) :
    Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  obtain ⟨sel,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨old,group⟩ := Procs.row_process facts.tasks found
  have leader := facts.leaders _ _ found
  have apart : call.task.process ≠ .namespaceInit := fun eq => child (congrArg ProcessId.leaderTid (leader.symm.trans eq))
  have origin : call.task.process.leaderTid = tid := congrArg ProcessId.leaderTid leader
  have sigs := KfSigkill.handler_59_sig sel (Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions)
    src.machine.sockets found phase origin (fun q t seen same => congrArg ProcessId.leaderTid ((facts.leaders _ _ seen).symm.trans (same.trans leader))) ran
  obtain ⟨v,_,task,read⟩ := exec_read src.machine call nr (nr ▸ ran) out
    (S := fun _ => True) trivial (fun _ _ _ => trivial)
  have row := read.installed.1
  have cur := ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkRelease
    ProvableZdr.Gate.Proof.Extra.EngineReplay.releaseCurrent) read.sockets read.released).trans (read.builtCurrent.trans read.midCurrent)
  have owner : v.fresh.process = call.task.process := by rw [read.fresh,ExecRead.cleared,task]; rfl
  have queues : v.fresh.pendingSignals = call.task.pendingSignals := by rw [read.fresh,ExecRead.cleared,task]; rfl
  have user : v.fresh.phase.isUser = true := by rw [read.fresh]; rfl
  have clear : v.fresh.rseqNotify = false := by rw [read.fresh]; rfl
  have groups := (KernelFrame.release_spaces read.free read.sockets read.released).groups.trans read.processes
  have grp : r.kernel.process? v.fresh.process = some v.group := by
    simp only [KernelData.process?,groups,owner,task,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert]
    simp
  have currentTask : r.kernel.currentTask? = some v.fresh := by simp [KernelData.currentTask?,cur,row]
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source src.machine.childCalls.rseq,
    ite_true,out,cur,currentTask,found,owner,bne_self_eq_false,user,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,ite_false]
  apply childDelivery row grp clear (owner ▸ apart) ready.init (ready.actions _ _ grp)
  intro i queued
  rcases queued with localQ | shared
  · exact src.extra.stop.signals _ _ _ found group i (.inl (queues ▸ localQ))
  · rw [owner] at grp
    rcases sigs.shared _ _ apart grp i shared with ⟨g,seen,prior⟩ | ⟨killed,_⟩
    · cases Option.some.inj (group.symm.trans seen)
      exact src.extra.stop.signals _ _ _ found group i (.inr prior)
    · rw [killed]; decide

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
