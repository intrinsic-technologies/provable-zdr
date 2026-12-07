import ProvableZdr.Gate.Contracts.Wire.CreditBlock
import LinuxUserProofs.Step.Tasks

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs

private theorem modify_fixed (tbl : Std.DTreeMap.Internal.Impl Tid (fun _ => Task)) (tid : Tid)
    (task : Task) (refresh : Task → Task) (same : refresh task = task)
    (found : Std.DTreeMap.Internal.Impl.Const.get? tbl tid = some task) :
    Std.DTreeMap.Internal.Impl.Const.modify tid refresh tbl = tbl := by
  induction tbl with
  | leaf => contradiction
  | inner n t v left right il ir =>
    simp only [Std.DTreeMap.Internal.Impl.Const.get?] at found
    cases cmp : compare tid t <;> simp only [cmp,Std.DTreeMap.Internal.Impl.Const.modify] at found ⊢
    · rw [il found]
    · cases (tid_compare_eq _ _).mp cmp; cases found; rw [same]
    · rw [ir found]

/-- Project the event and post-block cut from an accepted reply. The syscall
handler updated the socket and installed its advanced iterator in PID 1. -/
theorem credit_block_reply {s u : KernelState} {answers events output sockets c ch f stop it}
    {caller : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some caller)
    (allow : Engine.seccompVerdict s.external caller = .allow)
    (ran : Syscalls.execute s.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) =
      .ok ⟨.blocked,({s.external with sockets} : KernelData).setTask pid1
        {caller.task with phase := .blocked caller.entry (.socket (.vsock (.send it)))},output⟩)
    (step : Engine.step P s (.reply answers) = .next u events)
    (refresh : caller.task.rseqNotify = caller.task.rseq.isSome)
    (nr : (Engine.syscallNumber caller.entry.context).toNat = 1)
    (args : Engine.syscallArguments caller.entry.context = c.args)
    (held : it.file = ch.ofd) (count : it.completed = stop) (total : it.completed + it.remaining = f.encode.size)
    (buf : it.buffers = Syscalls.Files.advanceBuffers [⟨0x5510e1,f.encode.size⟩] it.completed)
    (peer : ∃ file, s.external.openFiles.openFiles.get? ch.ofd = some file ∧
      installed.vsock.socketId file = some ch.socket ∧
      installed.vsock.peer {s with external := {s.external with sockets}} file = some (3,5000)) :
    events = output ∧ PacketKernelUpdate s u ∧ CreditBlock u c ch f stop := by
  let base : KernelData := {s.external with sockets}
  let task : Task := {caller.task with phase := .blocked caller.entry (.socket (.vsock (.send it)))}
  let k := base.setTask pid1 task
  have before : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
  have found : k.task? pid1 = some task := by simp [k,task?_setTask]
  have cur : k.current = some pid1 := caller.selected
  have actual : Engine.completeSyscall P s pid1 ⟨.blocked,k,output⟩ = .next u events := by
    simp only [Engine.step,caller.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
      ite_false,pending,Engine.replySyscall,allow] at step
    rw [ran] at step
    exact step
  have refreshTask : Rseq.scheduleRefresh task = task := by simp [Rseq.scheduleRefresh,task,← refresh]
  have refreshed : Rseq.scheduleRefreshFor k pid1 = k := by
    suffices eq : k.tasks.modify pid1 Rseq.scheduleRefresh = k.tasks by
      exact congrArg (fun tbl => {k with tasks := tbl}) eq
    change Std.TreeMap.mk _ = Std.TreeMap.mk _
    rw [Std.TreeMap.mk.injEq]; change Std.DTreeMap.mk _ _ = Std.DTreeMap.mk _ _
    rw [Std.DTreeMap.mk.injEq]
    exact modify_fixed _ pid1 task Rseq.scheduleRefresh refreshTask found
  have complete : u = {s with external := {k with current := none}} ∧ events = output := by
    simp only [Engine.completeSyscall,Rseq.guardTransition] at actual
    split at actual <;> try contradiction
    cases exec : k.pendingExecs.contains pid1 <;>
      simp only [exec,cur,beq_self_eq_true,Bool.false_and,Bool.true_and,Bool.false_eq_true,
        ite_false,ite_true,found,task,bne_self_eq_false,refreshed] at actual
    all_goals exact ⟨(Step.Result.next.inj actual).1.symm,(Step.Result.next.inj actual).2.symm⟩
  obtain ⟨rfl,sent⟩ := complete
  refine ⟨sent,⟨caller.task,task.phase,none,sockets,before,rfl,rfl⟩,⟨by change (none : Option Tid) ≠ some pid1; decide,?_,?_⟩⟩
  · exact ⟨task,caller.entry,it,found,rfl,nr,args,held,count,total,buf⟩
  · exact peer

end ProvableZdr.Gate.Contracts.Wire
