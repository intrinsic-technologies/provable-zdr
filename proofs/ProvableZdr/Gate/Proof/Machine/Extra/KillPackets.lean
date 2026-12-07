import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Machine.Extra.KillReply
import ProvableZdr.Gate.Contracts.Sink.Kill

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Syscalls

private theorem receiver_exists {k : KernelData} {tid : Tid} {family : Process}
    (valid : k.processesValid = true) (group : k.process? tid.toProcessId = some family) :
    ∃ receiver, (((k.task? tid).map fun t => (⟨t.credentials, t.blockedSignals⟩ : ExitedLeader)) <|>
      family.exitedLeader) = some receiver := by
  cases task : k.task? tid with
  | some t => exact ⟨_, rfl⟩
  | none =>
    simp only [KernelData.processesValid, Bool.and_eq_true] at valid
    have row := List.all_eq_true.mp valid.2 (tid.toProcessId, family)
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr group)
    simp only [Bool.and_eq_true] at row
    have leader := row.1.1.2
    change (match k.task? tid with
      | some t => t.process == tid.toProcessId && family.exitedLeader.isNone
      | none => family.exitedLeader.isSome) = true at leader
    rw [task] at leader
    exact Option.isSome_iff_exists.mp leader

/-- A SIGKILL to a child with a process row and known credentials always returns. The
permission check can only return EPERM, and every other branch returns zero. -/
private theorem killBodyReturns (raw : RawArguments) (ctx : Context) {parent : Task}
    {group : ProcessId} {family : Process} {receiver : ExitedLeader}
    (caller : ctx.kernel.currentTask? = some parent)
    (found : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some group)
    (process : ctx.kernel.process? group = some family) (separate : group ≠ .namespaceInit)
    (other : group ≠ parent.process) (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (positive : 0 < (raw.arg1.setWidth 32).toInt) (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (leader : (((ctx.kernel.task? ⟨(raw.arg1.setWidth 32).toNat⟩).map fun t =>
      (⟨t.credentials,t.blockedSignals⟩ : ExitedLeader)) <|> family.exitedLeader) = some receiver) :
    ∃ v last, (v = 0 ∨ v = Errno.EPERM.result) ∧ (Kill.execute raw).run ctx = .ok (.returns v, last) := by
  have allowed (blocked : Bool) : SendSignal.ignored ctx.kernel group blocked {} Signal.SIGKILL = pure false := by
    cases blocked <;> simp [SendSignal.ignored, KernelData.unkillable, separate] <;> rfl
  have normal : raw.arg1.setWidth 32 ≠ BitVec.intMin 32 := by
    rintro eq
    rw [eq] at positive
    exact (by decide : ¬ 0 < (BitVec.intMin 32).toInt) positive
  have action : SendSignal.action family Signal.SIGKILL = pure {} := rfl
  have queued (user : UserId) : SendSignal.queueEntry parent parent.process family user
      Signal.SIGKILL Signal.SI_USER = pure (.ok (Signal.Info.unqueued Signal.SIGKILL)) := rfl
  have discard : SendSignal.discardInitStop group Signal.SIGKILL = pure false := rfl
  have read : getCurrentTask ctx = .ok (parent,ctx) := by
    simp only [getCurrentTask, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.bind, Except.pure, caller]
  simp only [Kill.execute, beq_eq_false_iff_ne.mpr normal, Int.not_le.mpr bounded, Int.not_le.mpr positive,
    decide_false, Bool.or_self, Bool.false_eq_true, ite_false, sig, StateT.run,
    get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure,
    Except.pure, Except.bind, read, found, process, leader, show ¬ Signal.NSIG < Signal.SIGKILL by decide,
    discard, action, queued, beq_eq_false_iff_ne.mpr other, modifyKernel, setKernel,
    modify, modifyGet, MonadStateOf.modifyGet]
  repeat' first
    | exact ⟨_, _, .inl rfl, rfl⟩
    | exact ⟨_, _, .inr rfl, rfl⟩
    | (split <;> try simp only [StateT.bind, StateT.pure, StateT.get, StateT.modifyGet,
        bind, pure, Except.bind, Except.pure, allowed,
        show (Signal.SIGKILL == Signal.SIGCONT) = false by decide,
        show (Signal.SIGKILL == 0) = false by decide,
        Bool.false_eq_true, ite_false])

private theorem kill_parent_row {k u : KernelData} {child : Tid} {parent : Task}
    (effect : KfSigkill.KillQ k child.toProcessId child u)
    (present : k.task? pid1 = some parent) (other : child ≠ pid1)
    (separate : child.toProcessId ≠ parent.process) : u.task? pid1 = some parent := by
  have woke := (Contracts.Sink.child_wake present other separate Signal.SIGKILL).2.2
  cases effect with
  | unchanged => exact present
  | queued | committed => exact woke

/-- The monitor identifies the SIGKILL target. The process-table invariant supplies the
receiver credentials even after the child task has exited. Waking this group keeps PID 1
pending, so the driver either rejects surplus answers or completes an ordinary return. -/
theorem pid1_kill_packets {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 62)
    (answers : List Answer) :
    (∃ err, Syscalls.execute s.external 62 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .error (.input err)) ∨
    ∃ r, replySafe.Direct pid1 r ∧ Syscalls.execute s.external 62 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r := by
  let args := Engine.syscallArguments call.entry.context
  let ctx : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨target, sig⟩ := inv.endpoint.refined.kill.pending _ _ found (.inl phase) (by rw [nr]; rfl)
  obtain ⟨_, _, child, _, _, _, _, lo, hi, arg, group, family, proc, _⟩ := target
  obtain ⟨parent, row, owner, _⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (row.symm.trans found)
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = child := by
    simpa only [args, arg] using Contracts.Attempt.setWidth_tid hi
  have idNat := congrArg Tid.val decoded
  have signed := BitVec.toInt_eq_toNat_of_lt (x := args.arg1.setWidth 32) (by
    rw [show (args.arg1.setWidth 32).toNat = child.val from idNat]
    change child.val < 2^22 at hi
    omega)
  have positive : 0 < (args.arg1.setWidth 32).toInt := by rw [signed]; exact_mod_cast (idNat ▸ Nat.zero_lt_of_lt lo)
  have bounded : (args.arg1.setWidth 32).toInt < pidMaxLimit := by rw [signed]; exact_mod_cast (idNat ▸ hi)
  have signal : (args.arg2.setWidth 32).toNat = Signal.SIGKILL := by rw [show args.arg2 = 9 from sig]; rfl
  have other : child ≠ pid1 := by rintro rfl; exact (by decide : ¬1 < pid1.val) lo
  have separate : child.toProcessId ≠ .namespaceInit := by
    intro eq
    have val := congrArg ProcessId.val eq
    change child.val = 1 at val
    omega
  obtain ⟨_, facts⟩ := src.machine.procs
  obtain ⟨recv, known⟩ := receiver_exists facts.groups proc
  have caller : ctx.kernel.currentTask? = some call.task := by simp [ctx, KernelData.currentTask?, cur, found]
  obtain ⟨v, last, ordinary, body⟩ := killBodyReturns args ctx caller (decoded ▸ group)
    proc separate (owner ▸ separate) signal positive bounded (decoded ▸ known)
  obtain ⟨_, _, effect, _⟩ := KfSigkill.kill_child_effect_q args cur found owner
    (group := child.toProcessId) (decoded ▸ group) proc separate signal positive bounded body
  obtain ⟨keep, _, _, files, kvm⟩ := KillReply.kill_frame effect
  have selected : last.kernel.current = some pid1 := (congrArg KernelData.current keep).trans cur
  have atParent := kill_parent_row (decoded ▸ effect) found other (owner ▸ separate)
  have clean : NoKvm last.kernel := ⟨by rw [files]; exact src.machine.pid1.noKvm.files,
    by rw [kvm]; exact src.machine.pid1.noKvm.vms⟩
  have present : last.kernel.currentTask?.isSome = true := by simp [KernelData.currentTask?, selected, atParent]
  have released := withDriverReleaseOnReturn_run_returns (Kill.execute args) ctx last v body
    clean.allKvmReferenced present
  simp only [StateT.run] at released
  change (∃ err, runOutcome _ _ (withDriverReleaseOnReturn (Kill.execute args)) _ = .error (.input err)) ∨
    ∃ r, replySafe.Direct pid1 r ∧ runOutcome _ _ (withDriverReleaseOnReturn (Kill.execute args)) _ = .ok r
  cases trailing : last.answers.isEmpty
  · left
    refine ⟨.extra, ?_⟩
    change (withDriverReleaseOnReturn (Kill.execute args) ctx >>= _) = _
    rw [released]
    simp [trailing, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · right
    obtain ⟨next, pending, same, _⟩ := pendingSyscall?_of selected atParent phase
    refine ⟨⟨.returns v, last.kernel, last.events⟩, ⟨by rcases ordinary with rfl | rfl <;> decide,
      next, pending, same ▸ src.machine.pid1.pid1Quiet.not_pending found,
      same ▸ src.extra.prefixRest.noNotify _ _ found⟩, ?_⟩
    change (withDriverReleaseOnReturn (Kill.execute args) ctx >>= _) = _
    rw [released]
    simp [trailing, bind, Except.bind, pure, Except.pure]

end ProvableZdr.Gate.Proof.Extra.KernelStop
