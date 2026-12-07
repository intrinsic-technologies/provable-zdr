import ProvableZdr.Gate.Contracts.Sink.WaitCopy
import ProvableZdr.Gate.Proof.AttemptDrain
import LinuxUser.Syscalls.Kill

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls ProvableZdr.Spec.Gate

private theorem different_task {k : KernelData} {tid : Tid} {t : Task}
    (other : tid ≠ pid1) (found : k.task? pid1 = some t) (f : Task → Task) :
    (k.modifyTask tid f).task? pid1 = some t := by
  simpa [KernelData.modifyTask, KernelData.task?, Std.TreeMap.getElem?_modify, Std.compare_eq_iff_eq, other] using found

/-- A SIGKILL to the monitored child's thread group can wake the nominated
thread or another member of that same group. Neither choice wakes PID 1. -/
theorem child_wake {k : KernelData} {parent : Task} {tid : Tid} {group : ProcessId}
    (present : k.task? pid1 = some parent) (other : tid ≠ pid1) (separate : group ≠ parent.process)
    (sig : Nat) : let u := (k.wakeForSignal group tid sig).1
    pipeTables u = pipeTables k ∧ u.drivers.kvm.vms = k.drivers.kvm.vms ∧ u.task? pid1 = some parent := by
  unfold KernelData.wakeForSignal
  dsimp only
  split <;> try exact ⟨rfl, rfl, present⟩
  split
  · exact ⟨rfl, rfl, different_task other present _⟩
  · try dsimp only
    split <;> try exact ⟨rfl, rfl, present⟩
    rename_i chosen task matchAt
    have member := List.mem_of_find?_eq_some matchAt
    have threaded : (chosen,task) ∈ k.threadsInOrder group := by
      apply Or.elim (List.mem_append.mp member) <;> intro inside
      · exact (List.dropWhile_sublist _).subset inside
      · exact (List.takeWhile_sublist _).subset inside
    simp only [KernelData.threadsInOrder, List.mem_mergeSort, List.mem_filter, beq_iff_eq] at threaded
    have diff : chosen ≠ pid1 := by
      rintro rfl
      have source : k.task? pid1 = some task := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp threaded.1
      obtain rfl := Option.some.inj (present.symm.trans source)
      exact separate threaded.2.symm
    exact ⟨rfl, rfl, different_task diff (k := k.modifyProcess group _) present _⟩

/-- A SIGKILL to a separate group may return immediately. If no thread is selected
the signal can remain queued. Selecting a recipient commits the group to a fatal exit. -/
inductive ChildKillEffect (k : KernelData) (group : ProcessId) (tid : Tid) : KernelData → Prop where
  | unchanged : ChildKillEffect k group tid k
  | queued (q : List Signal.Info) (noRecipient : (k.wakeForSignal group tid Signal.SIGKILL).2 = none) :
      ChildKillEffect k group tid
      ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q})
  | committed (q : List Signal.Info) : ChildKillEffect k group tid
      (((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group fun p => {p with sharedPending := q}).modifyProcess
        group fun p => {p with groupExit := some (.killed Signal.SIGKILL false)})

theorem kill_child_effect (raw : RawArguments) {ctx after : Context} {out : Outcome}
    {parent : Task} {group : ProcessId}
    (selected : ctx.kernel.current = some pid1) (present : ctx.kernel.task? pid1 = some parent)
    (owner : parent.process = .namespaceInit)
    (groupAt : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some group)
    {family : Process} (groupFound : ctx.kernel.process? group = some family)
    (separate : group ≠ .namespaceInit)
    (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (positive : 0 < (raw.arg1.setWidth 32).toInt) (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (ran : (Kill.execute raw).run ctx = .ok (out,after)) :
    ∃ n, out = .returns n ∧ ChildKillEffect ctx.kernel group ⟨(raw.arg1.setWidth 32).toNat⟩ after.kernel ∧
      after.events = ctx.events := by
  have caller : ctx.kernel.currentTask? = some parent := by simp [KernelData.currentTask?, selected, present]
  have notSame : group ≠ parent.process := by simpa [owner] using separate
  let tid : Tid := ⟨(raw.arg1.setWidth 32).toNat⟩
  have discard : SendSignal.discardInitStop group Signal.SIGKILL = pure false := rfl
  have action : SendSignal.action family Signal.SIGKILL = pure {} := rfl
  have queued (user : UserId) : SendSignal.queueEntry parent parent.process family user Signal.SIGKILL Signal.SI_USER =
      pure (.ok (Signal.Info.unqueued Signal.SIGKILL)) := rfl
  have allowed (blocked : Bool) : SendSignal.ignored ctx.kernel group blocked {} Signal.SIGKILL = pure false := by
    cases blocked <;> simp [SendSignal.ignored, KernelData.unkillable, separate] <;> rfl
  have normal : raw.arg1.setWidth 32 ≠ BitVec.intMin 32 := by
    intro eq
    rw [eq] at positive
    exact (by decide : ¬ 0 < (BitVec.intMin 32).toInt) positive
  simp only [Kill.execute, beq_eq_false_iff_ne.mpr normal, Int.not_le.mpr bounded, decide_false,
    Bool.or_self, Bool.false_eq_true, ite_false, Int.not_le.mpr positive, sig] at ran
  have kernelRead : getCurrentTask ctx = .ok (parent,ctx) := by
    simp only [getCurrentTask, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.bind, Except.pure, caller]
  simp only [sig, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    pure, StateT.pure, Except.pure, Except.bind, kernelRead, groupAt, groupFound,
    show ¬ Signal.NSIG < Signal.SIGKILL by decide, ite_false] at ran
  cases receiver : ((ctx.kernel.task? tid).map fun t => (⟨t.credentials,t.blockedSignals⟩ : ExitedLeader)) <|>
      family.exitedLeader with
  | none =>
    rw [receiver] at ran
    contradiction
  | some chosen =>
    rw [receiver] at ran
    simp only [discard, action, allowed, queued, show Signal.SIGKILL ≠ Signal.SIGCONT by decide,
      show Signal.SIGKILL ≠ 0 by decide, beq_eq_false_iff_ne.mpr notSame, bind, StateT.bind,
      pure, StateT.pure, Except.pure, Except.bind, Bool.false_eq_true, ite_false] at ran
    cases woke : ctx.kernel.wakeForSignal group tid Signal.SIGKILL with
    | mk woken recipient =>
      have queue q := @ChildKillEffect.queued ctx.kernel group tid q
      have commit q := @ChildKillEffect.committed ctx.kernel group tid q
      simp only [woke] at queue commit
      dsimp only [tid] at woke
      simp only [woke, beq_eq_false_iff_ne.mpr notSame, Bool.false_eq_true, ite_false,
        modifyKernel, setKernel, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind,
        pure, StateT.pure, Except.pure, Except.bind] at ran
      cases recipient <;> simp only [Option.isSome_none, Option.isSome_some] at ran
      all_goals repeat' split at ran
      all_goals
        try simp only [allowed, queued, woke, beq_eq_false_iff_ne.mpr notSame,
          Bool.false_eq_true, ite_false, bind, StateT.bind, StateT.get, StateT.modifyGet,
          pure, StateT.pure, Except.pure, Except.bind] at ran
        repeat' split at ran
      all_goals first | contradiction |
        (cases ran; refine ⟨_, rfl, ?_, rfl⟩; first | exact .unchanged | exact queue _ rfl | exact commit _)

/-- A real positive-PID SIGKILL may mark the child group for exit. Reaching
this handler requires a saved PID 1 syscall and a distinct resolved group. -/
theorem kill_child_handler_frame (raw : RawArguments) {ctx after : Context} {out : Outcome}
    {parent : Task} {group : ProcessId}
    (selected : ctx.kernel.current = some pid1) (present : ctx.kernel.task? pid1 = some parent)
    (owner : parent.process = .namespaceInit)
    (groupAt : ctx.kernel.signalGroup? ⟨(raw.arg1.setWidth 32).toNat⟩ = some group)
    {family : Process} (groupFound : ctx.kernel.process? group = some family)
    (other : (⟨(raw.arg1.setWidth 32).toNat⟩ : Tid) ≠ pid1) (separate : group ≠ .namespaceInit)
    (sig : (raw.arg2.setWidth 32).toNat = Signal.SIGKILL)
    (positive : 0 < (raw.arg1.setWidth 32).toInt) (bounded : (raw.arg1.setWidth 32).toInt < pidMaxLimit)
    (ran : (Kill.execute raw).run ctx = .ok (out,after)) :
    ((∃ n, out = .returns n) ∧ pipeTables after.kernel = pipeTables ctx.kernel ∧
      after.kernel.drivers.kvm.vms = ctx.kernel.drivers.kvm.vms ∧ after.kernel.task? pid1 = some parent) ∧ after.events = ctx.events := by
  obtain ⟨n, returned, effect, events⟩ :=
    kill_child_effect raw selected present owner groupAt groupFound separate sig positive bounded ran
  have wake := child_wake present other (show group ≠ parent.process by simpa [owner] using separate) Signal.SIGKILL
  refine ⟨⟨⟨n, returned⟩, ?_⟩, events⟩
  generalize eq : after.kernel = k at effect ⊢
  cases effect <;> first | exact ⟨rfl, rfl, present⟩ | exact wake

end ProvableZdr.Gate.Contracts.Sink
