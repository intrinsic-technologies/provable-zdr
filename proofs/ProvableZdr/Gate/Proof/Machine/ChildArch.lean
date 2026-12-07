import ProvableZdr.Gate.Proof.Machine.ChildSocket

/-! # `arch_prctl` (158): the engine sets its thread pointer

Only the engine issues `arch_prctl`. `ARCH_SET_FS` and `ARCH_SET_GS` rewrite the caller's saved
entry (its FS or GS segment), so the handler does not leave `Handled`: the gate half of
`ChildCalls` no longer finds the entry it had. It needs nothing of the engine, whose executable is
inode 4, and every other task keeps its entry (`Rebased`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace Installs
open Walk Transfers

/-- What `arch_prctl` leaves: a handled step, or the selected task with a new saved entry. -/
def Rebased (k u : KernelData) : Prop :=
  Handled k u ∨ ∃ tid task entry, k.current = some tid ∧ k.task? tid = some task ∧
    u = k.setTask tid { task with phase := .syscall entry }

private def Rebases (op : SysM (BitVec 64)) : Prop :=
  ∀ {ctx last v}, op.run ctx = .ok (v, last) → Rebased ctx.kernel last.kernel

private theorem Rebases.of_action {op : SysM (BitVec 64)} (action : Action op) : Rebases op :=
  fun ran => .inl (action ran)

private theorem Rebases.branch (c : Prop) [Decidable c] (yes no : SysM (BitVec 64))
    (left : Rebases yes) (right : Rebases no) : Rebases (if c then yes else no) := by
  split <;> assumption

private theorem Rebases.set (f : Machine.ThreadContext → Except Stop Machine.ThreadContext)
    (value : BitVec 64) : Rebases (modifyEntryContext f >>= fun _ => pure value) := by
  intro ctx last v ran
  obtain ⟨_, mid, modified, tail⟩ := run_bind_ok ran
  cases tail
  unfold modifyEntryContext at modified
  obtain ⟨old, c0, got, rest⟩ := run_bind_ok modified
  have k0 : c0.kernel = ctx.kernel := by
    refine Reads.run ?_ got
    unfold getEntryContext getSyscallEntry
    repeat' first | with_reducible exact Reads.task | reads_step
  obtain ⟨context, c1, lifted, rest⟩ := run_bind_ok rest
  have k1 : c1.kernel = c0.kernel := by
    cases h : f old with
    | error err => rw [h] at lifted; cases lifted
    | ok next => rw [h] at lifted; cases lifted; rfl
  obtain ⟨tid, task, current, found, kernel⟩ := run_modifyCurrentTask rest
  rw [k1, k0] at current found kernel
  exact .inr ⟨tid, task, ⟨context⟩, current, found, kernel⟩

private theorem putUser (address value : BitVec 64) : Action (Syscalls.putUser address value) := by
  apply From.action
  intro k
  unfold Syscalls.putUser
  repeat' first
    | (apply From.set; exact Handled.trans (by assumption) (.of_quiet (Quiet.copy (by assumption))))
    | with_reducible apply From.of_action (Walk.failStore ..)
    | from_step

/-- The reply's choice for a result's store (lean-x86): no answer left, or EFAULT. -/
private theorem storeChoice : Action ArchPrctl.StoreChoice.read := by
  unfold ArchPrctl.StoreChoice.read noAnswerLeft
  try dsimp +zetaHave only
  repeat' walk_step

private theorem store (address value : BitVec 64) : Action (ArchPrctl.store address value) := by
  unfold ArchPrctl.store
  repeat' first
    | with_reducible exact storeChoice
    | with_reducible apply access
    | with_reducible apply Walk.failStore
    | with_reducible apply putUser
    | walk_step

private theorem shadowStack (option : BitVec 32) (features : BitVec 64) :
    Action (ArchPrctl.shstkPrctl option features) := by
  unfold ArchPrctl.shstkPrctl
  repeat' first
    | with_reducible apply store
    | with_reducible exact task
    | with_reducible exact modify_fields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    | walk_step

private theorem entryContext : Action getEntryContext := by
  unfold getEntryContext
  repeat' first | with_reducible exact entry | walk_step

private theorem segmentBase (segment : X86.Helpers.Segment) : Action (ArchPrctl.getBase segment) := by
  unfold ArchPrctl.getBase
  repeat' walk_step

theorem arch_run (option : BitVec 32) (arg2 : BitVec 64) {ctx last : Context} {v : BitVec 64}
    (ran : (ArchPrctl.execute option arg2).run ctx = .ok (v, last)) :
    Rebased ctx.kernel last.kernel := by
  refine (?_ : Rebases (ArchPrctl.execute option arg2)) ran
  clear ran
  unfold ArchPrctl.execute
  repeat' (try dsimp only) <;> first
    | with_reducible exact Rebases.set _ _
    | with_reducible apply Rebases.branch
    | (apply Rebases.of_action
       repeat' first
         | with_reducible apply store
         | with_reducible apply shadowStack
         | with_reducible exact entryContext
         | with_reducible apply segmentBase
         | walk_step)

/-- The fields after an `arch_prctl` of the engine: its saved entry is not one the gate half of
`ChildCalls` reads. -/
theorem Fields.rebased {s : KernelState} {k u : KernelData} {t : Tid} (fields : Fields s k)
    (current : k.current = some t) (child : t ≠ pid1)
    (engine : childExecutable {s with external := k} t = some 4) (made : Rebased k u) :
    Fields s u := by
  rcases made with handled | ⟨tid, task, entry, selected, found, rfl⟩
  · exact fields.handled handled
  obtain rfl : tid = t := Option.some.inj (selected.symm.trans current)
  have lookup (other : Tid) (new : Task)
      (got : (k.setTask tid { task with phase := .syscall entry }).task? other = some new) :
      (other = tid ∧ new = { task with phase := .syscall entry }) ∨
        (other ≠ tid ∧ k.task? other = some new) := by
    rw [task?_setTask] at got
    split at got
    · rename_i same
      cases got
      exact .inl ⟨same.symm, rfl⟩
    · rename_i ne
      exact .inr ⟨fun eq => ne eq.symm, got⟩
  have exe (other : Tid) : childExecutable
      {s with external := k.setTask tid { task with phase := .syscall entry }} other =
        childExecutable {s with external := k} other := by
    simp only [childExecutable, task?_setTask]
    split
    · rename_i same
      subst same
      simp only [found, Option.bind_some]
      rfl
    · rfl
  refine ⟨⟨?_, ?_, fun new got => by
    rw [exe]
    rcases lookup pid1 new got with ⟨same, _⟩ | ⟨_, was⟩
    · exact (child same.symm).elim
    · exact fields.gate.init new was, fields.gate.noExec⟩, ?_, ?_, ?_⟩
  · intro other kid ref gate
    obtain ⟨chosen, got, pending⟩ := pendingSyscall_lookup ref
    rw [exe] at gate
    rcases lookup other ref.task got with ⟨rfl, _⟩ | ⟨_, was⟩
    · exact (gate engine).elim
    · obtain ⟨prior, _, _, same⟩ := pendingSyscall?_of (k := k) chosen was pending
      exact same ▸ fields.gate.pending other kid prior gate
  · intro other new saved kid got waits gate
    rw [exe] at gate
    rcases lookup other new got with ⟨rfl, _⟩ | ⟨_, was⟩
    · exact (gate engine).elim
    · exact fields.gate.waiting other new saved kid was waits gate
  · refine fields.fds.of_tasks (u := {s with external := k.setTask tid { task with phase := .syscall entry }})
      (fun _ => rfl) (.refl _) (.refl _) (fun other new got => ?_)
    rcases lookup other new got with ⟨rfl, rfl⟩ | ⟨_, was⟩
    · exact ⟨task, found, rfl, rfl⟩
    · exact ⟨new, was, rfl, rfl⟩
  · intro other new got
    rcases lookup other new got with ⟨rfl, rfl⟩ | ⟨_, was⟩
    · exact fields.rseq other task found
    · exact fields.rseq other new was
  · refine ⟨fields.ready.root, ?_, fields.ready.actions⟩
    rw [task?_setTask, if_neg (fun same => child same)]
    exact fields.ready.init

end Installs

namespace Handlers
open Walk Installs

/-- `arch_prctl` (158), issued by the engine. -/
theorem arch_prctl {s : KernelState} {raw answers cpu r} {t : Tid} (gate : ChildGateCalls s)
    (fds : ChildFdTables s) (rseq : NoRseq s) (ready : Files.DeliveryReady s.external)
    (current : s.external.current = some t) (child : t ≠ pid1)
    (engine : childExecutable s t = some 4)
    (ran : Syscalls.execute s.external 158 raw answers cpu = .ok r) :
    Fields s r.kernel ∧ NoRestore r.outcome := by
  refine dispatch_fields (handler := Handler.returning fun raw =>
    growingStacks (ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2)) rfl (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := returning_run body
  refine ⟨?_, good⟩
  have start : Fields s s.external := ⟨gate, fds, rseq, ready⟩
  refine retry_fields
    (P := fun k => Fields s k ∧ k.current = some t ∧ childExecutable {s with external := k} t = some 4)
    (Q := Fields s) (fun k id start count permissions kind held => ?_) (fun held ran => ?_)
    ⟨start, current, engine⟩ inner
  · have quiet := Quiet.grow k id start count permissions kind
    refine ⟨held.1.handled (.of_quiet quiet), quiet.current.trans held.2.1, ?_⟩
    have same : childExecutable
        {s with external := StackGrowth.grow k id start count permissions kind} t =
          childExecutable {s with external := k} t := by
      simp only [childExecutable, KernelData.task?, quiet.tasks]
      cases k.tasks.get? t with
      | none => rfl
      | some task => exact quiet.exe task.space
    rw [same]
    exact held.2.2
  · exact Fields.rebased held.1 held.2.1 child held.2.2 (arch_run _ _ ran)

end Handlers

end ProvableZdr.Gate.Proof
