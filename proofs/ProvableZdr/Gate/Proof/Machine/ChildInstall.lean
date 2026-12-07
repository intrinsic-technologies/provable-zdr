import ProvableZdr.Gate.Proof.Machine.ChildDescriptors

/-! # Leaves that install a descriptor

A handler that gives the caller a descriptor does not leave `Handled`: a table gains an entry.
These leaves are proved on the two fields directly (`Fields`), and the driver sweep that follows a
returning handler is `Handled` (`Fields.handled`).

`dup2` (33) is issued by the forked gate copy only. It installs, without close-on-exec, the
description its source descriptor names (`Replaced`); the premise `ChildDup2Sources` says that
description is the pipe end the target descriptor must hold. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The two child fields, and readiness for default delivery, on a kernel reached inside a reply
to `s`. -/
structure Fields (s : KernelState) (u : KernelData) : Prop where
  gate : ChildGateCalls {s with external := u}
  fds : ChildFdTables {s with external := u}
  rseq : NoRseq {s with external := u}
  ready : Files.DeliveryReady u

theorem Fields.handled {s : KernelState} {a b : KernelData} (fields : Fields s a)
    (handled : Handled a b) : Fields s b :=
  ⟨fields.gate.of_replied (u := {s with external := b}) handled.replied,
    fields.fds.of_replied (u := {s with external := b}) handled.replied,
    fields.rseq.of_replied (u := {s with external := b}) handled.replied,
    handled.ready fields.ready⟩

theorem Fields.reply {s : KernelState} {r : Syscalls.Result} (fields : Fields s r.kernel)
    (kept : Walk.NoRestore r.outcome) : ReplyEffect s r :=
  ⟨fields.gate, fields.fds, fields.rseq, fields.ready, kept.1⟩

namespace Walk

/-- A catalog dispatch whose handler is proved on the fields; the driver sweep is `Handled`. -/
theorem dispatch_fields {s : KernelState} {k : KernelData} {nr : BitVec 64}
    {raw answers cpu result} {handler : Handler} {post : Outcome → Prop}
    (which : catalog.lookup nr = some handler)
    (footprint : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      Fields s last.kernel ∧ post out)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    Fields s result.kernel ∧ post result.outcome := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only at done
  cases eq : (withDriverReleaseOnReturn (handler raw)).run
      { kernel := k, answers := answers, cpu := cpu } with
  | error stop => rw [eq] at done; cases done
  | ok pair =>
    obtain ⟨out, ctx⟩ := pair
    rw [eq] at done
    have shape : result.kernel = ctx.kernel ∧ result.outcome = out := by
      rw [show ∀ (x : Outcome × Context) (f : Outcome × Context → Except Stop Result),
        (Except.ok x >>= f) = f x from fun _ _ => rfl] at done
      dsimp only at done
      split at done
      · first
          | cases done
          | simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at done
      · cases done; exact ⟨rfl, rfl⟩
    rw [shape.1, shape.2]
    unfold withDriverReleaseOnReturn at eq
    obtain ⟨inner, mid, bodyRan, rest⟩ := run_bind_ok eq
    obtain ⟨fields, good⟩ := footprint bodyRan
    dsimp only at rest
    split at rest
    · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
      obtain ⟨same, _⟩ := run_getCurrentTask got
      subst same
      obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
      cases tail
      exact ⟨fields.handled (driver _ sweep), good⟩
    · cases rest
      exact ⟨fields, good⟩

theorem Reads.run {α : Type} {op : SysM α} {ctx last : Context} {v : α} (reads : Reads op)
    (ran : op.run ctx = .ok (v, last)) : last.kernel = ctx.kernel := reads ran

theorem Reads.current : Reads getCurrent := by unfold getCurrent; repeat' reads_step

theorem Reads.limit (resource : Nat) : Reads (LinuxUser.Syscalls.Files.resourceLimit resource) := by
  unfold LinuxUser.Syscalls.Files.resourceLimit getProcess Recorded.require liftRequire
  repeat' reads_step

end Walk

/-! ## Table lookups after an update -/

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem fileTable?_modifyFileTable (k : KernelData) (id other : FileTableId)
    (f : FileTable → FileTable) :
    (k.modifyFileTable id f).fileTable? other =
      if other = id then (k.fileTable? id).map f else k.fileTable? other := by
  simp only [KernelData.fileTable?, KernelData.modifyFileTable, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify]
  by_cases same : other = id
  · subst same
    simp [Std.ReflCmp.compare_self]
  · have ne : compare id other ≠ .eq :=
      fun eq => same (Std.LawfulEqCmp.eq_of_compare eq).symm
    simp [ne, same]

theorem descriptors_insert (table : FileTable) (fd other : DescriptorNumber)
    (entry : DescriptorEntry) :
    (table.insert fd entry).descriptors.get? other =
      if other = fd then some entry else table.descriptors.get? other := by
  simp only [FileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  by_cases same : other = fd
  · subst same
    simp [Std.ReflCmp.compare_self]
  · have ne : compare fd other ≠ .eq := fun eq => same (Nat.compare_eq_eq.mp eq).symm
    simp [ne, same]

/-! ## `dup2` (33) -/

namespace Installs
open LinuxUser.Syscalls.Files Walk Transfers

theorem Reads.replacementChoice (table : FileTable) (ceiling : Option Nat)
    (fd : DescriptorNumber) (shared : Bool) :
    Reads (DescriptorReplacement.Choice.read table ceiling fd shared) := by
  unfold DescriptorReplacement.Choice.read
  repeat' reads_step

/-- What a descriptor replacement leaves when it installs: descriptor `new` of the caller's table
names the description its descriptor `old` names, with the given close-on-exec flag, and the
description `new` named before may have been released. -/
def Replaced (k u : KernelData) (old new : DescriptorNumber) (flag : Bool) : Prop :=
  ∃ table caller, ∃ d : DescriptorContext k table,
    k.currentFileTable? = some table ∧ k.currentTask? = some caller ∧ d.descriptor = old ∧
    (u = k.modifyFileTable caller.fileTable (·.insert new ⟨d.entry.openFileId, flag⟩) ∨
      ∃ released es, (k.modifyFileTable caller.fileTable
        (·.insert new ⟨d.entry.openFileId, flag⟩)).releaseOpenFileCheckedE released = .ok (u, es))

private theorem replacement_effect_result {k : KernelData} {caller : Task} {table : FileTable}
    {ceiling : Option Nat} {shared : Bool} {old : DescriptorContext k table}
    {replaced : Option (DescriptorContext k table)} {new : DescriptorNumber} {flag : Bool}
    {choice : DescriptorReplacement.Choice table ceiling new shared}
    {res : LinuxUser.Syscalls.Effect}
    {es : List Event}
    (ran : DescriptorReplacement.effectE k caller old replaced new flag choice = .ok (res, es)) :
    (res.value.msb = true ∧ res.kernel = k) ∨
      res.value = (BitVec.ofNat 32 new).signExtend 64 ∧
      (res.kernel = k.modifyFileTable caller.fileTable (·.insert new ⟨old.entry.openFileId, flag⟩) ∨
      ∃ released es', (k.modifyFileTable caller.fileTable
        (·.insert new ⟨old.entry.openFileId, flag⟩)).releaseOpenFileCheckedE released =
          .ok (res.kernel, es')) := by
  cases choice <;> simp only [DescriptorReplacement.effectE] at ran
  case growthFailed error allowed => cases ran; cases error <;> exact .inl ⟨by dsimp only [Effect.returning]; decide,rfl⟩
  case busy reserved => cases ran; exact .inl ⟨by dsimp only [Effect.returning]; decide,rfl⟩
  all_goals
    cases stage : DescriptorReplacement.installE k caller old replaced new flag with
    | error err => rw [stage] at ran; contradiction
    | ok pair =>
      obtain ⟨u, ev⟩ := pair
      rw [stage] at ran
      cases ran
      refine Or.inr ⟨rfl,?_⟩
      cases replaced with
      | none => cases stage; exact .inl rfl
      | some desc => exact .inr ⟨desc.entry.openFileId, _, stage⟩

/-- A successful replacement returns the installed descriptor. Every errno leaves
the original kernel and has its sign bit set. -/
theorem replacement_result {old new : DescriptorNumber} {flag : Bool} {ctx last : Context}
    {v : BitVec 64}
    (ran : (DescriptorReplacement.execute old new flag).run ctx = .ok (v, last)) :
    (v.msb = true ∧ last.kernel = ctx.kernel) ∨
      v = (BitVec.ofNat 32 new).signExtend 64 ∧ Replaced ctx.kernel last.kernel old new flag := by
  rw [DescriptorReplacement.execute_eq] at ran
  unfold DescriptorReplacement.executeE at ran
  have tail := run_get_bind ran
  clear ran
  dsimp only at tail
  obtain ⟨table, c1, tableRan, tail⟩ := run_bind_ok tail
  have found := (run_getFileTable tableRan).2
  have k1 := Reads.table tableRan
  obtain ⟨limit, c2, limitRan, tail⟩ := run_bind_ok tail
  have k2 := (Reads.limit _ limitRan).trans k1
  split at tail
  · cases tail; exact .inl ⟨by decide, k2⟩
  obtain ⟨looked, c3, dRan, tail⟩ := run_bind_ok tail
  have k3 := (Reads.descriptor _ _ _ dRan).trans k2
  cases looked with
  | none => cases tail; exact .inl ⟨by decide, k3⟩
  | some d =>
    have named := run_descriptorContext dRan
    dsimp only at tail
    obtain ⟨replaced, c4, rRan, tail⟩ := run_bind_ok tail
    have k4 := (Reads.descriptor _ _ _ rRan).trans k3
    split at tail
    · cases tail; exact .inl ⟨by decide, k4⟩
    obtain ⟨callerTid, c5, curRan, tail⟩ := run_bind_ok tail
    have k5 := (Reads.current curRan).trans k4
    obtain ⟨caller, c6, taskRan, tail⟩ := run_bind_ok tail
    have callerFound := (run_getCurrentTask taskRan).2
    rw [k5] at callerFound
    have k6 := (Reads.task taskRan).trans k5
    obtain ⟨choice, c7, choiceRan, tail⟩ := run_bind_ok tail
    have k7 := (Reads.replacementChoice _ _ _ _ choiceRan).trans k6
    cases h : DescriptorReplacement.effectE ctx.kernel caller d replaced new flag choice with
    | error err =>
      rw [h] at tail
      repeat' first | (cases tail; done) | split at tail
    | ok pair =>
      obtain ⟨result, events⟩ := pair
      rw [h] at tail
      have landed : v = result.value ∧ last.kernel = result.kernel := by
        repeat' first | (cases tail; done) | (cases tail; exact ⟨rfl,rfl⟩) | split at tail
      rw [landed.1,landed.2]
      rcases replacement_effect_result h with err | ⟨value,placed | ⟨released,es,released_ok⟩⟩
      · exact Or.inl err
      · exact Or.inr ⟨value,table,caller,d,found,callerFound,named,.inl placed⟩
      · exact Or.inr ⟨value,table,caller,d,found,callerFound,named,.inr ⟨released,es,released_ok⟩⟩

theorem replacement_run {old new : DescriptorNumber} {flag : Bool} {ctx last : Context}
    {v : BitVec 64} (ran : (DescriptorReplacement.execute old new flag).run ctx = .ok (v,last)) :
    last.kernel = ctx.kernel ∨ Replaced ctx.kernel last.kernel old new flag :=
  (replacement_result ran).imp And.right And.right

/-- The gate calls dup2 with different source and destination descriptors. -/
theorem dup2_distinct_result (args : Dup2.Arguments) {ctx last : Context} {v : BitVec 64}
    (different : args.oldDescriptor ≠ args.newDescriptor)
    (ran : (Dup2.execute args).run ctx = .ok (v,last)) :
    (v.msb = true ∧ last.kernel = ctx.kernel) ∨
      v = args.newDescriptor.signExtend 64 ∧
      Replaced ctx.kernel last.kernel args.oldDescriptor.toNat args.newDescriptor.toNat false := by
  simp only [Dup2.execute, different, ↓reduceIte] at ran
  simpa using replacement_result ran

theorem dup2_run (args : Dup2.Arguments) {ctx last : Context} {v : BitVec 64}
    (ran : (Dup2.execute args).run ctx = .ok (v, last)) :
    last.kernel = ctx.kernel ∨
      Replaced ctx.kernel last.kernel args.oldDescriptor.toNat args.newDescriptor.toNat false := by
  unfold Dup2.execute at ran
  split at ran
  · left
    refine Reads.run ?_ ran
    repeat' first
      | with_reducible exact Reads.table
      | with_reducible apply Reads.descriptor
      | reads_step
  · exact replacement_run ran

/-- Pending and blocked calls read only the tasks, the selected task and the address spaces. -/
theorem gate_of_same {s : KernelState} {u : KernelData} (old : ChildGateCalls s)
    (tasks : u.tasks = s.external.tasks) (spaces : u.spaces = s.external.spaces)
    (current : u.current = s.external.current)
    (execs : u.pendingExecs = s.external.pendingExecs := by rfl) :
    ChildGateCalls {s with external := u} := by
  have exe (tid : Tid) : childExecutable {s with external := u} tid = childExecutable s tid := by
    simp only [childExecutable, KernelData.task?, KernelData.space?, tasks, spaces]
  refine ⟨?_, ?_, fun task found => by
    rw [exe]; exact old.init task (by simpa only [KernelData.task?, tasks] using found),
    by rw [execs]; exact old.noExec⟩
  · intro tid child ref gate
    obtain ⟨selected, found, pending⟩ := pendingSyscall_lookup ref
    rw [exe] at gate
    have was : s.external.task? tid = some ref.task := by
      simpa only [KernelData.task?, tasks] using found
    obtain ⟨prior, _, _, entry⟩ := pendingSyscall?_of (current.symm.trans selected) was pending
    exact entry ▸ old.pending tid child prior gate
  · intro tid new entry child found waits gate
    rw [exe] at gate
    exact old.waiting tid new entry child (by simpa only [KernelData.task?, tasks] using found)
      waits gate

/-- The fields after a replacement by a child that is not the engine: the installed descriptor
is kept across `execve` and names the description `stdio` classifies. -/
theorem Fields.replaced {s : KernelState} {u : KernelData} {old new : DescriptorNumber} {t : Tid}
    (gate : ChildGateCalls s) (fds : ChildFdTables s) (rseq : NoRseq s)
    (ready : Files.DeliveryReady s.external)
    (sockets : OnlyVsockSockets s.external) (current : s.external.current = some t)
    (child : t ≠ pid1)
    (stdio : ∀ file, descriptorFile? s t old = some file → ChildStdio new file)
    (placed : Replaced s.external u old new false) : Fields s u := by
  obtain ⟨table, caller, d, tableFound, callerFound, named, how⟩ := placed
  have taskFound : s.external.task? t = some caller := by
    simpa only [KernelData.currentTask?, current, Option.bind_some] using callerFound
  have tableOf : s.external.fileTable? caller.fileTable = some table := by
    simpa only [KernelData.currentFileTable?, callerFound, Option.bind_some] using tableFound
  have present := d.descriptorPresent
  rw [named] at present
  have source : descriptorFile? s t old = some d.openFile := by
    simp only [descriptorFile?, Option.bind_eq_bind, taskFound, Option.bind_some, tableOf, present,
      d.openFilePresent]
  have good := stdio _ source
  have slot_of {id : FileTableId} {after : FileTable} {fd : DescriptorNumber}
      {entry : DescriptorEntry}
      (tabled : (s.external.modifyFileTable caller.fileTable
        (·.insert new ⟨d.entry.openFileId, false⟩)).fileTable? id = some after)
      (slot : after.descriptors.get? fd = some entry) :
      (∃ before, s.external.fileTable? id = some before ∧
          before.descriptors.get? fd = some entry) ∨
        (id = caller.fileTable ∧ fd = new ∧ entry = ⟨d.entry.openFileId, false⟩) := by
    rw [fileTable?_modifyFileTable] at tabled
    split at tabled
    · rename_i same
      subst same
      rw [tableOf] at tabled
      cases tabled
      rw [descriptors_insert] at slot
      split at slot
      · rename_i here
        cases slot
        exact .inr ⟨rfl, here, rfl⟩
      · exact .inl ⟨table, tableOf, slot⟩
    · exact .inl ⟨after, tabled, slot⟩
  have readyKept : ReadyKept s.external (s.external.modifyFileTable caller.fileTable
      (·.insert new ⟨d.entry.openFileId, false⟩)) := ReadyKept.same
  have base : Fields s (s.external.modifyFileTable caller.fileTable
      (·.insert new ⟨d.entry.openFileId, false⟩)) := by
    refine ⟨gate_of_same gate rfl rfl rfl, ⟨?_, ?_, ?_, ?_⟩, rseq, readyKept ready⟩
    · intro task tbl fd entry found tabled slot opened
      rcases slot_of tabled slot with ⟨before, was, prior⟩ | ⟨same, _, _⟩
      · exact fds.parent task before fd entry found was prior opened
      · exact (fds.own t caller task child taskFound found same.symm).elim
    · intro tid task tbl fd entry file kid found exe tabled slot opened
      rcases slot_of tabled slot with ⟨before, was, prior⟩ | ⟨_, rfl, rfl⟩
      · exact fds.gate tid task before fd entry file kid found exe was prior opened
      · have same : file = d.openFile := Option.some.inj (opened.symm.trans d.openFilePresent)
        subst same
        exact ⟨fun _ => good, fun closes => Bool.noConfusion closes⟩
    · intro tid fd file kid engine held
      simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
      obtain ⟨task, found, tbl, tabled, entry, slot, opened⟩ := held
      rcases slot_of tabled slot with ⟨before, was, prior⟩ | ⟨_, rfl, rfl⟩
      · refine fds.engine tid fd file kid engine ?_
        simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
        exact ⟨task, found, before, was, entry, prior, opened⟩
      · have same : file = d.openFile := Option.some.inj (opened.symm.trans d.openFilePresent)
        subst same
        exact .inl good
    · exact fds.own
  rcases how with rfl | ⟨released, es, ran⟩
  · exact base
  · exact base.handled (.of_quiet (Quiet.releaseChecked (fun id sock got => sockets id sock got) ran))

end Installs

namespace Handlers
open Walk Installs

/-- `dup2` (33), issued by a child that is not the engine: the description the source descriptor
names satisfies `ChildStdio` at the target (`ChildDup2Sources`). -/
theorem dup2 {s : KernelState} {raw answers cpu r} {t : Tid} (gate : ChildGateCalls s)
    (fds : ChildFdTables s) (rseq : NoRseq s) (ready : Files.DeliveryReady s.external)
    (sockets : OnlyVsockSockets s.external) (current : s.external.current = some t)
    (child : t ≠ pid1)
    (stdio : ∀ file, descriptorFile? s t (raw.arg1.setWidth 32).toNat = some file →
      ChildStdio (raw.arg2.setWidth 32).toNat file)
    (ran : Syscalls.execute s.external 33 raw answers cpu = .ok r) :
    Fields s r.kernel ∧ NoRestore r.outcome := by
  refine dispatch_fields (handler := Handler.returning fun raw =>
    LinuxUser.Syscalls.Files.Dup2.execute (LinuxUser.Syscalls.Files.Dup2.Arguments.decode raw))
    rfl (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := returning_run body
  refine ⟨?_, good⟩
  rcases dup2_run _ inner with same | placed
  · rw [same]
    exact ⟨gate, fds, rseq, ready⟩
  · exact Fields.replaced gate fds rseq ready sockets current child stdio placed

end Handlers

end ProvableZdr.Gate.Proof
