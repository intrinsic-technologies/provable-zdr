import ProvableZdr.Gate.Proof.Machine.ChildPipeRead
import ProvableZdr.Gate.Proof.Machine.ChildIoctl

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Walk Transfers Contracts.Attempt

/-- At a blocked engine read, the actual input descriptor is either a pipe end or a regular file. -/
private def ReadTargets (k : KernelData) : Prop :=
  ∀ table (d : DescriptorContext k table), k.currentFileTable? = some table →
    (∃ pipe, d.openFile.target = .pipe pipe) ∨ ∃ ino, d.openFile.target = .file ino

/-- Look up the descriptor used by the VFS method, retaining its unsigned argument number. -/
private theorem read_front {ctx last : Context} {fd : Nat}
    {tail : (table : FileTable) → AddressSpace →
      Option (DescriptorContext ctx.kernel table) → SysM Outcome}
    (ran : (getFileTable >>= fun table => getAddressSpace >>= fun space =>
      descriptorContext? ctx.kernel table fd >>= fun d => tail table space d).run ctx =
        .ok (.blocked, last))
    (missing : ∀ t space, BlockEntry.NeverBlocks (tail t space none)) :
    ∃ (table : FileTable) (space : AddressSpace) (d : DescriptorContext ctx.kernel table) (mid : Context),
      ctx.kernel.currentFileTable? = some table ∧ d.descriptor = fd ∧ mid.kernel = ctx.kernel ∧
      (tail table space (some d)).run mid = .ok (.blocked, last) := by
  obtain ⟨t, a, tab, rest⟩ := run_bind_ok ran
  obtain ⟨rfl, table⟩ := run_getFileTable tab
  obtain ⟨sp, b, space, rest⟩ := run_bind_ok rest
  obtain ⟨d, mid, lookup, body⟩ := run_bind_ok rest
  cases d with
  | none => exact (missing t sp body).elim
  | some d =>
    exact ⟨t, sp, d, mid, table, run_descriptorContext lookup,
      (Reads.descriptor _ _ _ lookup).trans (Reads.space space), body⟩

private def ReadParkedAt (k u : KernelData) (fd : Nat) : Prop :=
  ∃ table desc, k.currentFileTable? = some table ∧ table.descriptors.get? fd = some desc ∧
    PipeReadParked k u desc.openFileId

private theorem read_body {ctx last : Context} {args : Read.Arguments} (targets : ReadTargets ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (.blocked, last)) :
    ReadParkedAt ctx.kernel last.kernel args.descriptor.toNat := by
  unfold Read.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, tabled, fd, same, checked⟩ :=
    read_front tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access, start, test, method⟩ := run_bind_ok checked
  have kernel := (checkedRead _ _ _ _ test).trans same
  cases access with
  | error _ => cases method
  | ok access =>
    refine ⟨table, d.entry, tabled, fd ▸ d.descriptorPresent, ?_⟩
    change (FileOperations.read d space args.buffer args.count access).run start = .ok (.blocked, last) at method
    rcases targets table d tabled with ⟨p, pipe⟩ | ⟨ino, regular⟩
    · unfold FileOperations.read at method
      split at method <;> first
        | (rename_i target; rw [pipe] at target; contradiction)
        | (simpa only [kernel] using pipe_read_parked _ _ _ _ _ method)
        | contradiction
    · unfold FileOperations.read at method
      split at method <;> first
        | (rename_i target; rw [regular] at target; contradiction)
        | (apply BlockEntry.NeverBlocks.elim _ method; unfold Read.executeFile; repeat' nonblocking_step)
        | contradiction

private theorem readv_body {ctx last : Context} {args : Readv.Arguments} (targets : ReadTargets ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (.blocked, last)) :
    ReadParkedAt ctx.kernel last.kernel args.descriptor.toNat := by
  unfold Readv.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, tabled, fd, same, checked⟩ :=
    read_front tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access, start, test, method⟩ := run_bind_ok checked
  have kernel := (checkedReadVector _ _ test).trans same
  cases access with
  | error _ => cases method
  | ok access =>
    refine ⟨table, d.entry, tabled, fd ▸ d.descriptorPresent, ?_⟩
    rcases targets table d tabled with ⟨p, pipe⟩ | ⟨ino, regular⟩
    · simp only [FileOperations.readv, pipe] at method
      simpa only [kernel] using pipe_readv_parked _ _ _ _ _ method
    · simp only [FileOperations.readv, regular] at method
      exact BlockEntry.NeverBlocks.elim (BlockEntry.NeverBlocks.map_returns _) method

private theorem read_targets {s : KernelState} {k tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (engine : childExecutable s tid = some 4) (quiet : Quiet s.external k)
    (files : k.openFiles = s.external.openFiles) : ReadTargets k := by
  obtain ⟨cur, row, _⟩ := pendingSyscall_lookup call
  have active := quiet.current.trans cur
  have here : k.task? tid = some call.task := by simpa only [KernelData.task?, quiet.tasks] using row
  intro table d selected
  have tab : k.fileTable? call.task.fileTable = some table := by
    simpa only [KernelData.currentFileTable?, KernelData.currentTask?, active, here, Option.bind_some] using selected
  have tabled : s.external.fileTable? call.task.fileTable = some table := by
    simpa only [KernelData.fileTable?, quiet.tables] using tab
  have opened := d.openFilePresent
  rw [files] at opened
  have got : descriptorFile? s tid d.descriptor = some d.openFile := by
    simp only [descriptorFile?, Option.bind_eq_bind, row, Option.bind_some, tabled,
      d.descriptorPresent, opened]
  rcases mi.childFds.engine tid d.descriptor d.openFile child engine got with stdio | ⟨_, regular, _⟩
  · rcases stdio with ⟨_, _, p, pipe⟩ | ⟨_, _, p, pipe⟩ <;> exact .inl ⟨p, pipe⟩
  · rcases regular with reg | reg <;> exact .inr ⟨_, reg⟩

private theorem waits_of_task_rows {s u : KernelState} (old : BlockedReadPipe s)
    (tables : ∀ id, u.external.fileTable? id = s.external.fileTable? id)
    (exe : ∀ id, (u.external.space? id).bind (·.executable) = (s.external.space? id).bind (·.executable))
    (rows : ∀ id t, u.external.task? id = some t →
      ∃ b, s.external.task? id = some b ∧ t.space = b.space ∧ t.fileTable = b.fileTable ∧ t.phase = b.phase) :
    BlockedReadPipe u := by
  intro tid t e w child engine row phase number
  obtain ⟨b, was, space, table, saved⟩ := rows tid t row
  have before := (childExecutable_of_task exe row was space).symm.trans engine
  obtain ⟨id, pipe, slot⟩ := old child before was (saved.symm.trans phase) number
  refine ⟨id, pipe, ?_⟩
  simpa only [descriptorId, row, was, table, tables, Option.bind_eq_bind, Option.bind_some] using slot

private theorem waits_quiet {s : KernelState} {k} (old : BlockedReadPipe s) (quiet : Quiet s.external k) :
    BlockedReadPipe {s with external := k} := by
  apply waits_of_task_rows old (fun id => congrArg (·.get? id) quiet.tables) quiet.exe
  intro id t row
  exact ⟨t, by simpa only [KernelData.task?, quiet.tasks] using row, rfl, rfl, rfl⟩

private theorem read_at_waits {s : KernelState} {k u tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (quiet : Quiet s.external k)
    (effect : ReadParkedAt k u ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat) :
    BlockedReadPipe {s with external := u} := by
  obtain ⟨table, desc, tabled, slot, parked⟩ := effect
  obtain ⟨cur, was, pending⟩ := pendingSyscall_lookup call
  have selected := quiet.current.trans cur
  have row : k.task? tid = some call.task := by simpa only [KernelData.task?, quiet.tasks] using was
  apply parked.readWaits (s := {s with external := k}) (waits_quiet mi.childFds.readWaits quiet)
  intro id t e active found phase _ _ _
  cases Option.some.inj (selected.symm.trans active)
  cases Option.some.inj (row.symm.trans found)
  cases pending.symm.trans phase
  have inTable : k.fileTable? call.task.fileTable = some table := by
    simpa only [KernelData.currentFileTable?, KernelData.currentTask?, selected, row, Option.bind_some] using tabled
  simp only [descriptorId, row, inTable, slot, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- A blocked engine read or readv preserves the relation between every blocked read and its
input descriptor, including when user-stack growth retries the original dispatch. -/
theorem engine_read_blocked {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (engine : childExecutable s tid = some 4)
    (read : Engine.syscallNumber call.entry.context = 0 ∨ Engine.syscallNumber call.entry.context = 19)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) : BlockedReadPipe {s with external := r.kernel} := by
  let site (k : KernelData) := Quiet s.external k
  have grow : ∀ k id st count pm kind, site k → site (StackGrowth.grow k id st count pm kind) :=
    fun _ _ _ _ _ _ q => q.trans (Quiet.grow ..)
  rcases read with scalar | vector
  · rw [scalar] at ran
    obtain ⟨ctx, last, ⟨tables, quiet⟩, body, kernel⟩ := blocked_catalog_body_at
      (op := fun a => Read.execute (Read.Arguments.decode a)) site (Quiet.refl _) grow rfl ran blocked
    have targets := read_targets mi call child engine quiet tables.openFiles
    rw [kernel]
    exact @read_at_waits s ctx.kernel last.kernel tid mi call quiet (read_body targets body)
  · rw [vector] at ran
    obtain ⟨ctx, last, ⟨tables, quiet⟩, body, kernel⟩ := blocked_catalog_body_at
      (op := fun a => Readv.execute (Readv.Arguments.decode a)) site (Quiet.refl _) grow rfl ran blocked
    have targets := read_targets mi call child engine quiet tables.openFiles
    rw [kernel]
    exact @read_at_waits s ctx.kernel last.kernel tid mi call quiet (readv_body targets body)

/-- A successful blocking completion deschedules the caller. The optional rseq refresh
changes neither its wait nor its descriptor table. -/
theorem readWaits_complete_blocked {s u : KernelState} {tid es} {r : Syscalls.Result}
    (old : BlockedReadPipe {s with external := r.kernel}) (blocked : r.outcome = .blocked)
    (step : Engine.completeSyscall P s tid r = .next u es) : BlockedReadPipe u := by
  simp only [Engine.completeSyscall, blocked, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step
  · cases step
    exact @old
  · split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    apply waits_of_task_rows (s := {s with external := r.kernel})
      (u := {s with external := {Rseq.scheduleRefreshFor r.kernel tid with current := none}})
      old (fun _ => rfl) (fun _ => rfl)
    intro id t row
    change (r.kernel.modifyTask tid Rseq.scheduleRefresh).task? id = some t at row
    rw [task?_modifyTask] at row
    split at row
    · rename_i same
      subst id
      obtain ⟨b, hit, rfl⟩ := Option.map_eq_some_iff.mp row
      exact ⟨b, hit, rfl, rfl, rfl⟩
    · exact ⟨t, row, rfl, rfl, rfl⟩

end ProvableZdr.Gate.Proof.ChildFds
