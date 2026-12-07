import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWArms
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWSend
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWPipe

/-! # The sink's bytes across `read` (0) and `write` (1)

A `read` keeps the bytes queued on pipe `sink`, unless it read a pipe descriptor of the caller and
returned a count, with the caller's task row unchanged (`read_row`). A `write` keeps them unless its
descriptor names a pipe (`write_row`). Every other arm keeps the pipe table: a regular file, a tty,
an eventfd, a timerfd and a driver file by their walks, a socket by the AF_VSOCK paths
(`SinkRWSend`), where a send needs a kernel ready for default delivery for its `SIGPIPE`. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open SinkDispatch (KeepB PipeAt CurrentKept)
open SinkRead (bytesOf from_run)

set_option maxRecDepth 8000

/-! ## Transport lemmas -/

theorem pipeAt_of {k : KernelData} {table : FileTable} (found : k.currentFileTable? = some table)
    (d : Files.DescriptorContext k table) {id : PipeId} (target : d.openFile.target = .pipe id) :
    PipeAt k d.descriptor := by
  unfold KernelData.currentFileTable? KernelData.currentTask? at found
  cases cur : k.current with
  | none => simp [cur] at found
  | some tid =>
    cases tk : k.task? tid with
    | none => simp [cur, tk] at found
    | some task =>
      simp only [cur, tk, Option.bind_some] at found
      exact ⟨tid, task, table, d.entry, d.openFile, id, cur, tk, found, d.descriptorPresent,
        d.openFilePresent, target⟩

theorem pipeAt_congr {k u : KernelData} (cur : u.current = k.current) (ts : u.tasks = k.tasks)
    (ft : u.fileTables = k.fileTables) (opened : u.openFiles = k.openFiles) {fd : Nat}
    (h : PipeAt u fd) : PipeAt k fd := by
  obtain ⟨tid, task, table, entry, f, id, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨tid, task, table, entry, f, id, by rw [← cur]; exact h1, ?_, ?_, h4,
    by rw [← opened]; exact h5, h6⟩
  · unfold KernelData.task? at h2 ⊢; rw [← ts]; exact h2
  · unfold KernelData.fileTable? at h3 ⊢; rw [← ft]; exact h3

theorem currentKept_congr {k m u : KernelData} (cur : m.current = k.current) (ts : m.tasks = k.tasks)
    (h : CurrentKept m u) : CurrentKept k u := by
  intro tid hc
  rw [h tid (by rw [cur]; exact hc)]
  unfold KernelData.task?; rw [ts]

theorem keepB_congr {sink : PipeId} {k m u : KernelData} (same : m.pipes = k.pipes)
    (h : KeepB sink m u) : KeepB sink k u := by
  rcases h with h | h
  · left; rw [h]; unfold bytesOf KernelData.pipe?; rw [same]
  · exact .inr h

/-- The kernel facts a stack growth keeps that the rows use. -/
structure Grown (c k : KernelData) : Prop where
  pipes : k.pipes = c.pipes
  tasks : k.tasks = c.tasks
  current : k.current = c.current
  fileTables : k.fileTables = c.fileTables
  openFiles : k.openFiles = c.openFiles
  sockets : OnlyVsockSockets k

theorem Grown.grow {c k : KernelData} (h : Grown c k) (id start count perm kind) :
    Grown c (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow
  split
  · exact h
  · exact ⟨h.pipes, h.tasks, h.current, h.fileTables, h.openFiles, h.sockets⟩

theorem ready_grow {k : KernelData} (h : Files.DeliveryReady k) (id start count perm kind) :
    Files.DeliveryReady (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow
  split
  · exact h
  · exact ⟨h.root, h.init, h.actions⟩

/-! ## The pipe arm of `read` -/

theorem pipe_arm (sink : PipeId) {k : KernelData} {table : FileTable}
    (found : k.currentFileTable? = some table) (d : Files.DescriptorContext k table) {id : PipeId}
    (target : d.openFile.target = .pipe id) {c last : Context} {out : Syscalls.Outcome} {buffer count : BitVec 64}
    (prior : PipesEq k c.kernel) (tk : c.kernel.tasks = k.tasks)
    (ran : (Pipe.read d.entry.openFileId d.openFile id buffer count).run c = .ok (out, last)) :
    KeepB sink k last.kernel ∨
      (PipeAt k d.descriptor ∧ CurrentKept k last.kernel ∧
        ∃ n : Nat, n < 2^63 ∧ out = .returns (BitVec.ofNat 64 n)) := by
  obtain ⟨others, own⟩ := SinkRWPipe.pipeRead_sink sink _ _ _ _ _ ran
  by_cases same : sink = id
  · subst same
    rcases own with h | ⟨ret, ts⟩
    · exact .inl (KeepB.of_bytes (h.trans (SinkRead.bytesOf_of_pipes prior)))
    · exact .inr ⟨pipeAt_of found d target, CurrentKept.of_tasks (ts.trans tk), ret⟩
  · exact .inl (KeepB.of_bytes ((SinkRead.bytesOf_of_pipe (others same)).trans
      (SinkRead.bytesOf_of_pipes prior)))

theorem pipeAt_write {k : KernelData} {table : FileTable} (found : k.currentFileTable? = some table)
    (d : Files.DescriptorContext k table) {id : PipeId} (target : d.openFile.target = .pipe id)
    {c last : Context} {out : Syscalls.Outcome} {buffer count : BitVec 64}
    (_ran : (Pipe.write d.entry.openFileId d.openFile id buffer count).run c = .ok (out, last)) :
    PipeAt k d.descriptor :=
  pipeAt_of found d target

/-! ## The bodies -/

set_option maxHeartbeats 8000000 in
theorem read_body (sink : PipeId) (args : Files.Read.Arguments) {ctx last : Context}
    {out : Syscalls.Outcome} (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Files.Read.execute args).run ctx = .ok (out, last)) :
    KeepB sink ctx.kernel last.kernel ∨
      (PipeAt ctx.kernel args.descriptor.toNat ∧ CurrentKept ctx.kernel last.kernel ∧
        ∃ n : Nat, n < 2^63 ∧ out = .returns (BitVec.ofNat 64 n)) := by
  unfold Files.Read.execute at ran
  have ran0 := ProvableZdr.Gate.Proof.Transfers.run_get_bind ran
  clear ran
  dsimp only at ran0
  obtain ⟨table, c1, tableRun, ran1⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran0
  obtain ⟨e1, found⟩ := ProvableZdr.Gate.Proof.Transfers.run_getFileTable tableRun
  obtain ⟨space, c2, spaceRun, ran2⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran1
  obtain ⟨d, c3, fdRun, ran3⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran2
  have k3 : c3.kernel = ctx.kernel := by
    rw [ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun,
      ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun, e1]
  cases d with
  | none =>
    cases ran3
    exact .inl (KeepB.of_eq (by unfold PipesEq; rw [k3]))
  | some d =>
    have fd := ProvableZdr.Gate.Proof.Transfers.run_descriptorContext fdRun
    obtain ⟨choice, c4, checked, ran4⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran3
    have k4 : c4.kernel = ctx.kernel :=
      (ProvableZdr.Gate.Proof.Transfers.checkedRead _ _ _ _ checked).trans k3
    have prior : PipesEq ctx.kernel c4.kernel := by unfold PipesEq; rw [k4]
    have sockets4 : OnlyVsockSockets c4.kernel := by rw [k4]; exact sockets
    have tk : c4.kernel.tasks = ctx.kernel.tasks := by rw [k4]
    cases choice with
    | error err =>
      cases ran4
      exact .inl (KeepB.of_eq prior)
    | ok access =>
      change (Files.FileOperations.read d space args.buffer args.count access).run c4 =
        .ok (out, last) at ran4
      unfold Files.FileOperations.read at ran4
      split at ran4 <;> first
        | exact .inl (KeepB.of_eq (SinkRWArms.readFile _ _ _ _ prior ran4))
        | exact .inl (KeepB.of_eq (SinkRWArms.readTty _ _ _ _ _ _ _ prior ran4))
        | exact .inl (KeepB.of_eq (Pre.trans prior (SinkRWArms.eventfdRead _ _ _ _ _ ran4)))
        | exact .inl (KeepB.of_eq (Pre.trans prior (SinkRWArms.timerfdRead _ _ _ _ _ ran4)))
        | exact (pipe_arm sink found d (by assumption) prior tk ran4).imp_right
            (fun h => ⟨fd ▸ h.1, h.2⟩)
        | (cases ran4; done)
        | skip
      all_goals first
        | (split at ran4
           · cases ran4; exact .inl (KeepB.of_eq prior)
           · exact .inl (KeepB.of_eq (Pre.trans prior
              (SinkRWArms.socketReceive_pipes _ _ sockets4 ran4))))
        | exact .inl (KeepB.of_eq (Pre.trans prior (from_run (R := PipesEq) (by repeat' hwalk) ran4)))

set_option maxHeartbeats 8000000 in
theorem write_body (sink : PipeId) (args : Files.Write.Arguments) {ctx last : Context}
    {out : Syscalls.Outcome} (sockets : OnlyVsockSockets ctx.kernel)
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Write.execute args).run ctx = .ok (out, last)) :
    KeepB sink ctx.kernel last.kernel ∨ PipeAt ctx.kernel args.descriptor.toNat := by
  unfold Files.Write.execute at ran
  have ran0 := ProvableZdr.Gate.Proof.Transfers.run_get_bind ran
  clear ran
  dsimp only at ran0
  obtain ⟨table, c1, tableRun, ran1⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran0
  obtain ⟨e1, found⟩ := ProvableZdr.Gate.Proof.Transfers.run_getFileTable tableRun
  obtain ⟨space, c2, spaceRun, ran2⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran1
  obtain ⟨d, c3, fdRun, ran3⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran2
  have k3 : c3.kernel = ctx.kernel := by
    rw [ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun,
      ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun, e1]
  cases d with
  | none =>
    cases ran3
    exact .inl (KeepB.of_eq (by unfold PipesEq; rw [k3]))
  | some d =>
    have fd := ProvableZdr.Gate.Proof.Transfers.run_descriptorContext fdRun
    obtain ⟨choice, c4, checked, ran4⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran3
    have k4 : c4.kernel = ctx.kernel :=
      (ProvableZdr.Gate.Proof.Transfers.checkedWrite _ _ _ _ checked).trans k3
    have prior : PipesEq ctx.kernel c4.kernel := by unfold PipesEq; rw [k4]
    have sockets4 : OnlyVsockSockets c4.kernel := by rw [k4]; exact sockets
    have ready4 : Files.DeliveryReady c4.kernel := by rw [k4]; exact ready
    cases choice with
    | error err =>
      cases ran4
      exact .inl (KeepB.of_eq prior)
    | ok access =>
      change (Files.FileOperations.write d space args.buffer args.count access).run c4 =
        .ok (out, last) at ran4
      unfold Files.FileOperations.write at ran4
      split at ran4 <;> first
        | exact .inl (KeepB.of_eq (SinkRWArms.writeFile _ _ _ _ prior ran4))
        | exact .inl (KeepB.of_eq (SinkRWArms.writeTty _ _ _ _ _ _ _ prior ran4))
        | exact .inl (KeepB.of_eq (Pre.trans prior (SinkRWArms.eventfdWrite _ _ _ _ _ ran4)))
        | exact .inr (fd ▸ pipeAt_write found d (by assumption) ran4)
        | exact .inl (KeepB.of_eq (Pre.trans prior
            (SinkRWSend.socketSend_pipes _ _ sockets4 ready4 ran4)))
        | (cases ran4; done)
        | skip
      all_goals
        exact .inl (KeepB.of_eq (Pre.trans prior (from_run (R := PipesEq) (by repeat' hwalk) ran4)))

/-! ## The rows -/

/-- Syscall 0 (`read`): the sink's bytes are kept, or the call read a pipe descriptor of the
caller and returned a count with the caller's task row unchanged. -/
theorem read_row (sink : PipeId) (raw : RawArguments) {ctx last : Context} {out : Syscalls.Outcome}
    (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (growingStacks (Files.Read.execute (Files.Read.Arguments.decode raw))).run ctx = .ok (out, last)) :
    KeepB sink ctx.kernel last.kernel ∨
      (PipeAt ctx.kernel (raw.arg1.setWidth 32).toNat ∧ CurrentKept ctx.kernel last.kernel ∧
        ∃ n : Nat, n < 2^63 ∧ out = .returns (BitVec.ofNat 64 n)) :=
  ProvableZdr.Gate.Proof.Walk.retry_exit (P := Grown ctx.kernel)
    (Q := fun out u => KeepB sink ctx.kernel u ∨
      (PipeAt ctx.kernel (raw.arg1.setWidth 32).toNat ∧ CurrentKept ctx.kernel u ∧
        ∃ n : Nat, n < 2^63 ∧ out = .returns (BitVec.ofNat 64 n)))
    (fun _ _ _ _ _ _ h => h.grow _ _ _ _ _)
    (fun h r => (read_body sink _ h.sockets r).imp (keepB_congr h.pipes)
      (fun ⟨at_, kept, ret⟩ => ⟨pipeAt_congr h.current h.tasks h.fileTables h.openFiles at_,
        currentKept_congr h.current h.tasks kept, ret⟩))
    ⟨rfl, rfl, rfl, rfl, rfl, sockets⟩ ran

/-- Syscall 1 (`write`): the sink's bytes are kept, or the descriptor names a pipe. -/
theorem write_row (sink : PipeId) (raw : RawArguments) {ctx last : Context} {out : Syscalls.Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (growingStacks (Files.Write.execute (Files.Write.Arguments.decode raw))).run ctx = .ok (out, last)) :
    KeepB sink ctx.kernel last.kernel ∨ PipeAt ctx.kernel (raw.arg1.setWidth 32).toNat :=
  ProvableZdr.Gate.Proof.Walk.retry_exit (P := fun k => Grown ctx.kernel k ∧ Files.DeliveryReady k)
    (Q := fun _ u => KeepB sink ctx.kernel u ∨ PipeAt ctx.kernel (raw.arg1.setWidth 32).toNat)
    (fun _ _ _ _ _ _ h => ⟨h.1.grow _ _ _ _ _, ready_grow h.2 _ _ _ _ _⟩)
    (fun h r => (write_body sink _ h.1.sockets h.2 r).imp (keepB_congr h.1.pipes)
      (pipeAt_congr h.1.current h.1.tasks h.1.fileTables h.1.openFiles))
    ⟨⟨rfl, rfl, rfl, rfl, rfl, sockets⟩, ready⟩ ran

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWRows
