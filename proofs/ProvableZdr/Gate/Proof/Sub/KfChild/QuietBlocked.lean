import ProvableZdr.Gate.Proof.Sub.KfChild.QuietResume
import ProvableZdr.Gate.Proof.Machine.ChildReadHandler

/-! # A blocked engine transfer keeps the caller calm

A blocked engine `read`, `readv`, `write` or `writev` is walked by `CalmWalk` for the
predicate `ResumeCalm s` (`QuietResume.lean`). The engine's descriptor is a pipe end or a regular
file (`ChildFds.read_targets`, from `mi.childFds.engine`): a regular-file transfer never blocks,
and a pipe transfer is `Pipe.readIterator` or `Pipe.writePass` after a lookup and an iovec
import, which `CalmWalk.readIterator` and `CalmWalk.writePass` walk. A `SIGPIPE` the pass sends
to the caller is queued blocked (`CalmWalk.prepare_queued_blocked`), so the calm rows of the
source stay calm, the caller's among them. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files ProvableZdr.Gate.Proof Walk Transfers Contracts.Attempt

/-- At an engine transfer, the descriptor is a pipe end or a regular file (the statement of
`ChildFds.ReadTargets`, `Machine/ChildReadHandler.lean`). -/
def EngineTargets (k : KernelData) : Prop :=
  ∀ table (d : DescriptorContext k table), k.currentFileTable? = some table →
    (∃ pipe, d.openFile.target = .pipe pipe) ∨ ∃ ino, d.openFile.target = .file ino

section Walks
variable {F : KernelData → Prop} [CalmWalk.Property F]

/-- Copy of `TaskIO.pipeVector` (`Sub/KfFields/TaskIODispatch.lean`), for
`CalmWalk`. -/
theorem calm_pipeVector (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (addr : BitVec 64) (count : BitVec 32) (write : Bool) :
    CalmWalk.Keeps F (Pipe.vector file opened id addr count write) := by
  intro ctx last out h ran
  unfold Pipe.vector at ran
  obtain ⟨r, mid, checked, tail⟩ := run_bind_ok ran
  have same := Reads.importIovecs _ _ checked
  have hh : CalmWalk.State F mid.kernel := same ▸ h
  cases r with
  | failed err => cases tail; exact hh
  | empty => cases tail; exact hh
  | imported iter =>
    cases write
    · exact CalmWalk.readIterator _ _ _ _ _ hh tail
    · exact CalmWalk.writePass _ _ _ _ _ _ _ hh tail

/-- Copy of `TaskIO.pipeWrite` (`Sub/KfFields/TaskIODispatch.lean`), for
`CalmWalk`. -/
theorem calm_pipeWrite (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) :
    CalmWalk.Keeps F (Pipe.write file opened id buf count) := by
  unfold Pipe.write
  dsimp only
  split
  · exact Files.WriteActions.KernelKeeps.ret _
  · exact CalmWalk.writePass _ _ _ _ _ _ _

theorem calm_pipeRead (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) :
    CalmWalk.Keeps F (Pipe.read file opened id buf count) := by
  unfold Pipe.read
  exact CalmWalk.readIterator _ _ _ _ _

theorem blocked_read_keeps {ctx last : Context} {args : Read.Arguments}
    (targets : EngineTargets ctx.kernel) (h : CalmWalk.State F ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (.blocked, last)) : CalmWalk.State F last.kernel := by
  unfold Read.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, tabled, _, same, checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access, start, test, method⟩ := run_bind_ok checked
  have kernel := (checkedRead _ _ _ _ test).trans same
  have hs : CalmWalk.State F start.kernel := by rw [kernel]; exact h
  cases access with
  | error _ => cases method
  | ok access =>
    change (FileOperations.read d space args.buffer args.count access).run start = .ok (.blocked, last) at method
    rcases targets table d tabled with ⟨p, pipe⟩ | ⟨ino, regular⟩
    · unfold FileOperations.read at method
      split at method <;> first
        | (rename_i target; rw [pipe] at target; contradiction)
        | exact calm_pipeRead _ _ _ _ _ hs method
        | contradiction
    · unfold FileOperations.read at method
      split at method <;> first
        | (rename_i target; rw [regular] at target; contradiction)
        | (apply BlockEntry.NeverBlocks.elim _ method; unfold Read.executeFile; repeat' nonblocking_step)
        | contradiction

theorem blocked_readv_keeps {ctx last : Context} {args : Readv.Arguments}
    (targets : EngineTargets ctx.kernel) (h : CalmWalk.State F ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (.blocked, last)) : CalmWalk.State F last.kernel := by
  unfold Readv.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, tabled, _, same, checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access, start, test, method⟩ := run_bind_ok checked
  have kernel := (checkedReadVector _ _ test).trans same
  have hs : CalmWalk.State F start.kernel := by rw [kernel]; exact h
  cases access with
  | error _ => cases method
  | ok access =>
    rcases targets table d tabled with ⟨p, pipe⟩ | ⟨ino, regular⟩
    · simp only [FileOperations.readv, pipe] at method
      exact calm_pipeVector _ _ _ _ _ _ hs method
    · simp only [FileOperations.readv, regular] at method
      exact BlockEntry.NeverBlocks.elim (BlockEntry.NeverBlocks.map_returns _) method

theorem blocked_write_keeps {ctx last : Context} {args : Write.Arguments}
    (targets : EngineTargets ctx.kernel) (h : CalmWalk.State F ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (.blocked, last)) : CalmWalk.State F last.kernel := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, tabled, _, same, checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access, start, test, method⟩ := run_bind_ok checked
  have kernel := (checkedWrite _ _ _ _ test).trans same
  have hs : CalmWalk.State F start.kernel := by rw [kernel]; exact h
  cases access with
  | error _ => cases method
  | ok access =>
    change (FileOperations.write d space args.buffer args.count access).run start = .ok (.blocked, last) at method
    rcases targets table d tabled with ⟨p, pipe⟩ | ⟨ino, regular⟩
    · unfold FileOperations.write at method
      split at method <;> first
        | (rename_i target; rw [pipe] at target; contradiction)
        | exact calm_pipeWrite _ _ _ _ _ hs method
        | contradiction
    · unfold FileOperations.write at method
      split at method <;> first
        | (rename_i target; rw [regular] at target; contradiction)
        | (apply BlockEntry.NeverBlocks.elim _ method; unfold Write.executeFile; repeat' nonblocking_step)
        | contradiction

theorem blocked_writev_keeps {ctx last : Context} {args : Writev.Arguments}
    (targets : EngineTargets ctx.kernel) (h : CalmWalk.State F ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (.blocked, last)) : CalmWalk.State F last.kernel := by
  unfold Writev.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, tabled, _, same, checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access, start, test, method⟩ := run_bind_ok checked
  have kernel := (checkedWriteVector _ _ test).trans same
  have hs : CalmWalk.State F start.kernel := by rw [kernel]; exact h
  cases access with
  | error _ => cases method
  | ok access =>
    change (FileOperations.writev d space args.vector args.count access).run start = .ok (.blocked, last) at method
    rcases targets table d tabled with ⟨p, pipe⟩ | ⟨ino, regular⟩
    · unfold FileOperations.writev at method
      split at method <;> first
        | (rename_i target; rw [pipe] at target; contradiction)
        | exact calm_pipeVector _ _ _ _ _ _ hs method
        | contradiction
    · unfold FileOperations.writev at method
      split at method <;> first
        | (rename_i target; rw [regular] at target; contradiction)
        | exact BlockEntry.NeverBlocks.elim (BlockEntry.NeverBlocks.map_returns _) method
        | contradiction

end Walks

/-- A blocked engine `read`, `write`, `readv` or `writev` keeps the caller's row calm. -/
theorem blocked_calm {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (engine : childExecutable s tid = some 4)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [0, 1, 19, 20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) : CalmRow r.kernel tid := by
  have lone : LoneGroup s.external := by
    intro a ta b tb ra na rb nb
    obtain ⟨_, alone, _⟩ := KernelFrame.childApart mi ra na
    rcases alone b tb rb with same | init
    · subst same; rw [ra] at rb; cases rb; rfl
    · exact absurd init nb
  let site (k : KernelData) := ProvableZdr.Gate.Proof.Quiet s.external k ∧ CalmWalk.State (ResumeCalm s) k
  have base : site s.external := ⟨ProvableZdr.Gate.Proof.Quiet.refl _,
    ⟨CalmRows.of_quiet mi.childCalls.quiet, lone⟩,
    Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩
  have grow : ∀ k id st count pm kind, site k → site (StackGrowth.grow k id st count pm kind) := by
    intro k id st count pm kind h
    refine ⟨h.1.trans (ProvableZdr.Gate.Proof.Quiet.grow ..), ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨⟨h.2.1.1.setter (SetterFrame.of_tables rfl rfl),
      h.2.1.2.of_rows (fun _ t row => ⟨t, row, rfl⟩)⟩,
      ⟨h.2.2.1.root, h.2.2.1.init, h.2.2.1.actions⟩, ⟨h.2.2.2.1.files, h.2.2.2.1.vms⟩, h.2.2.2.2⟩
  have targets {k : KernelData} (quiet : ProvableZdr.Gate.Proof.Quiet s.external k)
      (files : k.openFiles = s.external.openFiles) : EngineTargets k :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_targets)
      mi call child engine quiet files
  have calm {k : KernelData} (h : CalmWalk.State (ResumeCalm s) k) : CalmRow k tid :=
    h.1.1 tid ⟨child, engine⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at number
  rcases number with n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
    obtain ⟨ctx, last, ⟨tables, quiet, held⟩, body, kernel⟩ := blocked_catalog_body_at
      (op := fun a => Read.execute (Read.Arguments.decode a)) site base grow rfl ran blocked
    rw [kernel]
    exact calm (blocked_read_keeps (targets quiet tables.openFiles) held body)
  · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    obtain ⟨ctx, last, ⟨tables, quiet, held⟩, body, kernel⟩ := blocked_catalog_body_at
      (op := fun a => Write.execute (Write.Arguments.decode a)) site base grow rfl ran blocked
    rw [kernel]
    exact calm (blocked_write_keeps (targets quiet tables.openFiles) held body)
  · rw [show Engine.syscallNumber call.entry.context = 19 from BitVec.eq_of_toNat_eq n] at ran
    obtain ⟨ctx, last, ⟨tables, quiet, held⟩, body, kernel⟩ := blocked_catalog_body_at
      (op := fun a => Readv.execute (Readv.Arguments.decode a)) site base grow rfl ran blocked
    rw [kernel]
    exact calm (blocked_readv_keeps (targets quiet tables.openFiles) held body)
  · rw [show Engine.syscallNumber call.entry.context = 20 from BitVec.eq_of_toNat_eq n] at ran
    obtain ⟨ctx, last, ⟨tables, quiet, held⟩, body, kernel⟩ := blocked_catalog_body_at
      (op := fun a => Writev.execute (Writev.Arguments.decode a)) site base grow rfl ran blocked
    rw [kernel]
    exact calm (blocked_writev_keeps (targets quiet tables.openFiles) held body)

end ProvableZdr.Gate.Proof.Sub.KfChild
