import ProvableZdr.Gate.Proof.Machine.Extra.ChildWriteDescriptor
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalIO

/-! # `ConditionalStep` through the child's `write` (1)

Before its exec the child writes only to a pipe that has a reader (`PreExecWriteReader`). The walk
follows `Write.execute` to that descriptor: the pipe branch of `FileOperations.write`, and in
`Pipe.writePass` the branch with a reader, where no signal is sent; the rest is the walk of
`FatalIO.lean` with the child as the owner. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.Files.WriteActions

/-- lean-x86: `pipeHasReader` also counts read ends held outside the model
(`externalReaders` of the pipe row), so the pipe table must agree too. -/
theorem pipeHasReader_congr {k u : KernelData} (files : u.openFiles = k.openFiles) (pipes : u.pipes = k.pipes)
    (id : PipeId) : u.pipeHasReader id = k.pipeHasReader id := by
  unfold KernelData.pipeHasReader
  rw [files]
  simp only [KernelData.pipe?, pipes]

theorem grow_openFiles (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (StackGrowth.grow k id start count permissions kind).openFiles = k.openFiles := by
  unfold StackGrowth.grow
  split
  · rfl
  · rfl

theorem grow_pipes (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (StackGrowth.grow k id start count permissions kind).pipes = k.pipes := by
  unfold StackGrowth.grow
  split
  · rfl
  · rfl

theorem pipeOf_reads (id : PipeId) :
    Walk.Reads ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

namespace GioChild
open LinuxUser.Syscalls.Files Transfers
variable {L : ExitConditions} {tid : Tid} {origin : KernelData}

/-- lean-x86: the write pass reads its failure choice (`Pipe.WriteChoice.read`)
from the reply. COPIES of FatalIO's private `pipePeek`, `pipeDrop` and `pipeWriteChoice`. -/
private theorem choicePeek (n : Nat) : IoG L tid tid origin (peekAnswers n) := by
  unfold peekAnswers; repeat' gio_walk

private theorem choiceDrop {α : Type} {op : SysM α} (keeps : IoG L tid tid origin op) :
    IoG L tid tid origin (discard op) := by
  show IoG L tid tid origin (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | gio_walk

private theorem writeChoice (chunks : Nat) :
    IoG L tid tid origin (LinuxUser.Syscalls.Pipe.WriteChoice.read chunks) := by
  unfold LinuxUser.Syscalls.Pipe.WriteChoice.read
  repeat' first | with_reducible exact choicePeek _ | with_reducible apply choiceDrop | gio_walk

set_option maxHeartbeats 1500000 in
/-- A pipe write pass with a reader sends no signal. -/
theorem writePassReader (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count written : Nat) (first : Bool) {c last : Context} {out}
    (b : GBase L tid tid origin c.kernel) (reader : c.kernel.pipeHasReader id = true)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first).run c = .ok (out, last)) :
    GBase L tid tid origin last.kernel := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  intro ran
  obtain ⟨pipe, c1, got, ran⟩ := run_bind_ok ran
  have b1 : GBase L tid tid origin c1.kernel := GioWalk.pipeOf (L := L) (tid := tid) (owner := tid) id b got
  have same1 : c1.kernel = c.kernel := pipeOf_reads id got
  have tail := run_get_bind ran
  dsimp only at tail
  have r1 : c1.kernel.pipeHasReader id = true := by rw [same1]; exact reader
  simp only [r1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at tail
  suffices act : IoG L tid tid origin _ from act b1 tail
  repeat' first
    | with_reducible apply writeChoice
    | with_reducible apply GioWalk.notifyAfterWrite
    | with_reducible apply GioWalk.notifyReaders
    | with_reducible exact GioWalk.discardAnswer
    | with_reducible apply GioWalk.readBuffers
    | with_reducible apply GioWalk.setPipe
    | with_reducible apply IoG.block
    | gio_walk

/-- The walk state of the child's `write`, with the tables its descriptor is read from. -/
abbrev ConditionalInputs (L : ExitConditions) (tid : Tid) (origin k : KernelData) : Prop :=
  GBase L tid tid origin k ∧ k.currentFileTable? = origin.currentFileTable? ∧
    k.openFiles = origin.openFiles ∧ k.pipes = origin.pipes

theorem ConditionalInputs.grow {k : KernelData} (h : ConditionalInputs L tid origin k) (id addr count perm kind) :
    ConditionalInputs L tid origin (StackGrowth.grow k id addr count perm kind) := by
  have q := Quiet.grow k id addr count perm kind
  refine ⟨h.1.quiet q, ?_, (grow_openFiles k id addr count perm kind).trans h.2.2.1,
    (grow_pipes k id addr count perm kind).trans h.2.2.2⟩
  rw [← h.2.1]
  have tasks : (StackGrowth.grow k id addr count perm kind).task? = k.task? := by
    funext t; simp only [KernelData.task?, q.tasks]
  simp only [KernelData.currentFileTable?, KernelData.currentTask?, KernelData.fileTable?,
    q.current, tasks, q.tables]

theorem writeBody (args : Write.Arguments)
    (reader : ∀ table e file, origin.currentFileTable? = some table →
      table.descriptors.get? args.descriptor.toNat = some e →
      origin.openFiles.openFiles.get? e.openFileId = some file →
      ∃ id, file.target = .pipe id ∧ origin.pipeHasReader id = true)
    {ctx last : Context} {out} (h : ConditionalInputs L tid origin ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out, last)) : GBase L tid tid origin last.kernel := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, tableRan, tail⟩ := run_bind_ok tail
  obtain ⟨rfl, found⟩ := run_getFileTable tableRan
  obtain ⟨space, c2, spaceRan, tail⟩ := run_bind_ok tail
  obtain ⟨d, c3, dRan, tail⟩ := run_bind_ok tail
  have same : c3.kernel = c1.kernel := (Walk.Reads.descriptor _ _ _ dRan).trans (Walk.Reads.space spaceRan)
  have prior : ConditionalInputs L tid origin c3.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1
  | some d =>
    dsimp only at tail
    have fd := descriptorContext_some dRan
    obtain ⟨id, pipe, hasReader⟩ := reader table d.entry d.openFile (h.2.1 ▸ found)
      (fd ▸ d.descriptorPresent) (h.2.2.1 ▸ d.openFilePresent)
    obtain ⟨checked, c4, check, r⟩ := run_bind_ok tail
    have same' := checkedWrite _ _ _ _ check
    have p : ConditionalInputs L tid origin c4.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1
    · unfold FileOperations.write at r
      split at r <;> rename_i target <;> rw [pipe] at target <;> try (cases target; done)
      cases target
      unfold Pipe.write at r
      simp only [pure_bind] at r
      split at r
      · cases r; exact p.1
      · refine writePassReader _ _ _ _ _ _ _ p.1 ?_ r
        rw [pipeHasReader_congr p.2.2.1 p.2.2.2]
        exact hasReader

end GioChild

/-- The child's `write`, from a kernel where it is selected and its descriptor names a pipe that
has a reader. -/
theorem write_child_g_when {L : ExitConditions} {tid : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some tid) (ready : Files.DeliveryReady k)
    (reader : ∀ table e file, k.currentFileTable? = some table →
      table.descriptors.get? (raw.arg1.setWidth 32).toNat = some e →
      k.openFiles.openFiles.get? e.openFileId = some file →
      ∃ id, file.target = .pipe id ∧ k.pipeHasReader id = true)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) : ConditionalStep L tid k r.kernel := by
  apply Gk.dispatch_when (ConditionalStep.refl k) (handler := fun a => growingStacks
    (LinuxUser.Syscalls.Files.Write.execute (.decode a))) rfl _ ran
  intro last out accepted
  exact (Contracts.Sink.growing_stacks_preserves _ (GioChild.ConditionalInputs L tid k) (GBase L tid tid k)
    (fun _ _ _ => GioChild.writeBody _ reader) (fun _ a b c d e h => h.grow a b c d e)
    ⟨⟨ConditionalStep.refl k, IOBase.start selected ready⟩, rfl, rfl, rfl⟩ accepted).good

end ProvableZdr.Gate.Proof.KfSigkill
