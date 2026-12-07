import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeFileSystem
import ProvableZdr.Gate.Proof.Machine.Extra.IoDispatch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Sub.CatalogFrames

/-- Every successful lookup of the selected descriptor gives a pipe. An empty
or stale slot is covered by the ordinary failing descriptor branch. -/
def PipeFd (fd : Nat) (k : KernelData) : Prop :=
  ∀ table entry opened, k.currentFileTable? = some table → table.descriptors.get? fd = some entry →
    k.openFiles.openFiles.get? entry.openFileId = some opened → ∃ id, opened.target = .pipe id

theorem PipeFd.noFile {fd k} (pipes : PipeFd fd k) : NoFileFd fd k := by
  intro table entry f ft row got
  obtain ⟨id, kind⟩ := pipes table entry f ft row got
  simp [NoFileTarget,kind]

theorem PipeFd.grow {fd k} (pipes : PipeFd fd k) (id start count perms kind) :
    PipeFd fd (StackGrowth.grow k id start count perms kind) := by
  unfold StackGrowth.grow
  split <;> exact pipes

/-- Decompose writev on a pipe slot once, including descriptor and access-check failures. -/
theorem writev_pipe_body_with (post : KernelData → Outcome → KernelData → Prop)
    (reflexive : ∀ k v, post k (.returns v) k)
    (vector : ∀ (file : OpenFileId) (opened : OpenFile) (id : PipeId) (addr : BitVec 64) (count : BitVec 32)
      {c last : Context} {out}, (Pipe.vector file opened id addr count true).run c = .ok (out,last) →
        post c.kernel out last.kernel)
    {ctx last : Context} {v} (args : Files.Writev.Arguments)
    (nf : PipeFd args.descriptor.toNat ctx.kernel)
    (ran : (Files.Writev.execute args).run ctx = .ok (v, last)) : post ctx.kernel v last.kernel := by
  unfold Files.Writev.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, tableRun, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨tableSame, found⟩ := Transfers.run_getFileTable tableRun
  subst c1
  obtain ⟨space, c2, spaceRun, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨d, c3, fdRun, tail⟩ := Walk.run_bind_ok tail
  have kernel := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun)
  cases d with
  | none => cases tail; rw [kernel]; exact reflexive _ _
  | some d =>
    dsimp only at tail
    have fdEq := Transfers.run_descriptorContext fdRun
    obtain ⟨id, pipe⟩ := nf table d.entry d.openFile found (fdEq ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice, c4, checked, tail⟩ := Walk.run_bind_ok tail
    have k4 : c4.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ checked).trans kernel
    cases choice with
    | error err => cases tail; rw [k4]; exact reflexive _ _
    | ok access =>
      change (Files.FileOperations.writev d space args.vector args.count access).run c4 =
        .ok (v, last) at tail
      unfold Files.FileOperations.writev at tail
      split at tail <;> try (rename_i kind; rw [pipe] at kind; contradiction)
      exact k4 ▸ vector _ _ _ _ _ tail

theorem writev_pipe_body {ctx last : Context} {v} (args : Files.Writev.Arguments)
    (pipes : PipeFd args.descriptor.toNat ctx.kernel)
    (ran : (Files.Writev.execute args).run ctx = .ok (v,last)) : ReadTree.Same ctx.kernel last.kernel :=
  writev_pipe_body_with (fun k _ u => ReadTree.Same k u) (fun _ _ => rfl)
    (fun f o i a n => pipeWritev_tree f o i a n) args pipes ran

private theorem pipe_dispatch {k : KernelData} {nr : BitVec 64} {raw answers cpu r fd}
    {handler : RawArguments → SysM Outcome}
    (which : catalog.lookup nr = some (fun raw => growingStacks (handler raw)))
    (body : ∀ {ctx last : Context} {v}, PipeFd fd ctx.kernel →
      (handler raw).run ctx = .ok (v,last) → ReadTree.Same ctx.kernel last.kernel)
    (clean : ∀ {ctx last : Context} {v}, NoFileFd fd ctx.kernel →
      (handler raw).run ctx = .ok (v,last) → SN ctx.kernel last.kernel)
    (pipes : PipeFd fd k) (free : VM.NoKvm k)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : r.kernel.fileSystem = k.fileSystem := by
  obtain ⟨last, completed, result⟩ := execute_handler which (fun run =>
    (sn_growingOf (NoFileFd fd) (fun _ id start count perm kind h => h.grow id start count perm kind) clean pipes.noFile run).2 free) ran
  rw [result]
  apply KernelFrame.stack_retries_with (S := fun u => PipeFd fd u ∧ u.fileSystem = k.fileSystem)
    (Q := fun _ u => u.fileSystem = k.fileSystem) ⟨pipes,rfl⟩ _ _ completed
  · intro ctx id start count rest stack prior failed boundary
    refine ⟨prior.1.grow _ start count stack.permissions stack.kind,?_⟩
    unfold StackGrowth.grow
    split <;> exact prior.2
  · intro ctx mid out prior execution
    exact Eq.trans (body prior.1 execution) prior.2

theorem writev_pipe_dispatch {k raw answers cpu r} (pipes : PipeFd (raw.arg1.setWidth 32).toNat k)
    (free : VM.NoKvm k) (ran : Syscalls.execute k 20 raw answers cpu = .ok r) :
    r.kernel.fileSystem = k.fileSystem :=
  pipe_dispatch (handler := fun a => Files.Writev.execute (.decode a)) rfl
    (writev_pipe_body _) (sn_writevNoFile _) pipes free ran

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
