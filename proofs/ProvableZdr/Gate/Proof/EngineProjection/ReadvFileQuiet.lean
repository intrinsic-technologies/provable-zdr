import ProvableZdr.Gate.Proof.EngineProjection.VectorIO
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeRows

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.VectorIO
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Files.WriteActions (KernelKeeps)

private abbrev SameLog (origin k : KernelData) := k.drivers.nsmRequests = origin.drivers.nsmRequests

private theorem copyLog {k u : KernelData} {buffers bytes}
    (copied : writeIovecBytes k buffers bytes = some u) : SameLog k u := by
  cases Procs.MemoryFrame.iovecs copied
  rfl

private theorem offsetLog {k u : KernelData} {buffers bytes}
    (copied : writeIovecBytes k buffers bytes = some u) (id f n) :
    SameLog k (u.setOpenFileOffset id f n) := copyLog (u := u) copied

local macro "walk_file" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Procs.action_read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem fileEffect {k : KernelData} {t : FileTable}
    (c : Readv.Context k t) (choice : Readv.Choice k c) :
    KernelKeeps (SameLog k) (Readv.effect k c choice) := by
  unfold Readv.effect
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact offsetLog (by assumption) _ _ _)
    | (apply Files.WriteActions.KernelKeeps.effect; exact copyLog (by assumption))
    | walk_file

private theorem fileFrame {k : KernelData} {t : FileTable}
    (d : DescriptorContext k t) (space : AddressSpace) (addr : BitVec 64) (count : BitVec 32) :
    KernelKeeps (SameLog k) (Readv.executeFile d space addr count) := by
  have device (metadata : FileMetadata) : Walk.Reads (gapOnDeviceNodeOrDevtmpfsFile "readv" metadata) := by
    unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
    repeat' reads_step
  have choice (c : Readv.Context k t) (regular : Option (ReadIovecRegularContext k c.toTransfer)) :
      Walk.Reads (Readv.Choice.read k c regular) := by
    unfold Readv.Choice.read
    repeat' reads_step
  -- lean-x86: the `O_DIRECT` gap check only reads the description.
  have direct {kernel : KernelData} {table : FileTable} (file : FileContext kernel table) :
      Walk.Reads (gapOnDirectTransfer "readv" file) := by
    unfold gapOnDirectTransfer
    repeat' reads_step
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply fileEffect
    | with_reducible apply Procs.action_read (direct ..)
    | with_reducible apply Procs.action_read (Walk.Reads.importIovecs ..)
    | with_reducible apply Procs.action_read (Quiet.Handlers.reads_checkIovecs ..)
    | with_reducible apply Procs.action_read (choice ..)
    | with_reducible apply Procs.action_read (device ..)
    | walk_file

/-- A regular-file readv scatters bytes and may advance the file offset. Both operations
preserve the NSM log and the event list, including a partial copy before EFAULT. -/
theorem regularReadv {k : KernelData} {t : FileTable}
    (d : DescriptorContext k t) (space : AddressSpace) (addr : BitVec 64) (count : BitVec 32)
    {ctx last : Context} {out : Outcome} (same : ctx.kernel = k)
    (ran : (Outcome.returns <$> Readv.executeFile d space addr count).run ctx = .ok (out, last)) :
    last.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests ∧ last.events = ctx.events := by
  subst k
  rw [StateT.run_map] at ran
  cases body : (Readv.executeFile d space addr count).run ctx with
  | error err => rw [body] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [body] at ran
    cases ran
    exact ⟨fileFrame d space addr count rfl body, KfSigkill.EvRegular.readv d space addr count body⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases.VectorIO
