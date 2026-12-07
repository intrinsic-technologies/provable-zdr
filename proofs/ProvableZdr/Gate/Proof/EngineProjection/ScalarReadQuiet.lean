-- First, so that `keep_walk` below is the macro of `Sub.KfSigkill.EvScalar`: two modules define it and the later import wins.
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveWalk
import ProvableZdr.Gate.Proof.EngineProjection.ReadPipeQuiet
import ProvableZdr.Gate.Proof.EngineProjection.VectorIO
import ProvableZdr.Gate.Contracts.Reply.ReadEvents
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.IO
import ProvableZdr.Gate.Proof.Machine.ProcessRead
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalStage

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Syscalls.Files
open Extra.EngineReplay (QuietResult)
open Contracts.Reply.HandlerEvents

private def ReadTarget (k : KernelData) : Prop :=
  ∀ table fd entry file, k.currentFileTable? = some table → table.descriptors.get? fd = some entry →
    k.openFiles.openFiles.get? entry.openFileId = some file →
    (∃ id, file.target = .pipe id) ∨ ∃ id, file.target = .file id

private theorem fileLog {k : KernelData} {t : FileTable} (d : DescriptorContext k t)
    (space : AddressSpace) (buf count : BitVec 64) :
    Proof.Files.WriteActions.KernelKeeps (fun u => u.drivers.nsmRequests = k.drivers.nsmRequests)
      (Read.executeFile d space buf count) := by
  let same := fun u : KernelData => u.drivers.nsmRequests = k.drivers.nsmRequests
  have offset {u : KernelData} {a bs} (copy : k.copyToUser a bs = some u) (id f n) :
      same (u.setOpenFileOffset id f n) := (Sub.ChildFit.Rest.copy copy).nsm
  have mapped {α β} (f : α → β) {op : SysM α} (held : Proof.Files.WriteActions.KernelKeeps same op) :
      Proof.Files.WriteActions.KernelKeeps same (f <$> op) := by
    intro ctx last out h run
    rw [StateT.run_map] at run
    cases body : op.run ctx with
    | error e => rw [body] at run; cases run
    | ok pair =>
      obtain ⟨x, mid⟩ := pair
      rw [body] at run
      cases run
      exact held h body
  have effect (c : Read.FileTarget.Context k t) (choice : Read.FileTarget.Choice k c) :
      Proof.Files.WriteActions.KernelKeeps same (Read.effect k (.file c) choice) := by
    unfold Read.effect
    dsimp only
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
    repeat' first
      | (apply Proof.Files.WriteActions.KernelKeeps.effect; exact offset (by assumption) _ _ _)
      | (apply Proof.Files.WriteActions.KernelKeeps.effect; exact (Sub.ChildFit.Rest.copy (by assumption)).nsm)
      | retry_step
  have device (metadata : FileMetadata) : Walk.Reads (gapOnDeviceNodeOrDevtmpfsFile "read" metadata) := by
    unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
    repeat' reads_step
  have choose (c : ReadTransferContext) (reg : Option (ReadRegularContext k c)) :
      Walk.Reads (readTransferChoice "read" .current k c reg) := by
    unfold readTransferChoice
    repeat' reads_step
  -- lean-x86 checks an `O_DIRECT` description of a non-tmpfs regular file (a gap)
  have direct (file : FileContext k t) : Walk.Reads (gapOnDirectTransfer "read" file) := by
    unfold gapOnDirectTransfer
    repeat' reads_step
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply mapped
    | with_reducible apply effect
    | with_reducible apply Procs.action_read (device ..)
    | with_reducible apply Procs.action_read (direct ..)
    | with_reducible apply Procs.action_read (choose ..)
    | with_reducible apply Procs.action_read (Walk.Reads.access ..)
    | retry_step

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (allowed : ReadTarget ctx.kernel) (ran : (Read.execute args).run ctx = .ok (out, last)) :
    last.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests ∧ last.events = ctx.events := by
  unfold Read.execute at ran
  have front := Transfers.run_get_bind ran
  dsimp only at front
  obtain ⟨table, space, d, found, _, tail⟩ := VectorIO.lookup front
  cases d with
  | none => cases tail; exact ⟨rfl, rfl⟩
  | some d =>
    dsimp only at tail
    obtain ⟨checked, mid, check, tail⟩ := run_bind_ok tail
    have same := Transfers.checkedRead _ _ _ _ check
    have test : KeepsEvents (checkRead "read" d args.buffer.toNat args.count.toNat) := by
      unfold checkRead transferSupport
      repeat' keep_walk
    have frame : last.kernel.drivers.nsmRequests = mid.kernel.drivers.nsmRequests ∧ last.events = mid.events := by
      cases checked with
      | error err => cases tail; exact ⟨rfl, rfl⟩
      | ok access =>
        change (FileOperations.read d space args.buffer args.count access).run mid = .ok (out, last) at tail
        unfold FileOperations.read at tail
        have targets := allowed table _ _ _ found d.descriptorPresent d.openFilePresent
        split at tail <;> first
          | exact ⟨readIterator_nsm tail, Contracts.Reply.TransferEvents.pipeRead _ _ _ _ _ tail⟩
          | exact ⟨(fileLog d _ _ _ (congrArg (fun k : KernelData => k.drivers.nsmRequests) same) tail).trans (congrArg (fun k : KernelData => k.drivers.nsmRequests) same.symm), Contracts.Reply.fileReadEvents _ _ _ _ tail⟩
          | (rcases targets with ⟨_, eq⟩ | ⟨_, eq⟩ <;> simp_all)
    exact ⟨frame.1.trans (congrArg (fun k : KernelData => k.drivers.nsmRequests) same), frame.2.trans (test check)⟩

/-- The scalar read of an engine reads an input pipe or one of its two regular files. -/
theorem scalarReadQuiet {s tid answers r} (mi : MachineInv s)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid)
    (ran : execute s.external 0 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    QuietResult s r := by
  let args := Read.Arguments.decode (Engine.syscallArguments call.entry.context)
  have allowed : ReadTarget s.external := by
    intro table fd entry file current slot opened
    have seen := VectorIO.descriptorFile call.selected current slot opened
    rcases mi.childFds.engine tid fd file image.1 image.2 seen with stdio | ⟨_, regular, _⟩
    · exact .inl stdio.pipe
    · rcases regular with model | tokenizer
      · exact .inr ⟨7, model⟩
      · exact .inr ⟨5, tokenizer⟩
  have route : catalog.lookup 0 = some (fun raw => growingStacks (Read.execute (.decode raw))) := rfl
  unfold execute at ran
  rw [route] at ran
  apply Sub.ChildFit.quiet_of _ ran
  intro v last wrapped
  obtain ⟨mid, body, sweep⟩ := Sub.ChildFit.dispatch_run wrapped
  change (growingStacks (Read.execute args)).run _ = .ok (v, mid) at body
  obtain ⟨child, facts⟩ := mi.procs
  have state := Procs.TransferCall.retry (body := Read.execute args)
    (fun held targets run => (privconst% ProvableZdr.Gate.Proof.Machine.ProcessRead
      ProvableZdr.Gate.Proof.Procs.TransferCall.readBody) args held targets run)
    (Procs.TransferCall.start (Procs.HandlerState.of_machine mi facts) call.selected mi.sockets)
    (ChildCases.callerTargets mi call) body
  obtain ⟨kernel, events⟩ := sweep ⟨state.handler.noKvm.files, state.handler.noKvm.vms⟩
  have logs : mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ mid.events = [] := by
    apply (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalStage ProvableZdr.Gate.Proof.KfSigkill.retry_ctx)
      (P := fun k => ReadTarget k ∧ k.drivers.nsmRequests = s.external.drivers.nsmRequests)
      (E := fun es => es = []) (Q := fun k es => k.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ es = [])
      _ _ ⟨allowed, rfl⟩ rfl body
    · intro k id start count permissions kind prior
      unfold StackGrowth.grow
      split <;> exact prior
    · intro c next val prior old accepted
      obtain ⟨nsm, events⟩ := readBody args prior.1 accepted
      exact ⟨nsm.trans prior.2, events.trans old⟩
  exact ⟨kernel ▸ logs.1, .of_eq (events.trans logs.2)⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases
