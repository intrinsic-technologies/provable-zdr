-- First, so that `keep_walk` below is the macro of `Sub.KfSigkill.EvScalar`: two modules define it and the later import wins.
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveWalk
import ProvableZdr.Gate.Proof.EngineProjection.ReadPipeQuiet
import ProvableZdr.Gate.Proof.EngineProjection.ReadvFileQuiet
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

private theorem pipeReadv (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (addr : BitVec 64) (count : BitVec 32) {ctx last : Context} {out : Outcome}
    (ran : (Pipe.vector file opened id addr count false).run ctx = .ok (out, last)) :
    last.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests ∧ last.events = ctx.events := by
  refine ⟨?_, (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.EvIO
    ProvableZdr.Gate.Proof.KfSigkill.EvIO.pipeReadVector) file opened id addr count ran⟩
  unfold Pipe.vector at ran
  obtain ⟨iovecs, mid, imported, tail⟩ := run_bind_ok ran
  have same := Walk.Reads.importIovecs _ _ imported
  cases iovecs with
  | failed | empty => cases tail; rw [same]
  | imported iter => exact (readIterator_nsm tail).trans (congrArg (fun k : KernelData => k.drivers.nsmRequests) same)

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (allowed : ReadTarget ctx.kernel) (ran : (Readv.execute args).run ctx = .ok (out, last)) :
    last.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests ∧ last.events = ctx.events := by
  unfold Readv.execute at ran
  have front := Transfers.run_get_bind ran
  dsimp only at front
  obtain ⟨table, space, d, found, _, tail⟩ := VectorIO.lookup front
  cases d with
  | none => cases tail; exact ⟨rfl, rfl⟩
  | some d =>
    dsimp only at tail
    obtain ⟨checked, mid, check, tail⟩ := run_bind_ok tail
    have same := Transfers.checkedReadVector _ _ check
    have test : KeepsEvents (checkReadVector "readv" d) := by
      unfold checkReadVector transferSupport
      repeat' keep_walk
    have frame : last.kernel.drivers.nsmRequests = mid.kernel.drivers.nsmRequests ∧ last.events = mid.events := by
      cases checked with
      | error err => cases tail; exact ⟨rfl, rfl⟩
      | ok access =>
        change (FileOperations.readv d space args.vector args.count).run mid = .ok (out, last) at tail
        unfold FileOperations.readv at tail
        rcases allowed table _ _ _ found d.descriptorPresent d.openFilePresent with ⟨p, pipe⟩ | ⟨i, file⟩
        · rw [pipe] at tail
          exact pipeReadv _ _ _ _ _ tail
        · rw [file] at tail
          exact VectorIO.regularReadv d _ _ _ same tail
    exact ⟨frame.1.trans (congrArg (fun k : KernelData => k.drivers.nsmRequests) same), frame.2.trans (test check)⟩

/-- The raw readv of an engine reads an input pipe or one of its two regular files. -/
theorem readvQuiet {s tid answers r} (mi : MachineInv s)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid)
    (ran : execute s.external 19 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    QuietResult s r := by
  let args := Readv.Arguments.decode (Engine.syscallArguments call.entry.context)
  have allowed : ReadTarget s.external := by
    intro table fd entry file current slot opened
    have seen := VectorIO.descriptorFile call.selected current slot opened
    rcases mi.childFds.engine tid fd file image.1 image.2 seen with stdio | ⟨_, regular, _⟩
    · exact .inl stdio.pipe
    · rcases regular with model | tokenizer
      · exact .inr ⟨7, model⟩
      · exact .inr ⟨5, tokenizer⟩
  have route : catalog.lookup 19 = some (fun raw => growingStacks (Readv.execute (.decode raw))) := rfl
  unfold execute at ran
  rw [route] at ran
  apply Sub.ChildFit.quiet_of _ ran
  intro v last wrapped
  obtain ⟨mid, body, sweep⟩ := Sub.ChildFit.dispatch_run wrapped
  change (growingStacks (Readv.execute args)).run _ = .ok (v, mid) at body
  obtain ⟨child, facts⟩ := mi.procs
  have state := Procs.TransferCall.retry (body := Readv.execute args)
    (fun held _ run => (privconst% ProvableZdr.Gate.Proof.Machine.ProcessRead
      ProvableZdr.Gate.Proof.Procs.TransferCall.readvBody) args held run)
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
      obtain ⟨nsm, events⟩ := readvBody args prior.1 accepted
      exact ⟨nsm.trans prior.2, events.trans old⟩
  exact ⟨kernel ▸ logs.1, .of_eq (events.trans logs.2)⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases
