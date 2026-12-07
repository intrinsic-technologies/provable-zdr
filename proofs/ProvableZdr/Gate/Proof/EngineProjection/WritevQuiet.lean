import ProvableZdr.Gate.Proof.EngineProjection.VectorIO
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.IO

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.PhaseWindows Sub.ChildFit
open Extra.EngineReplay (QuietResult)

private theorem pipeWritev {T : FileTableId} (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (addr : BitVec 64) (count : BitVec 32) {ctx last : Context} {out : Outcome}
    (fit : Fit T ctx.kernel) (own : OwnGroup ctx.kernel)
    (ran : (Pipe.vector file opened id addr count true).run ctx = .ok (out, last)) :
    Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last := by
  unfold Pipe.vector at ran
  obtain ⟨iovecs, mid, imported, tail⟩ := run_bind_ok ran
  obtain ⟨fit', keeps, emits⟩ := VectorIO.importCalm _ _ fit imported
  have own' : OwnGroup mid.kernel := Walk.Reads.importIovecs _ _ imported ▸ own
  cases iovecs with
  | failed | empty => cases tail; exact ⟨fit', keeps, emits⟩
  | imported iter =>
    obtain ⟨done, next, events⟩ := writePass_calm fatal_calm _ _ _ _ _ _ _ fit' own' tail
    exact ⟨done, keeps.trans next, emits.trans events⟩

private theorem writevBody {T : FileTableId} (args : Syscalls.Files.Writev.Arguments)
    {ctx last : Context} {out : Outcome} (fit : Fit T ctx.kernel) (own : OwnGroup ctx.kernel)
    (pipes : FdPipe args.descriptor.toNat ctx.kernel)
    (ran : (Syscalls.Files.Writev.execute args).run ctx = .ok (out, last)) :
    Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last := by
  unfold Syscalls.Files.Writev.execute at ran
  have front := Transfers.run_get_bind ran
  dsimp only at front
  obtain ⟨table, space, d, found, named, tail⟩ := VectorIO.lookup front
  cases d with
  | none => cases tail; exact ⟨fit, .refl _, .refl _⟩
  | some d =>
    dsimp only at tail
    obtain ⟨checked, mid, check, tail⟩ := run_bind_ok tail
    have test : Calm T (Syscalls.Files.checkWriteVector "writev" d) := by
      unfold Syscalls.Files.checkWriteVector Syscalls.Files.transferSupport
      repeat' calm_step
    obtain ⟨fit', keeps, emits⟩ := test fit check
    cases checked with
    | error e => cases tail; exact ⟨fit', keeps, emits⟩
    | ok access =>
      dsimp only at tail
      simp only [pure_bind] at tail
      obtain ⟨id, pipe⟩ := pipes table d.entry d.openFile found
        (named d rfl ▸ d.descriptorPresent) d.openFilePresent
      have own' : OwnGroup mid.kernel := Transfers.checkedWriteVector _ _ check ▸ own
      unfold Syscalls.Files.FileOperations.writev at tail
      split at tail <;> rename_i target <;> rw [pipe] at target <;> cases target
      obtain ⟨done, next, events⟩ := pipeWritev _ _ _ _ _ fit' own' tail
      exact ⟨done, keeps.trans next, emits.trans events⟩

/-- An engine writev on descriptors 1 or 2 emits no VSOCK output and preserves the NSM log,
including when the pipe has no reader and delivers SIGPIPE. -/
theorem writevQuietOfFit {T : FileTableId} {s tid answers r} (mi : MachineInv s)
    (fit : Fit T s.external) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 20)
    (ran : execute s.external 20 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    QuietResult s r := by
  let args := Engine.syscallArguments call.entry.context
  let c : Call := ⟨tid, 20, args, none⟩
  have valid := (mi.childCalls.engine.pending tid image.1 call image.2).1.args
  rw [number] at valid
  have pipeFd : FdPipe (Syscalls.Files.Writev.Arguments.decode args).descriptor.toNat s.external := by
    intro table entry file current slot opened
    exact CallPolicy.engineWriteTarget (c := c) valid (.inr rfl) (mi.childFds.engine tid _ file
      image.1 image.2 (VectorIO.descriptorFile call.selected current slot opened))
  exact VectorIO.dispatch (body := fun raw => Syscalls.Files.Writev.execute (.decode raw))
    (G := fun k => OwnGroup k ∧ FdPipe (Syscalls.Files.Writev.Arguments.decode args).descriptor.toNat k)
    (by rfl) fit ⟨own_group mi image.1 call.selected, pipeFd⟩
    (fun _ id start count permissions kind g =>
      ⟨g.1.grow id start count permissions kind, g.2.grow id start count permissions kind⟩)
    (fun fit g => writevBody _ fit g.1 g.2) ran

end ProvableZdr.Gate.Proof.EngineProjectionCases
