import ProvableZdr.Gate.Proof.EngineProjection.PositionRetryBody
import ProvableZdr.Gate.Proof.EngineProjection.WritePosition
import ProvableZdr.Gate.Proof.Sub.KfFields.FileIORegular

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition.IO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk
open Files.WriteActions (KernelKeeps)
open Sub.KfFields
open Fields.File7

private abbrev UnitFact (_ : KernelData) := True
private instance : RetryWalk.BodyProperty UnitFact := by constructor <;> intros <;> trivial
private instance : FileIO.RegularEdits UnitFact := by constructor <;> intros <;> trivial
private abbrev Aux := RetryWalk.State UnitFact
private theorem aux {k : KernelData} (s : Retry.State k) : Aux k := ⟨trivial,s.2⟩

theorem readFile {k table} (s : Retry.State k) (d : DescriptorContext k table) (sp : AddressSpace) (buf count : BitVec 64) :
    Retry.Acts (Read.executeFile d sp buf count) := by
  intro c last v h ran
  have rest := FileIO.readFile (aux s) d sp buf count (aux h) ran
  have first : Keeps k c.kernel := ⟨fun _ => fun {_ _ _} row tag => h.1.bounded row tag⟩
  have edits := FilePosition.readFile (k := k) (.same rfl) d sp buf count first ran
  exact ⟨⟨edits.apply s.1.bounded⟩,rest.2⟩

theorem readvFile {k table} (s : Retry.State k) (d : DescriptorContext k table) (sp : AddressSpace) (buf : BitVec 64) (count : BitVec 32) :
    Retry.Acts (Readv.executeFile d sp buf count) := by
  intro c last v h ran
  have rest := FileIO.readvFile (aux s) d sp buf count (aux h) ran
  have first : Keeps k c.kernel := ⟨fun _ => fun {_ _ _} row tag => h.1.bounded row tag⟩
  have edits := FilePosition.readvFile (k := k) (.same rfl) d sp buf count first ran
  exact ⟨⟨edits.apply s.1.bounded⟩,rest.2⟩

private theorem sizeSignal : Retry.Acts SendSignal.sendFileSizeSignal := by
  intro ctx last outcome h ran
  have rest := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.FileIORegular
    ProvableZdr.Gate.Proof.Sub.KfFields.FileIO.signal) (aux h) ran
  refine ⟨?_,rest.2⟩
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨id, mid, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨del, next, prep, r3⟩ := run_bind_ok (a := SendSignal.prepare id t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) id t Signal.SI_USER _ _ _ prep
  have prior : Retry.Good next.kernel := eq ▸ (run_getCurrentTask task).1 ▸ (run_getCurrent cur).1 ▸ h.1
  cases del <;> cases r3 <;> exact ⟨prior.bounded⟩

private theorem stripped {k : KernelData} (s : Retry.State k) (file cred) : Retry.State (k.removeFilePrivileges file cred) :=
  ⟨⟨s.1.bounded⟩,⟨s.2.1.root,s.2.1.init,s.2.1.actions⟩,⟨s.2.2.1.files,s.2.2.1.vms⟩,s.2.2.2⟩

theorem writeFile {k table} (s : Retry.State k) (d : DescriptorContext k table) (sp : AddressSpace) (buf count : BitVec 64) :
    Retry.Acts (Write.executeFile d sp buf count) := by
  intro c last v h ran
  obtain ⟨_,_,post⟩ := Files.WriteActions.file_kernel_result (post := fun _ => Retry.State)
    d sp buf count sizeSignal (fun _ _ state => state) (fun _ _ _ => stripped s _ _)
    (fun ctx _ _ choice => ⟨⟨(writeEffect ctx choice).apply s.1.bounded⟩,
      ((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.FileIORegular
        ProvableZdr.Gate.Proof.Sub.KfFields.FileIO.writeEffect) (aux s) ctx choice).2⟩) h ran
  exact post

private theorem vectorEffect {k table} (s : Retry.State k) (ctx : Writev.FileTarget.Context k table) (choice : Writev.FileTarget.Choice k ctx) :
    Retry.State (Writev.effect k (.file ctx) choice).kernel := by
  have rest := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.FileIORegular ProvableZdr.Gate.Proof.Sub.KfFields.FileIO.writevEffect) (aux s) ctx choice
  refine ⟨⟨?_⟩,rest.2⟩
  unfold Writev.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  intro id f ino row tag
  cases choice with
  | failedBeforeTransfer failure =>
    dsimp only at row
    split at row <;> exact s.1.bounded row tag
  | transferred success =>
    dsimp only at row
    split at row
    · exact s.1.bounded row tag
    · apply ((privconst% ProvableZdr.Gate.Proof.EngineProjection.WritePosition ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition.writeOffset) _ _ _ _ _ _ ?_).apply s.1.bounded row tag
      exact writeRange (Nat.pos_of_ne_zero (by assumption)) (Nat.le_trans success.count.bounded (Nat.le_of_eq success.regular.bound_eq))
  | stoppedDuringTransfer stopped =>
    dsimp only at row
    split at row
    · dsimp only [Effect.returning] at row
      rw [(privconst% ProvableZdr.Gate.Proof.EngineProjection.WritePosition ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition.written) ..] at row
      exact s.1.bounded row tag
    · apply ((privconst% ProvableZdr.Gate.Proof.EngineProjection.WritePosition ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition.writeOffset) _ _ _ _ _ _ ?_).apply s.1.bounded row tag
      exact writeRange (Nat.pos_of_ne_zero (by assumption)) (Nat.le_trans stopped.written.property (Nat.le_of_eq stopped.regular.bound_eq))

private theorem refusal {k : KernelData} (s : Retry.State k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (source : ∀ i, Retry.Acts (check i)) :
    Retry.Acts (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact stripped s _ _)
    | with_reducible exact source _
    | with_reducible apply KernelKeeps.holds
    | with_reducible apply KernelKeeps.before_seal
    | with_reducible apply KernelKeeps.size_refusal_with sizeSignal
    | regular_io_step


theorem writevFile {k table} (s : Retry.State k) (d : DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) :
    Retry.Acts (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  -- lean-x86's writev checks the O_DIRECT gap and the immutable-file refusal
  -- after the directory check; neither changes the kernel
  repeat' first
    | with_reducible exact KernelKeeps.effect (vectorEffect s _ _)
    | (with_reducible apply refusal s; intro _; apply FileIO.iovecsAccess)
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.FileIORegular ProvableZdr.Gate.Proof.Sub.KfFields.FileIO.writevChoice)
    | with_reducible apply KernelKeeps.limit
    | with_reducible apply KernelKeeps.size_refusal_with sizeSignal
    | with_reducible apply Files.WriteActions.device
    | with_reducible apply Files.WriteActions.direct
    | with_reducible apply Files.WriteActions.immutable
    | with_reducible apply RetryWalk.read (Reads.importIovecs ..)
    | regular_io_step



end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition.IO
