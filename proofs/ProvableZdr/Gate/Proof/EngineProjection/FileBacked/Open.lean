import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.BufferAction
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Driver
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsOpen

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem openTables {k rs req} (choice : Open.Choice k rs req)
    (noTrunc : ∀ device, req.truncates device = false) :
    memoryTables (Open.effect k rs req choice).kernel = memoryTables k := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    simp only [Open.effect, Files.truncate_on_open_eq, noTrunc, Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  | created => rfl
  | failed _ why =>
    cases why <;> try rfl
    case truncation requested _ _ _ =>
      simp only [noTrunc, Bool.false_eq_true] at requested

/-- Opening a model input uses read-only flags. Its only changes to the space
can be stack growth while reading the path and a driver teardown at return. -/
theorem openReply {k : KernelData} {raw answers cpu r} (old : KernelLayout k)
    (flags : raw.arg2 = Llama2c.openFlagsRO)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) : KernelLayout r.kernel := by
  have noTrunc (device : Bool) : (Open.Arguments.decode raw).toRequest.truncates device = false := by
    simp only [Open.Arguments.decode,Open.Arguments.toRequest,Open.Request.truncates]
    rw [flags]
    simp only [Open.Request.build]
    cases device <;> decide +kernel
  apply returning (f := fun a => growingStacks (Open.execute (.decode a))) rfl _ ran
  intro last v body
  apply bufferRetries old _ body
  intro c _
  constructor
  · intro d x ok
    obtain ⟨rs,choice,_,eq,_⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) ok
    exact .tables (eq ▸ openTables choice noTrunc)
  · intro i a n rem bad
    have path := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenFault
      ProvableZdr.Gate.Proof.Extra.ChildTrack.request_fault) (req := (Open.Arguments.decode raw).toRequest) bad
    exact BufferAction.stringFault path

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
