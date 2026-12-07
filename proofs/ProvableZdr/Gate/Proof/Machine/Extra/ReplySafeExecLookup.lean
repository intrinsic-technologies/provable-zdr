import ProvableZdr.Gate.Proof.Sub.ExecIsolation.EngineFile
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecLookup
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Sub.ExecIsolation

/-- Absolute stat lookup of the child's measured pathname succeeds for every
current directory and credential row. Inode 4 retains the boot permissions. -/
theorem engineLookup {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cwd : FsContext) (cred : Credentials) :
    Syscalls.Files.StatResult.lookup s.external cwd cred enginePath .follow =
      .found ⟨4,metadata .regular 0o555⟩ := by
  have files := fun e mem => (inv.edges e mem).files
  have shape := Quiet.shape_of_invariant inv
  obtain ⟨dir,atRoot⟩ := Option.isSome_iff_exists.mp shape.directory
  have rootMd := Files.root_metadata_history inv.reached files
  obtain ⟨entry,md⟩ := engine_entry inv.reached files
  have search := (privconst% ProvableZdr.Gate.Proof.Files.Lookup
    ProvableZdr.Gate.Proof.Files.root_search_any) _ dir cred atRoot rootMd
  obtain ⟨_,limits⟩ := src.machine.file7.limits
  have mapped := congrArg Prod.fst limits
  change s.external.hostFacts.fileIdentitiesMapped = .known true at mapped
  unfold Syscalls.Files.StatResult.lookup Syscalls.Files.StatResult.lookupFrom
  rw [mapped]
  simp only [show (Recorded.known true).requireHoldsExcept (.fileIdentities "stat") = .ok () from rfl]
  have resolved : s.external.fileSystem.resolveFrom cwd.currentDirectory cred enginePath .follow = .found 4 (metadata .regular 0o555) := by
    have parsed : Path.parse enginePath = ⟨true,[engineName],false⟩ := by rfl'
    have nonempty : enginePath.isEmpty = false := rfl
    have noNul : enginePath.contains (0 : UInt8) = false := by decide +kernel
    have short : ¬ enginePath.length + 1 > Syscalls.Files.pathMax := by decide +kernel
    have dot : engineName ≠ Path.dot := by decide +kernel
    have dotDot : engineName ≠ Path.dotDot := by decide +kernel
    have nameShort : ¬ engineName.length > nameMax := by decide +kernel
    simp only [FileSystem.resolveFrom,nonempty,noNul,short,parsed,shape.root,
      Bool.false_eq_true,↓reduceIte]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk))))
    simp only [search,dot,dotDot,nameShort,↓reduceIte,List.isEmpty_nil,Bool.true_and,Bool.false_and,
      Bool.false_eq_true,entry dir atRoot,bind,pure,md]
    rfl
  rw [resolved]

/-- The file used by the successful pathname lookup decodes as the pinned engine. -/
theorem engineExecutable {h s w} (inv : Invariant installed h s w) :
    ∃ contents, s.external.fileSystem.contents.get? 4 = some contents ∧
      Loader.readExecutableFile contents s.external.backing = .ok Llama2c.Deploy.program := by
  obtain ⟨pages,found,bytes⟩ := engine_file inv.reached (fun e mem => (inv.edges e mem).files)
  exact ⟨_,found,decode_engine bytes⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
