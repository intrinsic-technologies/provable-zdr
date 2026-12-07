import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.OpenTree
import ProvableZdr.Gate.Proof.Files.WriteMetadata

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.OpenPaths
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files

def SafeResult (k : KernelData) (req : Open.Request) : Open.LookupResult → Prop
  | .gap _ => False
  | .failed _ | .creatable .. => True
  | .existing file md =>
    (∀ err, Open.openTarget k req file md ≠ .error err) ∧
    (md.kind = .regular → ∀ c, md.removePrivileges c = md)

private theorem regular {k : KernelData} {req : Open.Request} {file md} (kind : md.kind = FileKind.regular)
    (mode : md.mode = 0o444) : SafeResult k req (.existing file md) := by
  constructor
  · intro err
    unfold Open.openTarget
    rw [kind]
    split <;> simp
  · intro _ c; exact Proof.Files.removePrivileges_0444 md c mode

private theorem device {k : KernelData} {minor req} (host : k.hostFacts.nsmMinor = some minor)
    (valid : Driver.validDynamicMinor minor = true) :
    SafeResult k req (.existing 2 (Boot.nsmMetadata minor)) := by
  have away : ¬ minor < 233 := by
    have lower : 255 < minor := (Bool.and_eq_true_iff.mp valid).1 |> of_decide_eq_true
    omega
  have registered : Driver.registered? (some minor) (.known .character ⟨10,minor⟩) = some .nsm := by
    simp [Driver.registered?, Driver.all, Driver.ranges, Driver.kvmNumber, Driver.nullNumber,
      Driver.MEM_MAJOR, Driver.MISC_MAJOR, Driver.KVM_MINOR, DeviceRange.single,
      DeviceRange.contains, valid, away]
    decide
  constructor
  · intro err
    unfold Open.openTarget
    split
    · simp
    -- lean-x86: `openDevice` no longer reads the open flags.
    change ((k.openDevice 2 (.known .character ⟨10,minor⟩)).map _) ≠ _
    simp [KernelData.openDevice,host,registered,Driver.open]
    all_goals (intro eq; cases eq)
  · intro impossible; cases impossible

private theorem checkAcl {md : FileMetadata} (no : md.hasAcl = false) (cred access) :
    checkPermission md cred access ≠ .unmodeledAcl := by
  simp only [checkPermission,no,Bool.false_and,Bool.false_eq_true,ite_false]
  split <;> simp

theorem lookupSafe {h s w minor} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (tree : TreeAt s.external minor) (p : OpenPath) (rs : Open.Resources) (req : Open.Request) :
    SafeResult s.external req (Open.lookup s.external rs req p.bytes) := by
  have resolvedAt := paths_resolve inv src tree p rs.fsContext.currentDirectory rs.credentials req.finalComponentPolicy
  have start : PathInit.lookupStart s.external rs.fileTable rs.fsContext req.dirfd p.bytes =
      .directory rs.fsContext.currentDirectory := by cases p <;> rfl
  obtain ⟨lim,limits⟩ := src.machine.file7.limits
  have mapped := congrArg Prod.fst limits
  change s.external.hostFacts.fileIdentitiesMapped = .known true at mapped
  unfold Open.lookup
  rw [start,mapped]
  rw [show (Recorded.known true).requireHoldsExcept (.fileIdentities "open") = .ok () from rfl]
  dsimp only
  cases result : s.external.fileSystem.resolveFrom rs.fsContext.currentDirectory rs.credentials p.bytes req.finalComponentPolicy with
  | gap why => rw [result] at resolvedAt; exact resolvedAt.elim
  | error err => cases err <;> trivial
  | absent parent name =>
    rw [result] at resolvedAt
    obtain ⟨rfl,rfl,rfl⟩ := resolvedAt
    have root := tree.1.rootMeta
    dsimp only
    rw [root]
    have acl := checkAcl (md := {metadata .directory 0o755 with linkCount := 3}) rfl rs.credentials
      {write := true,execute := true}
    by_cases creates : req.creates = true
    · simp only [creates,Bool.not_true,Bool.false_eq_true,ite_false]
      change SafeResult _ _ (match checkPermission {metadata .directory 0o755 with linkCount := 3}
        rs.credentials {write := true,execute := true} with | .denied => .failed _ | .unmodeledAcl => .gap _ | .permitted => .creatable 0 Llama2c.ckptName {metadata .directory 0o755 with linkCount := 3})
      split <;> first | trivial | contradiction
    · have no : req.creates = false := by cases eq : req.creates <;> simp_all
      simp only [no,Bool.not_false,ite_true]; trivial
  | found file md =>
    rw [result] at resolvedAt
    have fields : md.hasAcl = false ∧ checkedOpenImplementation md = .ok .shmem ∧
        SafeResult s.external req (.existing file md) := by
      cases p with
      | marker =>
        obtain ⟨rfl,rfl⟩ := resolvedAt
        exact ⟨rfl,rfl,regular rfl rfl⟩
      | nsm =>
        obtain ⟨rfl,rfl⟩ := resolvedAt
        exact ⟨rfl,rfl,device tree.2.1 tree.2.2⟩
      | model =>
        obtain ⟨rfl,hit⟩ := resolvedAt
        obtain ⟨reg,mode,_⟩ := tree.1.shape.model md hit
        obtain ⟨⟨⟨enc,verity,dax,acl⟩,_⟩,_⟩ := Proof.Files.model_features_history inv.reached
          (Proof.Files.metadata_edge_of_invariant inv).1 md hit
        refine ⟨acl,?_,regular reg mode⟩
        have ty := (src.machine.file7.metadata md hit).tmpfs
        simp only [checkedOpenImplementation,ty,reg]
        change (match (privconst% LinuxUser.Syscalls.Files.Descriptor LinuxUser.Syscalls.Files.featureFactsGap?)
          "open" md with | some reason => Except.error reason | none => .ok FileSystemImplementation.shmem) = _
        run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
          `LinuxUser.Syscalls.Files.Descriptor `LinuxUser.Syscalls.Files.featureFactsGap?))))
        simp [enc,verity,dax]
    have acl := checkAcl fields.1 rs.credentials req.accessRequest
    dsimp only
    rw [fields.2.1]
    repeat' first | exact fields.2.2 | trivial | contradiction | split

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.OpenPaths
