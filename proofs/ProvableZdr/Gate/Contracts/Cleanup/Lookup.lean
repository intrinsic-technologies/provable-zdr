import ProvableZdr.Gate.Contracts.Cleanup.Path
import ProvableZdr.Gate.Proof.Network

-- The pinned filesystem exposes resolveFrom but keeps its recursive walker private.
open Lean.Elab.Tactic.Conv in
local elab "unfoldLookup " n:ident : conv => do
  let x ← getLhs
  let some e := x.find? (fun e => e.isConst && Lean.privateToUserName e.constName! == n.getId) |
    throwError "absent lookup function {n}"
  applySimpResult (← Lean.Meta.unfold x e.constName!)

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
private theorem resolved_model {fs : FileSystem} {cwd cred file md}
    (shape : ModelFileShape fs)
    (found : fs.resolveFrom cwd cred [47,109] truncateRequest.finalComponentPolicy = .found file md) :
    file = 7 ∧ fs.metadata.get? 7 = some md := by
  obtain ⟨dir,dirAt⟩ := Option.isSome_iff_exists.mp shape.directory
  simp only [FileSystem.resolveFrom,
    show ([47,109] : List UInt8).isEmpty = false by decide,
    show ([47,109] : List UInt8).contains 0 = false by decide,
    show ¬([47,109] : List UInt8).length + 1 > pathMax by decide,
    show Path.parse [47,109] = ⟨true,[[109]],false⟩ by rfl,
    Bool.false_eq_true,↓reduceIte,shape.root,Id.run] at found
  conv at found => lhs; unfoldLookup LinuxUser.FileSystem.walk; unfoldLookup LinuxUser.FileSystem.searchableDirectory
  simp only [dirAt,show ([109] : List UInt8) ≠ Path.dot by decide,
    show ([109] : List UInt8) ≠ Path.dotDot by decide,↓reduceIte,List.isEmpty_nil,
    Bool.true_and,Bool.false_and,Bool.false_eq_true,
    show ¬ ([109] : List UInt8).length > nameMax by decide] at found
  cases rootMd : fs.metadata.get? 0 with
  | none => rw [rootMd] at found; contradiction
  | some root =>
    rw [rootMd] at found
    cases kind : root.kind <;> simp only [kind] at found <;> try contradiction
    case directory =>
      cases medium : root.fileSystemType with
      | none => rw [medium] at found; contradiction
      | some mediumType =>
        simp only [medium] at found
        cases names : mediumType.properties.resolvesNames <;>
          simp only [names,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at found <;> try contradiction
        cases enc : root.encrypted with
        | none => rw [enc] at found; contradiction
        | some encrypted =>
          cases encrypted <;> simp only [enc] at found <;> try contradiction
          cases allow : checkSearchPermission root cred <;> simp only [allow] at found <;> try contradiction
          cases ent : dir.entries.get? [109] with
          | none =>
            cases comp : dir.complete <;> simp only [ent,comp,Bool.false_eq_true,↓reduceIte] at found <;> contradiction
          | some entry =>
            have assigned := shape.name dir dirAt entry (by simpa only [show Llama2c.ckptName = [109] by decide +kernel] using ent)
            subst entry
            simp only [ent, bind, pure] at found
            cases fileAt : fs.metadata.get? 7 with
            | none => rw [fileAt] at found; contradiction
            | some m =>
              have reg := (shape.model m fileAt).1
              simp only [fileAt,reg] at found
              repeat' (split at found <;> try contradiction)
              cases found
              exact ⟨rfl,rfl⟩

private theorem lookup_found {k rs file md}
    (existing : Open.lookup k rs truncateRequest [47,109] = .existing file md) :
    k.fileSystem.resolveFrom rs.fsContext.currentDirectory rs.credentials [47,109]
      truncateRequest.finalComponentPolicy = .found file md := by
  have start : PathInit.lookupStart k rs.fileTable rs.fsContext truncateRequest.dirfd [47,109] =
      .directory rs.fsContext.currentDirectory := rfl
  unfold Open.lookup at existing
  simp only [start] at existing
  simp only [show truncateRequest.pathOnly = false by decide +kernel,
    show truncateRequest.creates = false by decide +kernel,
    show truncateRequest.directoryOnly = false by decide +kernel,
    Bool.false_and,Bool.false_eq_true,↓reduceIte, Bool.not_false] at existing
  split at existing <;> try contradiction
  split at existing <;> try contradiction
  all_goals repeat' first | contradiction | (split at existing)
  all_goals cases existing; assumption

/-- The immutable pathname and the filesystem invariant identify the inode and
its metadata for every successful existing-file lookup by the cleanup wrapper. -/
theorem truncate_lookup_model {h s w rs path file md} (inv : Invariant installed h s w)
    (hist : h ≠ []) (space : s.external.space? ⟨0⟩ = some rs.space)
    (copied : Open.prepare s.external rs truncateRequest = .ready path)
    (existing : Open.lookup s.external rs truncateRequest path = .existing file md) :
    file = 7 ∧ s.external.fileSystem.metadata.get? 7 = some md ∧ md.kind = .regular ∧
      s.external.fileSystem.isDeviceNode file = false := by
  have literal := truncate_prepare_model inv.endpoint.refined.machine.images space
  rw [literal] at copied
  cases copied
  have shape : ModelFileShape s.external.fileSystem := by
    cases inv.reached with
    | boot => contradiction
    | @snoc pre before d _ es _ _ => exact shape_after (inv.edges ⟨before,d,s,es⟩ (by simp)).files
  obtain ⟨inode,metadata⟩ := resolved_model shape (lookup_found existing)
  have regular := (shape.model md metadata).1
  refine ⟨inode,metadata,regular,?_⟩
  rw [FileSystem.isDeviceNode,inode,metadata]
  change md.kind.specialDevice?.isSome = false
  rw [regular]; rfl

end ProvableZdr.Gate.Proof.Cleanup
