import ProvableZdr.Gate.Proof.Files.Lookup

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser

local macro "walkDirs" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk))
local macro "searchDir" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))
local macro "parentDir" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.parentDirectory))
local macro "finalRes" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.finalResult))

/-- The search check fails only with a gap or an error, never with a found file. -/
private theorem search_not_found {fs : FileSystem} {cred : Credentials} {cur : FileId}
    {file : FileId} {md : FileMetadata} (h : searchDir fs cred cur = .error (.found file md)) : False := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory)) at $(Lean.mkIdent `h):ident))
  repeat' first | contradiction | (solve | cases h) | split at h

/-- The parent step fails only with a gap. -/
private theorem parent_not_found {fs : FileSystem} {current : FileMetadata} {dir : Directory}
    {file : FileId} {md : FileMetadata} (h : parentDir fs current dir = .error (.found file md)) : False := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.parentDirectory)) at $(Lean.mkIdent `h):ident))
  repeat' first | contradiction | (solve | cases h) | split at h

private theorem final_found {fs : FileSystem} {cur : FileId} {only : Bool} {file : FileId}
    {md : FileMetadata} (h : finalRes fs cur only = .found file md) : fs.metadata.get? file = some md := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.finalResult)) at $(Lean.mkIdent `h):ident))
  repeat' first | contradiction | (cases h; assumption) | split at h

/-- A walk finds only files whose metadata it read from the tree. On lean-x86 `walk` is
pure (no `onLookup` hook), so this is an induction on the symlink fuel and then the components. -/
private theorem walk_found (fs : FileSystem) (cred : Credentials) (policy : FinalComponentPolicy) :
    ∀ (fuel cur : Nat) (xs : List (List UInt8)) (only : Bool) (file : FileId) (md : FileMetadata),
      walkDirs fs cred policy fuel cur xs only = ResolveResult.found file md →
      fs.metadata.get? file = some md := by
  intro fuel
  induction fuel using Nat.strongRecOn
  rename_i fuel ihFuel
  intro cur xs
  induction xs generalizing cur with
  | nil =>
    intro only file md ok
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)) at $(Lean.mkIdent `ok):ident))
    exact final_found ok
  | cons c rest ihRest =>
    intro only file md ok
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)) at $(Lean.mkIdent `ok):ident))
    repeat' first
      | contradiction
      | (cases ok; assumption)
      | exact ihRest _ _ _ _ ok
      | exact ihFuel _ (by omega) _ _ _ _ _ ok
      | (subst ok; exact (search_not_found (by assumption)).elim)
      | (subst ok; exact (parent_not_found (by assumption)).elim)
      | (dsimp only at ok)
      | split at ok

/-- Every successful path lookup returns the captured metadata from the same tree. -/
theorem resolve_found {fs : FileSystem} {start cred path policy file md}
    (h : fs.resolveFrom start cred path policy = .found file md) :
    fs.metadata.get? file = some md := by
  unfold FileSystem.resolveFrom at h
  repeat' first | contradiction | exact walk_found _ _ _ _ _ _ _ _ _ h | (dsimp only at h) | split at h

/-- An existing-file open can only install an ID whose metadata was already present. -/
theorem lookup_existing {k rs request path file md}
    (found : Syscalls.Files.Open.lookup k rs request path = .existing file md) :
    k.fileSystem.metadata.get? file = some md := by
  unfold Syscalls.Files.Open.lookup at found
  repeat' first
    | contradiction
    | (cases found; exact resolve_found (by assumption))
    | split at found

end ProvableZdr.Gate.Proof.Files
