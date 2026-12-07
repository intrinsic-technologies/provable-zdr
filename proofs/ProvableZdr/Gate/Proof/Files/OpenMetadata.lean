import ProvableZdr.Gate.Proof.Files.MetadataHistory
import ProvableZdr.Gate.Proof.Files.OpenTables

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private def metadataView (k : KernelData) := (k.fileSystem.nextFile,k.fileSystem.metadata)

private theorem unchanged {k u : KernelData} (same : metadataView u = metadataView k) :
    ModelMetadataStep k.fileSystem u.fileSystem := by
  have cursor := congrArg Prod.fst same
  have table := congrArg Prod.snd same
  exact ⟨fun present => (show u.fileSystem.metadata = k.fileSystem.metadata from table) ▸ present,
    fun moved => (moved cursor).elim⟩

private theorem fill (k : KernelData) (file indices) : metadataView (k.fillHoles file indices) = metadataView k := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => metadataView u = metadataView k) _ _ rfl
  intro u ih _ _
  repeat' first | exact ih | split

private theorem sync (k : KernelData) (file) : metadataView (k.syncFile file) = metadataView k := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill k file _

private theorem contents (k : KernelData) (file size) :
    metadataView (k.truncateFileContents file size) = metadataView k := by
  unfold KernelData.truncateFileContents
  split <;> first | rfl | exact sync _ file

private theorem trunc (k : KernelData) (file size credentials) :
    ModelMetadataStep k.fileSystem (k.truncateFile file size credentials).fileSystem := by
  unfold KernelData.truncateFile
  split
  · exact .refl _
  · let u := k.truncateFileContents file size
    have base := unchanged (contents k file size)
    apply base.trans
    refine ⟨?_,fun different => (different rfl).elim⟩
    intro present
    change ((u.fileSystem.metadata.modify file _)[7]?).isSome = true
    rw [Std.TreeMap.getElem?_modify]
    split
    · rename_i equal
      have eq : file = 7 := Std.LawfulEqCmp.eq_of_compare equal
      change (u.fileSystem.metadata.get? 7).isSome = true at present
      simpa only [Option.isSome_map,eq,Std.TreeMap.get?_eq_getElem?] using present
    · exact present

local macro "openSource" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.OpenReferences `ProvableZdr.Gate.Proof.Files.opened_source))

theorem open_effect_metadata {k rs req} (choice : Open.Choice k rs req) :
    ModelMetadataStep k.fileSystem (Open.effect k rs req choice).kernel.fileSystem := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨rfl,_⟩ := openSource got
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | exact .refl _ | exact trunc next file 0 rs.credentials
  | created => exact .create _ _ _ _ _
  | failed _ why =>
    cases why <;> try exact .refl _
    case createdAfterLookup => exact .create _ _ _ _ _
    case truncation st => cases st <;> first | exact .refl _ | exact unchanged (contents _ _ _)

private theorem retry {α} (body : SysM α)
    (preserves : ∀ {ctx next v}, body.run ctx = .ok (v,next) →
      ModelMetadataStep ctx.kernel.fileSystem next.kernel.fileSystem)
    {ctx next v} (ran : (growingStacks body).run ctx = .ok (v,next)) :
    ModelMetadataStep ctx.kernel.fileSystem next.kernel.fileSystem := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack mapping
        have later := ih _ _ ran
        unfold StackGrowth.grow at later
        split at later <;> exact later
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact preserves ok
    · contradiction

/-- All opens preserve allocated model metadata, even on truncation errors,
and every cursor advance to 8 installs inode 7. -/
theorem open_dispatch_metadata {k raw answers cpu result}
    (done : Syscalls.execute k 2 raw answers cpu = .ok result) :
    ModelMetadataStep k.fileSystem result.kernel.fileSystem := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v,last,sid,post,ran,_,sweep,endState⟩ := dispatch_return which done
  rw [endState,(driver_frame sweep).2.1]
  apply retry _ _ ran
  intro ctx next value executed
  obtain ⟨_,choice,_,effect,_⟩ := open_run_effect executed
  rw [effect]
  exact open_effect_metadata choice

end ProvableZdr.Gate.Proof.Files
