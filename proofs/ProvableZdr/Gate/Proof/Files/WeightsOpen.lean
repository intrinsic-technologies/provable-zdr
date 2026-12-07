import ProvableZdr.Gate.Proof.Files.WeightsHistory
import ProvableZdr.Gate.Proof.Files.MetadataOpen
import ProvableZdr.Gate.Proof.Files.OpenReferences

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

abbrev WeightsContentsBound (first : Nat) (fs : FileSystem) : Prop :=
  ∀ size pages, fs.contents.get? 7 = some (.known size pages) →
    size ≤ weightsBytes ∧ WeightsPageMap first pages

private theorem emptyPages (first : Nat) : WeightsPageMap first {} := by
  intro i p present
  change none = some p at present
  contradiction

private theorem create_bound {first fs} (old : WeightsContentsBound first fs) (parent name md id) :
    WeightsContentsBound first (fs.createRegular parent name md id) := by
  intro size pages found
  change (fs.contents.insert id (.known 0 {}))[7]? = some (.known size pages) at found
  by_cases same : id = 7
  · subst id; rw [Std.TreeMap.getElem?_insert_self] at found
    cases found; exact ⟨Nat.zero_le _,emptyPages _⟩
  · exact old size pages (by simpa [Std.TreeMap.getElem?_insert,same] using found)

private theorem fill_zero {k : KernelData} {i : FileId} {pages}
    (zero : k.fileSystem.contents.get? i = some (.known 0 pages)) (ids : List Nat) :
    k.fillHoles i ids = k := by
  induction ids with
  | nil => rfl
  | cons p tail ih =>
    unfold KernelData.fillHoles
    simp only [List.foldl_cons,zero,show BackingStore.pageCount 0 = 0 from rfl,Nat.zero_le,decide_true,
      Bool.true_or,ite_true]
    exact ih

private theorem truncate_zero_bound {first : Nat} {k : KernelData} (old : WeightsContentsBound first k.fileSystem) (i : FileId) :
    WeightsContentsBound first (k.truncateFileContents i 0).fileSystem := by
  unfold KernelData.truncateFileContents
  cases before : k.fileSystem.contents.get? i with
  | none => exact old
  | some content =>
    obtain ⟨back,ps,resized⟩ : ∃ back ps, content.truncate k.backing 0 = (back,.known 0 ps) ∧
        (i = 7 → WeightsPageMap first ps) := by
      cases content with
      | unknown => exact ⟨_,_,rfl,fun _ => emptyPages _⟩
      | known sz map =>
        by_cases empty : sz ≤ 0
        · refine ⟨k.backing,map,?_,?_⟩
          · simp [FileContents.truncate,empty]
          · rintro rfl; exact (old _ _ before).2
        · let zeroMap : Std.TreeMap Nat BackingStore.PageId := {}
          have kept : (privconst% LinuxUser.FileSystem.Operations LinuxUser.keepPages) map 0 = zeroMap := by
            change map.toList.foldl (fun kept (pair : Nat × BackingStore.PageId) =>
              if pair.1 < 0 then kept.insert pair.1 pair.2 else kept) zeroMap = zeroMap
            simp only [Nat.not_lt_zero,ite_false]
            generalize map.toList = items
            induction items with
            | nil => rfl
            | cons pair tail ih => exact ih
          exact ⟨k.backing,zeroMap,by simp [FileContents.truncate,empty,kept,BackingStore.pageSize],fun _ => emptyPages _⟩
    obtain ⟨resize,within⟩ := resized
    dsimp only
    rw [resize]
    let u := {k with backing := back, fileSystem := k.fileSystem.setContents i (.known 0 ps)}
    have zero : u.fileSystem.contents.get? i = some (.known 0 ps) := Std.TreeMap.getElem?_insert_self
    change WeightsContentsBound first (u.syncFile i).fileSystem
    unfold KernelData.syncFile
    dsimp only
    simp only [fill_zero zero,zero]
    intro size pages found
    have eq : u.fileSystem.contents.get? 7 = some (.known size pages) := by
      split at found <;> exact found
    by_cases model : i = 7
    · subst i; rw [zero] at eq; cases eq
      exact ⟨Nat.zero_le _,within rfl⟩
    · apply old size pages
      change (k.fileSystem.contents.insert i _)[7]? = _ at eq
      simpa [Std.TreeMap.getElem?_insert,model] using eq

/-- Every open preserves the checkpoint's sparse-map bounds, including a new
file linked before an error and a truncate that fails after changing size. -/
theorem weights_open_effect {first : Nat} {k : KernelData} {rs req} (old : WeightsContentsBound first k.fileSystem)
    (choice : Open.Choice k rs req) : WeightsContentsBound first (Open.effect k rs req choice).kernel.fileSystem := by
  cases choice with
  | openedExisting _ _ _ file md _ _ _ next got =>
    cases open_target_kernel got
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> try exact old
    unfold KernelData.truncateFile
    split <;> first | exact old | exact truncate_zero_bound old _
  | created => exact create_bound old _ _ _ _
  | failed err why =>
    cases why <;> try exact old
    case createdAfterLookup => exact create_bound old _ _ _ _
    case truncation st => cases st <;> first | exact old | exact truncate_zero_bound old _

/-- The PID-1 open reply through driver release and return-to-user. -/
theorem weights_open_reply {first h s w u es answers c}
    (inv : Invariant installed h s w) (old : WeightsStorage first s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2) :
    WeightsContentsBound first u.external.fileSystem := by
  obtain ⟨r,dispatch,done_⟩ := pid1_dispatch inv.endpoint.pid1Process step observed pid
  rw [nr] at dispatch
  obtain ⟨tasks,_,v,out⟩ := open_dispatch_tables dispatch
  have endFrame := quiet_complete_frame out (fun _ found =>
    inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using found)) done_
  obtain ⟨source,rs,choice,initial,actual⟩ := open_dispatch_effect dispatch
  rw [endFrame.filesystem,actual]
  exact weights_open_effect (initial ▸ old.contents) choice

end ProvableZdr.Gate.Proof.Files
