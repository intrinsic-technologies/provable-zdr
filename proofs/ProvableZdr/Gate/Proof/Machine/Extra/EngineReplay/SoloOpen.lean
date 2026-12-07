import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRaw
import ProvableZdr.Gate.Proof.Machine.ChildOpen

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Check the new slot and all prior slots against the inserted description. -/
private theorem install {tid k} (h : SoloRaw tid k) (tab fd) (f : OpenFile) (closeOnExec)
    (plain : ∀ id, f.target ≠ .socket id) : SoloRaw tid (k.installOpenFile tab fd f closeOnExec) := by
  refine ⟨⟨⟨h.1.1.owner,h.1.1.group⟩,h.1.2.1,h.1.2.2⟩,?_⟩
  intro task table n slot opened row atTab desc hit
  let entry : DescriptorEntry := ⟨k.freshOpenFile,closeOnExec⟩
  change (k.openFiles.openFiles.insert k.freshOpenFile f)[slot.openFileId]? = some opened at hit
  rw [Std.TreeMap.getElem?_insert] at hit
  split at hit
  · cases hit; exact plain
  · rename_i prior
    change (k.modifyFileTable tab (·.insert fd entry)).fileTable? task.fileTable = some table at atTab
    rw [fileTable?_modifyFileTable] at atTab
    split at atTab
    · rename_i same
      obtain ⟨old,lookup,rfl⟩ := Option.map_eq_some_iff.mp atTab
      rw [descriptors_insert] at desc
      split at desc
      · have eq := Option.some.inj desc
        rw [←eq] at prior
        exact (prior (by simp [entry])).elim
      · exact h.2 row (same ▸ lookup) desc hit
    · exact h.2 row atTab desc hit

private theorem opened {tid k rs req} (h : SoloRaw tid k) (choice : Open.Choice k rs req) :
    SoloRaw tid (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain ⟨eq,kind⟩ := Opens.opened_source got
    subst next
    refine install ?_ _ _ _ _ ?_
    · run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
      split
      · exact h.quiet (Opens.Quiet.truncate ..)
      · exact h
    · rcases kind with eq | ⟨driver,eq⟩ <;> simp [eq]
  | created =>
    refine install ?_ _ _ _ _ ?_
    · exact h.quiet Quiet.same
    · simp
  | failed err why =>
    cases why <;> first | exact h | exact h.quiet Quiet.same | skip
    rename_i state
    cases state <;> first | exact h | exact h.quiet (Opens.Quiet.truncateContents ..)

set_option maxHeartbeats 600000 in
/-- Stack retries and the driver sweep leave the process table intact. Open may
install a regular file or a device description, both safe at an inline exit. -/
theorem soloOpen {tid k raw ans cpu r} (h : SoloRaw tid k)
    (ran : Syscalls.execute k 2 raw ans cpu = .ok r) : SoloRaw tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  apply h.returning (body := fun a => growingStacks (Open.execute (.decode a))) rfl _ ran
  intro c l v base inner
  apply Installs.retry_fields (P := SoloRaw tid) (Q := SoloRaw tid) (fun _ _ _ _ _ _ h => h.quiet (Quiet.grow ..)) _ base inner
  intro ctx last value held body
  obtain ⟨rs,choice,_,eq,_⟩ := ProvableZdr.Gate.Proof.Files.open_run_effect body
  exact eq ▸ opened held choice

end ProvableZdr.Gate.Proof.Extra.EngineReplay
