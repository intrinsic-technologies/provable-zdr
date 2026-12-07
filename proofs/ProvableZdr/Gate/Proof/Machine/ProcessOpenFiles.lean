import ProvableZdr.Gate.Proof.Machine.ProcessHandlers

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

private def hasPipe (files : OpenFileTable) (id : OpenFileId) : Bool :=
  (files.openFiles.get? id).any fun opened => opened.target.testPipe matches .is _

private theorem heldByWait {k : KernelData} {tid task entry wait file}
    (found : k.task? tid = some task) (phase : task.phase = .blocked entry wait)
    (ref : file ∈ wait.references) : k.openFileHeld file = true := by
  have waits : k.tasks.toList.any (fun (_, t) => t.heldWait.any (·.references.contains file)) = true := by
    apply List.any_eq_true.mpr
    exact ⟨(tid, task), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
      by simpa [Task.heldWait, phase] using ref⟩
  exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr waits)))

private theorem waitValid {k : KernelData} {tid task entry w} (files : OpenFileTable)
    (found : k.task? tid = some task) (phase : task.phase = .blocked entry w) (gate : GateWait w)
    (keeps : ∀ id, k.openFileHeld id = true → hasPipe k.openFiles id = true → hasPipe files id = true)
    (valid : k.taskWaitValid w = true) :
    ({k with openFiles := files} : KernelData).taskWaitValid w = true := by
  have pipes (id) (ref : id ∈ w.references) := keeps id (heldByWait found phase ref)
  cases w <;> first | rfl | contradiction | skip
  all_goals simp only [KernelData.taskWaitValid, Bool.and_eq_true] at valid ⊢
  all_goals first
    | exact pipes _ (List.mem_singleton_self _) valid
    | exact ⟨⟨⟨pipes _ (List.mem_singleton_self _) valid.1.1.1, valid.1.1.2⟩, valid.1.2⟩, valid.2⟩

/-- A blocked gate call can require a live pipe description. Its wait holds the
description, so releases may drop other files while keeping process validity. -/
theorem Facts.openFiles {k : KernelData} {child} (old : Facts k child) (files : OpenFileTable)
    (keeps : ∀ id, k.openFileHeld id = true →
      (k.openFiles.openFiles.get? id).any (fun f => f.target.testPipe matches .is _) = true →
      (files.openFiles.get? id).any (fun f => f.target.testPipe matches .is _) = true) :
    Facts {k with openFiles := files} child := by
  refine ⟨old.domain.of_domains (fun _ m => m) (fun _ m => m), ?_, old.groups,
    old.fork.of_tables rfl rfl rfl, old.parents.of_processes rfl, old.leaders.of_tables rfl,
    old.noNotification, old.initParent.of_processes rfl, old.waits.of_tasks rfl⟩
  have prior := Bool.and_eq_true_iff.mp old.tasks
  apply Bool.and_eq_true_iff.mpr ⟨prior.1, List.all_eq_true.mpr ?_⟩
  rintro ⟨tid, task⟩ member
  have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp prior.2 (tid, task) member)
  apply Bool.and_eq_true_iff.mpr ⟨row.1, ?_⟩
  have found : k.task? tid = some task := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  cases phase : task.phase with
  | blocked e w =>
    apply waitValid files found phase (old.waits _ _ _ _ found phase) keeps
    simpa only [phase] using row.2
  | _ => rfl

/-- Moving a file position keeps the target of every open description. -/
theorem HandlerState.offset {k : KernelData} {child id file} (held : HandlerState child k)
    (found : k.openFiles.openFiles.get? id = some file) (n : Nat) :
    HandlerState child (k.setOpenFileOffset id file n) := by
  refine ⟨held.facts.openFiles _ ?_, ⟨?_, held.noKvm.vms⟩, ⟨held.ready.root, held.ready.init, held.ready.actions⟩, held.empty⟩
  · intro other _ was
    simp only [OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    split
    · rename_i eq
      obtain rfl : id = other := Std.LawfulEqCmp.eq_of_compare eq
      rw [found] at was
      exact was
    · exact was
  · intro other opened got obj
    simp only [KernelData.setOpenFileOffset, OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert] at got
    split at got
    · cases got; exact held.noKvm.files id file found obj
    · exact held.noKvm.files other opened got obj

end ProvableZdr.Gate.Proof.Procs
