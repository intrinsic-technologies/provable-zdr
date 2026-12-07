import ProvableZdr.Gate.Proof.Files.CreateDispatch
import ProvableZdr.Gate.Proof.Machine.PrefixDecisions

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem request_fault {req : Open.Request} {c : Context} {id start count rem}
    (failed : req.execute.run c = .error (.input (.grewStack id start count rem))) :
    (checkUserString req.pathAddress pathMax).run c = .error (.input (.grewStack id start count rem)) := by
  simp only [Open.Request.execute, StateT.run_bind, StateT.run_get, pure_bind] at failed
  cases res : Open.Resources.read.run c with
  | error err =>
    rw [res] at failed; cases failed
    exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateDispatch ProvableZdr.Gate.Proof.Files.resources_no_growth)
      _ _ _ _ _ res).elim
  | ok pair =>
    obtain ⟨rs,mid⟩ := pair
    have original := (Files.open_resources_of_ok res).1
    subst mid
    rw [res] at failed
    dsimp only [bind,Except.bind] at failed
    have finish : Files.NoGrowth ((Open.Choice.read c.kernel rs req) >>= fun choice =>
        applyEffect (Open.effect c.kernel rs req choice)) :=
      Files.NoGrowth.bind (Files.open_choice_no_growth c.kernel rs req) (fun _ _ _ _ _ _ bad => by cases bad)
    split at failed
    · rcases KWalk.run_bind_error failed with fault | ⟨_,m,_,after⟩
      · exact fault
      · exact (finish m _ _ _ _ after).elim
    · exact (finish c _ _ _ _ failed).elim

private theorem unmapped_at_fault {k : KernelData} {task : Task} {sp : AddressSpace} {a n acc start count perm kind}
    (vm : k.space? task.space = some sp)
    (hit : StackGrowth.accessOutcome k task.space ((k.limits? task).getD {}) acc a n =
      .grows start count perm kind) : a / BackingStore.pageSize ≤ start ∧ sp.mapping? start = none := by
  unfold StackGrowth.accessOutcome at hit
  simp only [vm] at hit
  split at hit <;> try contradiction
  unfold StackGrowth.outcome at hit
  simp only [vm] at hit
  split at hit <;> try contradiction
  rename_i empty
  repeat' (split at hit <;> try (solve | cases hit))
  cases hit
  refine ⟨Nat.div_le_div_right (Nat.le_add_right ..),?_⟩
  rw [← LinuxUserProofs.Memory.getElem?_mappings]
  apply Std.TreeMap.getElem?_eq_none
  exact fun mem => empty (Std.TreeMap.contains_iff_mem.mpr mem)

private theorem check_fault {c : Context} {task : Task} {sp : AddressSpace} {a n id start count rem}
    (vm : c.kernel.space? task.space = some sp)
    (failed : ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor)
      task .read a n).run c = .error (.input (.grewStack id start count rem))) :
    id = task.space.val ∧ a / BackingStore.pageSize ≤ start ∧ sp.mapping? start = none := by
  revert failed
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  intro failed
  simp only [StateT.run_bind,StateT.run_get,pure_bind,vm] at failed
  repeat' (split at failed <;> try (solve | cases failed))
  rcases KWalk.run_bind_error failed with fault | ⟨b,mid,_,tail⟩
  · have never : Files.NoGrowth (readSucceedsOr Errno.EFAULT) := by
      unfold readSucceedsOr
      apply Files.NoGrowth.bind Files.NoGrowth.answer
      intro ans; split <;> first | apply Files.NoGrowth.pure | exact Files.NoGrowth.invalid
    exact (never _ _ _ _ _ fault).elim
  · cases b with
    | false => cases tail
    | true =>
      cases tail
      exact ⟨rfl,unmapped_at_fault vm (by assumption)⟩

/-- The only stack retry of an open starts at an unmapped page at or above the
address of the supplied name, in the caller’s own address space. -/
theorem open_fault_page {c : Context} {task : Task} {sp : AddressSpace} {raw id start count rem}
    (active : c.kernel.currentTask? = some task) (vm : c.kernel.space? task.space = some sp)
    (failed : (Open.execute (.decode raw)).run c = .error (.input (.grewStack id start count rem))) :
    id = task.space.val ∧ raw.arg1.toNat / BackingStore.pageSize ≤ start ∧ sp.mapping? start = none := by
  have fault := request_fault failed
  change (checkUserString raw.arg1.toNat pathMax).run c = _ at fault
  unfold checkUserString at fault
  simp only [StateT.run_bind, StateT.run_get, pure_bind, active, vm] at fault
  split at fault
  · unfold checkUserAccessFor at fault
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at fault
    split at fault <;> first | (solve | cases fault) | exact check_fault vm fault
  · split at fault <;> first | (solve | cases fault) | exact check_fault vm fault

end ProvableZdr.Gate.Proof.Extra.ChildTrack
