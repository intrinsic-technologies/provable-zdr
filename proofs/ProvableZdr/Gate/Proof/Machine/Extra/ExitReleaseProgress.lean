import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseTables

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM KernelFrame Released

private def Progress {ε α : Type} [KernelData.DepartedFold.Carrier α] (op : Except ε α) : Prop :=
  ∃ result, op = .ok result ∧ ReleaseTables (KernelData.DepartedFold.Carrier.kernel result)

private theorem ret {ε α : Type} [KernelData.DepartedFold.Carrier α] {v : α}
    (valid : ReleaseTables (KernelData.DepartedFold.Carrier.kernel v)) :
    Progress (pure v : Except ε α) := ⟨v,rfl,valid⟩

private theorem seq {ε α β : Type} [KernelData.DepartedFold.Carrier α] [KernelData.DepartedFold.Carrier β]
    {a : Except ε α} {f : α → Except ε β} (first : Progress a)
    (next : ∀ x, ReleaseTables (KernelData.DepartedFold.Carrier.kernel x) → Progress (f x)) :
    Progress (a >>= f) := by
  obtain ⟨x,ok,h⟩ := first
  rw [ok]; exact next x h

private theorem loop {ε α β : Type} [KernelData.DepartedFold.Carrier β] (items : List α) {b : β}
    {f : α → β → Except ε (ForInStep β)} (initial : ReleaseTables (KernelData.DepartedFold.Carrier.kernel b))
    (step : ∀ i a, ReleaseTables (KernelData.DepartedFold.Carrier.kernel a) → Progress (f i a)) :
    Progress (forIn items b f) := by
  induction items generalizing b with
  | nil => exact ret initial
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (step x b initial)
    rintro (a | a) h
    · exact ret h
    · exact ih h

private theorem checked {k : KernelData} (fd : OpenFileId) (h : ReleaseTables k) :
    Progress (k.releaseOpenFileChecked fd) := by
  obtain ⟨u,events,ok,next,_⟩ := release_open_tables h fd
  obtain ⟨gap,rfl,-⟩ := KernelData.releaseOpenFileCheckedE_ok ok
  exact ⟨k.releaseOpenFile fd,by rw [KernelData.releaseOpenFileChecked_eq,gap],next⟩

private theorem unchecked {k : KernelData} (fd : OpenFileId) (h : ReleaseTables k) :
    ReleaseTables (k.releaseOpenFile fd) := by
  obtain ⟨u,events,ok,next,_⟩ := release_open_tables h fd
  obtain ⟨-,rfl,-⟩ := KernelData.releaseOpenFileCheckedE_ok ok
  exact next

local macro "release_state" : tactic => `(tactic| first
  | assumption
  | (apply unchecked; assumption)
  | (refine ReleaseTables.frame ‹ReleaseTables (KernelData.DepartedFold.Carrier.kernel _)› ?_ ?_ ?_ ?_ <;> rfl)
  | (refine ReleaseTables.frame ‹ReleaseTables _› ?_ ?_ ?_ ?_ <;> rfl))

set_option maxHeartbeats 1400000 in
/-- Every checked release in the exit stage succeeds. -/
theorem departed_progress {k : KernelData} {task : Task} (initial : ReleaseTables k) :
    ∃ u es, k.releaseDepartedE [task] = .ok (u,es) := by
  have driver (u : KernelData) : k.driverLeavesUnspecified (.exit u) = false := by
    simp [KernelData.driverLeavesUnspecified,KernelData.kvm,initial.noKvm.vms]
  suffices ok : Progress (k.releaseDeparted [task]) by
    obtain ⟨u,run,_⟩ := ok
    exact ⟨u,_,KernelData.releaseDepartedE_of_ok run⟩
  unfold KernelData.releaseDeparted
  simp only [List.forIn_cons,List.forIn_nil,driver,Bool.false_eq_true,ite_false,pure_bind]
  repeat' first
    | (apply ret; release_state)
    | (apply checked; release_state)
    | (refine loop _ (by release_state) (fun _ acc valid => ?_))
    | (refine seq ?_ (fun x valid => ?_))
    | dsimp only
    | split

end ProvableZdr.Gate.Proof.Extra.KernelStop
