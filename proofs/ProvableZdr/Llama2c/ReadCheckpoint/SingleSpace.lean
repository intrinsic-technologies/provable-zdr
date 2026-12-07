import ProvableZdr.Mallocng.LaunchSys

namespace ProvableZdr.Llama2c.ReadCheckpoint
open LinuxUser LinuxUserProofs Mallocng
open LinuxUserPrelude (LoadedWith)

/-- The complete address-space table has only the current task's key.
The space stored under that key can change during a heap operation. -/
def SingleSpaceId (m : KernelData) : Prop :=
  ∃ task, m.currentTask?=some task ∧ ∀ sid sp, m.space? sid=some sp → sid=task.space

namespace SingleSpaceId

theorem atLaunch {initial tid input launch} (h : LoadedWith Spec.P Img.elfBytes input launch initial tid) :
    SingleSpaceId initial.external := by
  obtain ⟨sp,selected,_⟩ := (heapSys_atLaunch h).space
  cases cur : initial.external.currentTask? with
  | none => simp [KernelData.currentSpace?,cur] at selected
  | some task => exact ⟨task,cur,fun _ _ found => spaceDomainAtLaunch h cur found⟩

theorem kept {m k ws} (h : SingleSpaceId m) (fr : KeptBytes m k ws) : SingleSpaceId k := by
  obtain ⟨_,rfl⟩ := fr.eq
  exact h

end SingleSpaceId
end ProvableZdr.Llama2c.ReadCheckpoint
