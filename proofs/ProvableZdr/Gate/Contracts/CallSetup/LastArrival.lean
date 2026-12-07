import ProvableZdr.Gate.Contracts.CallSetup.FallthroughHistory
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- An idle edge at a target has the visible parent PC on both sides. -/
def idleAt (e : Edge) (target : BitVec 64) : Prop :=
  parentInstruction e = none ∧ parentAt e.before target ∧ parentAt e.after target

private theorem last_arrival_reached {h s target} (reach : Reached installed h s)
    (away : target ≠ 0x400000) (atTarget : parentAt s target) :
    ∃ pre e idle, h = pre ++ e :: idle ∧ parentAt e.after target ∧
      ¬ (parentInstruction e = none ∧ parentAt e.before target) ∧ ∀ x ∈ idle, idleAt x target := by
  classical
  induction reach with
  | boot ok loaded =>
    obtain ⟨ctx,found,ip⟩ := atTarget
    have entry := (boot_machine (img := Img.image) rfl loaded).entry
    exact (away (ip.symm.trans (Control.bootContext entry (boot_pid1_process loaded).2 ctx found))).elim
  | @snoc h s d t es _ _ ih =>
    let e : Edge := ⟨s,d,t,es⟩
    by_cases same : parentInstruction e = none ∧ parentAt s target
    · obtain ⟨pre,a,idles,split,atA,arrived,rest⟩ := ih same.2
      refine ⟨pre,a,idles ++ [e],by simp [split,e],atA,arrived,?_⟩
      intro x member
      rcases List.mem_append.mp member with earlier | last
      · exact rest x earlier
      · cases List.mem_singleton.mp last
        exact ⟨same.1,same.2,atTarget⟩
    · exact ⟨h,e,[],rfl,atTarget,same,by simp⟩

/-- Starting at a reached visible PC, recover the actual last arrival edge,
its archived source invariant and the exact following idle suffix. A syscall
reply whose source has no visible parent context is itself an arrival. -/
theorem last_arrival {h s w target} (inv : Invariant installed h s w)
    (away : target ≠ 0x400000) (atTarget : parentAt s target) :
    ∃ pre e idle cursor, h = pre ++ e :: idle ∧ Invariant installed pre e.before cursor ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧
      parentAt e.after target ∧ ¬ (parentInstruction e = none ∧ parentAt e.before target) ∧
      (∀ x ∈ idle, idleAt x target) ∧ idle.filterMap parentInstruction = [] := by
  obtain ⟨pre,e,idle,rfl,atE,arrived,rest⟩ := last_arrival_reached inv.reached away atTarget
  obtain ⟨cursor,src⟩ := inv.prefix pre.length e (by simp)
  refine ⟨pre,e,idle,cursor,rfl,by simpa using src,(last_segment (e := e) inv.reached).1,atE,arrived,rest,?_⟩
  apply List.filterMap_eq_nil_iff.mpr
  intro x mem
  exact (rest x mem).1

end ProvableZdr.Gate.Proof.CallSetup
