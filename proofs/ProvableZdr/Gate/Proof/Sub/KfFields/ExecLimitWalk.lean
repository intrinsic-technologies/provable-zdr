import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitSites
import ProvableZdr.Gate.Proof.Sub.KfFields.ExecSecurity
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitFrames

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame
open Extra.ChildTrack

/-- Transport a surviving group through an actual edge, including the update recorded by its call. -/
def Effect (pid : ProcessId) (setting : Option (Nat × ResourceLimit)) (k u : KernelData) : Prop :=
  ∀ p, u.process? pid = some p → ∃ prev, k.process? pid = some prev ∧
    p.limits = setting.toList.foldl insertSetting prev.limits

theorem Effect.of_back {pid k u} (frame : Back pid k u) : Effect pid none k u := by
  intro p found
  have row := frame p.limits (by simp [found])
  obtain ⟨prev,old,same⟩ := Option.map_eq_some_iff.mp row
  exact ⟨prev,old,same.symm⟩

theorem walk_limits {tid channels start xs ph s} (walk : Walk rules tid channels start xs ph s)
    {seed : ResourceLimits} (birth : ∀ p, start.external.process? tid.toProcessId = some p → p.limits = seed)
    (steps : ∀ e ∈ xs, Effect tid.toProcessId (setting tid e) e.before.external e.after.external) :
    ∀ p, s.external.process? tid.toProcessId = some p →
      p.limits = (xs.filterMap (setting tid)).foldl insertSetting seed := by
  induction walk with
  | born => exact birth
  | @step tail a b e old _ _ _ ih =>
    intro p found
    obtain ⟨prev,row,same⟩ := steps e (by simp) p found
    rw [same,ih (fun prior member => steps prior (List.mem_append_left _ member)) prev row]
    cases h : setting tid e <;> simp [List.filterMap_append,List.foldl_append,h]

/-- At the committing read, the five archived child calls determine the concrete
limit map, and the credential equality determines the secure flag. -/
theorem at_read {tid channels start xs ph s} {v : ExecIsolation.ExecRead} {raw ip sp u l}
    {seed root sys user nrOpen}
    (walk : Walk rules tid channels start xs ph s)
    (birth : ∀ p, start.external.process? tid.toProcessId = some p → p.limits = seed)
    (steps : ∀ e ∈ xs, Effect tid.toProcessId (setting tid e) e.before.external e.after.external)
    (measured : SiteRows tid (xs.filter (isSetter tid)) siteValues)
    (growth : Grows s.external v.kernel) (holds : v.Holds raw tid ip sp u)
    (leader : v.task.process = tid.toProcessId)
    (deployment : l = Llama2c.deployment seed root sys user nrOpen)
    (credentials : v.fresh.credentials = l.credentials) :
    v.process.limits = l.inherited.limits ∧ v.launch.secure = l.secure := by
  refine ⟨?_,exec_secure_of_credentials holds deployment credentials⟩
  have row := holds.process
  simp only [KernelData.currentProcess?,KernelData.currentTask?,holds.current,Option.bind_some,holds.found,
    leader,KernelData.process?,growth.quiet.processes] at row
  have result := walk_limits walk birth steps v.process row
  rw [five_of_rows measured,fold_deployed] at result
  subst l
  exact result

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
