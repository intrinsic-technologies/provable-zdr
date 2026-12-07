import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.ExtraDefs

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A waitable child of namespace init has no task. Every non-parent task in
the target of a PID-1 retry would have to come from the source domain. -/
theorem parent_only_after_reap {h s cursor u task child proc status answers es}
    (inv : Invariant installed h s cursor) (mi : MachineInv s)
    (group : s.external.process? (Tid.toProcessId child) = some proc)
    (parent : proc.parentThread = some pid1) (dead : proc.exitStatus = some status)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) {id : Tid}
    (row : u.external.task? id = some task) : id = pid1 := by
  apply Classical.byContradiction
  intro other
  obtain ⟨_,_,_,_,_,_,_,_,_,history,_,_⟩ := (KernelFrame.resume mi step).trace
  obtain ⟨old,was,_⟩ := history.others id task other row
  obtain ⟨_,procs⟩ := mi.procs
  have away : child.toProcessId ≠ .namespaceInit := by
    intro init
    have none := procs.initParent proc (init ▸ group)
    rw [parent] at none; cases none
  have domain := inv.endpoint.refined.lifetime.domain
  have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was)
  have tracked := (domain.task id member).resolve_left other
  have grp := (domain.group _ (Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (Option.isSome_of_eq_some group))).resolve_left away
  rw [← tracked] at grp
  have same : child = id := congrArg ProcessId.leaderTid (Option.some.inj grp)
  subst id
  exact ProcessDomain.departed procs.tasks procs.groups group (by simp [dead]) member

end ProvableZdr.Gate.Proof.Extra.KernelStop
