import ProvableZdr.Gate.Proof.Machine.Extra.WaitPacket

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Reaping keeps the waiting caller's memory, and the status store issues a
growth marker only after the packet has supplied the zombie's usage. -/
theorem zombie_scan {k : KernelData} {task : Task} {entry : SyscallEntry} {child : Tid} {proc : Process} {addr : BitVec 64} {status why} (c : Context)
    (space : task.space = ⟨0⟩) (group : k.process? child.toProcessId = some proc)
    (parent : proc.parentThread = some pid1) (dead : proc.exitStatus = some status)
    (growth : c.failedGrowths ≠ none)
    (safe : k.pastEndStop? ⟨0⟩ .write addr.toNat 4 = none) :
    let calling := {k with current := some pid1}.setTask pid1 {task with phase := .syscall entry}
    (Wait4.resume (.pid child) addr 0).run {c with kernel := calling} = .error why →
    CopyStop k why ∧ (∀ sid start count left, why = .input (.grewStack sid start count left) → c.answers ≠ []) := by
  intro calling ran
  have row : calling.task? pid1 = some {task with phase := .syscall entry} := by simp [calling, task?_setTask]
  have cur : calling.currentTask? = some {task with phase := .syscall entry} := row
  have kin : calling.parentProcess? proc = some task.process := by simp [KernelData.parentProcess?, parent, row]
  rcases zombie_status_stop addr cur group kin dead ran with bad | ⟨charge, packet, word, nonempty, _, copy⟩
  · rcases bad with rfl | rfl
    all_goals exact ⟨⟨.input _, fun _ _ _ _ eq => by cases eq⟩, fun _ _ _ _ eq => by cases eq⟩
  · let after := (calling.reapProcess child.toProcessId).modifyProcess task.process charge
    have current : after.currentTask? = some {task with phase := .syscall entry} := by
      change (calling.reapProcess child.toProcessId).task? pid1 = _
      have hit := row
      simp only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] at hit
      simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map, hit]
      rfl
    have output (t : Task) (seen : after.currentTask? = some t) : after.pastEndStop? t.space .write addr.toNat 4 = none := by
      cases Option.some.inj (current.symm.trans seen)
      change k.pastEndStop? task.space .write addr.toNat 4 = none
      rwa [space]
    have stopped := status_store_stop (c := {c with answers := packet, kernel := after}) growth output copy
    exact ⟨⟨stopped.quiet, stopped.upper⟩, fun _ _ _ _ _ => nonempty⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
