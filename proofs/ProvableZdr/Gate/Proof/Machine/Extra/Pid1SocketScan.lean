import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketClose
import ProvableZdr.Gate.Proof.Faithful.AttemptBoundaries

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem noChild_before_fork {h} (prior : AttemptPriorForksFail h) : outstandingChild h = none := by
  have one {edge : Edge} (member : edge ∈ h) : childAfter none edge = none := by
    unfold childAfter
    cases got : edge.call with
    | none => rfl
    | some c =>
      dsimp only
      split
      · rfl
      · rename_i parent
        have init : c.tid = pid1 := Classical.not_not.mp parent
        by_cases fork : c.nr = 57
        · rw [fork]
          cases result : c.result with
          | none => rfl
          | some v => exact ite_eq_right (Int.not_lt.mpr (prior edge member c got init fork v result))
        · by_cases wait : c.nr = 61
          · rw [wait]; cases c.result <;> rfl
          · split <;> first | rfl | contradiction
  change h.foldl childAfter none = none
  clear prior
  induction h with
  | nil => rfl
  | cons a tail ih =>
    rw [List.foldl_cons,one (List.mem_cons_self ..)]
    exact ih (fun member => one (List.mem_cons_of_mem _ member))

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- Before fork there is no foreign table. The process domain and the actual pending close
account for all held waits. -/
theorem scan {s : KernelState} (call : KernelData.PendingSyscall s.external pid1)
    (domain : ProcessDomain s.external none)
    (single : ∀ id table, s.external.fileTable? id = some table → id = call.task.fileTable) :
    SoleAtClose s call := by
  intro id f sid atFd old tag only
  let fd := ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
  let closed := s.external.modifyFileTable call.task.fileTable (·.erase fd)
  change closed.openFileHeld id = false
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  have descriptors : closed.fileTables.toList.any (fun (_, table) =>
      table.descriptors.toList.any fun (_, entry) => entry.openFileId == id) = false := by
    apply List.any_eq_false.mpr
    rintro ⟨name,t⟩ mem held
    have hit : closed.fileTable? name = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    change (s.external.modifyFileTable _ _).fileTable? name = some t at hit
    rw [fileTable?_modifyFileTable] at hit
    split at hit
    · rename_i same
      subst name
      obtain ⟨before,tabled,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨⟨n,e⟩,present,yes⟩ := List.any_eq_true.mp held
      have entry : (before.erase fd).descriptors.get? n = some e :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present
      simp only [FileTable.erase,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase] at entry
      split at entry
      · contradiction
      · rename_i distinct
        have eq : e.openFileId = id := eq_of_beq yes
        have he : before.descriptors.get? n = some e := entry
        have number := only n (by simp only [slot,found,tabled,he,Option.bind_eq_bind,Option.bind_some,Option.pure_def,eq])
        exact distinct (by rw [number]; exact Std.ReflCmp.compare_self)
    · exact (by rename_i apart; exact (apart (single _ _ hit)).elim)
  have waits : closed.tasks.toList.any (fun (_, t) => t.heldWait.any (·.references.contains id)) = false := by
    apply List.any_eq_false.mpr
    rintro ⟨tid,t⟩ mem
    have row : s.external.task? tid = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    have init := domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))
    obtain rfl := init.resolve_right nofun
    obtain rfl := Option.some.inj (found.symm.trans row)
    simp [Task.heldWait,phase]
  have stored : closed.openFiles.openFiles.get? id = some f := old
  have noDriver : closed.openFileHeldByDriver id = false := by
    simp only [KernelData.openFileHeldByDriver,KernelData.openFileHeldByKvm,
      KernelData.openFileHeldByVcpuMapping,KernelData.openFileHeldByKvmRun,stored,Option.any_some,tag]
    rfl
  simp only [KernelData.openFileHeld,KernelData.openFileHeldByDescriptorOrWait,descriptors,waits,noDriver,
    Bool.or_self]

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
