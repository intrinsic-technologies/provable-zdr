import ProvableZdr.Gate.Proof.MachineProcsGroupExit
import ProvableZdr.Gate.Proof.ProcFrames

/-! The process field across the kernel's handling of an unrepaired trap of a child task with
default dispositions: its group exit is staged and the processor is left idle. -/

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Each row of a valid table names a process in the table. -/
theorem row_process {k : KernelData} {tid : Tid} {t : Task} (valid : k.tasksValid = true)
    (found : k.task? tid = some t) : ∃ p, k.process? t.process = some p := by
  unfold KernelData.tasksValid at valid
  have mem : (tid,t) ∈ k.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 (tid,t) mem
  simp only [Bool.and_eq_true] at row
  have live := row.1.1.1.1.1.2
  cases lookup : k.process? t.process with
  | none => rw [lookup] at live; exact absurd live (by simp)
  | some p => exact ⟨p,rfl⟩

/-- A group other than init is not the whole task table while PID 1 is in it. -/
theorem fatal_has_peer {k : KernelData} {pid : ProcessId} {t : Task} (found : k.task? pid1 = some t)
    (root : t.process = .namespaceInit) (child : pid ≠ .namespaceInit) :
    (k.threadsInOrder pid).length ≠ k.tasks.size := by
  have member : (pid1,t) ∈ k.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  intro all
  rw [KernelData.threadsInOrder,List.length_mergeSort,← Std.TreeMap.length_toList] at all
  have eq := List.length_filter_eq_length_iff.mp all (pid1,t) member
  exact child ((beq_iff_eq.mp eq).symm.trans root)

/-- An unhandled trap of a child task: the field holds on the staged, idle successor. -/
theorem child_trap_facts {s u : KernelState} {tid : Tid} {es : List Event} {child : Option Tid}
    (ref : KernelData.TaskAt s.external tid) (trap : Trap) (growths : List Nat)
    (old : Facts s.external child) {init : Task} (parent : s.external.task? pid1 = some init)
    (root : init.process = .namespaceInit) (other : tid ≠ pid1) {held : Trap}
    (phase : ref.task.phase = .trapped held)
    (dispositions : ∀ p, s.external.process? ref.task.process = some p → ∀ n,
      (p.action n).handler = Signal.SIG_DFL ∨ (p.action n).handler = Signal.SIG_IGN)
    (edge : Engine.trapped P s ref trap growths = .next u es) : Facts u.external child := by
  have row : s.external.task? tid = some ref.task := Option.get_mem ref.present
  have leader := old.leaders tid ref.task row
  have group : ref.task.process ≠ .namespaceInit := by
    rw [leader]
    exact fun same => other (congrArg ProcessId.leaderTid same)
  obtain ⟨proc,found⟩ := row_process old.tasks row
  have calm : ∀ q t, s.external.task? q = some t → t.process = ref.task.process → t.phase ≠ .exec := by
    intro q t at_ same
    have eq : q = tid := congrArg ProcessId.leaderTid ((old.leaders q t at_).symm.trans (same.trans leader))
    subst q
    cases Option.some.inj (row.symm.trans at_)
    rw [phase]
    exact fun x => by cases x
  cases covered : Signal.pastEndGap s.external ref.task trap with
  | true => simp [Engine.trapped,found,covered] at edge
  | false =>
    cases sig : (if Signal.pastEndFault s.external ref.task trap then some Signal.SIGBUS
        else Signal.trapSignal trap s) with
    | none => simp [Engine.trapped,found,covered,sig] at edge
    | some signal =>
      have unhandled := LinuxUserProofs.forcedHandler_of_disposition (task := ref.task)
        (dispositions proc found signal)
      obtain ⟨model,_,_,_⟩ := unhandled_child_trap ref trap growths found group
        (fatal_has_peer parent root group) (by simp [ProcessId.requireNotGlobalInit,group]) covered sig unhandled
      rw [model] at edge
      cases edge
      apply old.groupExit
      · intro x mem
        unfold KernelData.threadsInOrder at mem
        obtain ⟨inside,same⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
        have at_ : s.external.task? x.1 = some x.2 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inside
        exact ⟨at_,calm x.1 x.2 at_ (beq_iff_eq.mp same)⟩
      · exact calm

end ProvableZdr.Gate.Proof.Procs
