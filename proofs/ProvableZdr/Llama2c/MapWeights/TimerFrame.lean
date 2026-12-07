import ProvableZdr.Llama2c.Basic.ReachableTimers
import ProvableZdr.Mallocng.Contracts

namespace ProvableZdr.Llama2c.MapWeights

open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- The mapper changes open descriptions and clock only through timer expiry. -/
def TimerFrame (m next : KernelData) : Prop :=
  TimersExpired m { m with openFiles := next.openFiles, time := next.time }

/-- An armed open description cannot be reached through the current descriptor table. -/
def TableQuiet (m : KernelData) : Prop :=
  ∀ table, m.currentFileTable? = some table → ∀ fd entry, table.descriptors.get? fd = some entry →
    (armedTimers m)[entry.openFileId]? = none

theorem TableQuiet.of_unarmed {m : KernelData} (quiet : NoArmedTimer m) : TableQuiet m := by
  have empty : (armedTimers m).isEmpty = true := by
    rw [Std.TreeMap.isEmpty_eq_size_eq_zero]
    simpa [armedCount] using armedCount_eq_zero quiet
  intro _ _ _ entry _
  cases found : (armedTimers m)[entry.openFileId]? with
  | none => rfl
  | some f =>
    have absent := Std.TreeMap.isEmpty_iff_forall_not_mem.mp empty entry.openFileId
    exact (absent (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [found]))).elim

theorem TableQuiet.of_reachable {s : KernelState} {tid : Tid} (cur : s.external.current = some tid)
    (quiet : Llama2c.ReachableTimersQuiet s tid) : TableQuiet s.external := by
  intro tab selected fd entry member
  unfold KernelData.currentFileTable? KernelData.currentTask? at selected
  rw [cur, Option.bind_some] at selected
  cases task : s.external.task? tid with
  | none => simp [task] at selected
  | some t =>
    simp only [task, Option.bind_some] at selected
    simp only [armedTimers, Std.TreeMap.getElem?_filter']
    cases lookup : s.external.openFiles.openFiles[entry.openFileId]? with
    | none => rfl
    | some f =>
      have found : LinuxUserPrelude.descriptorFile? s tid fd = some f := by
        unfold LinuxUserPrelude.descriptorFile?
        simp only [task, selected, member, Option.bind_some, Bind.bind, Option.bind_eq_bind]
        exact lookup
      cases target : f.target <;> simp [isArmed, target, Option.filter]
      rename_i state
      cases timer : state.timer <;> simp [timer]
      exact (quiet fd f state _ found target timer).elim

theorem TableQuiet.reachable {s : KernelState} {tid : Tid} (cur : s.external.current = some tid)
    (quiet : TableQuiet s.external) : Llama2c.ReachableTimersQuiet s tid := by
  intro fd f state deadline found target armed
  unfold LinuxUserPrelude.descriptorFile? at found
  cases task : s.external.task? tid with
  | none => simp [task] at found
  | some t =>
    cases table : s.external.fileTable? t.fileTable with
    | none => simp [task, table] at found
    | some tab =>
      cases member : tab.descriptors[fd]? with
      | none => simp [task, table, member] at found
      | some entry =>
        have selected : s.external.currentFileTable? = some tab := by
          simp [KernelData.currentFileTable?, KernelData.currentTask?, cur, task, table]
        have file : s.external.openFiles.openFiles[entry.openFileId]? = some f := by
          simpa [task, table, member] using found
        have empty := quiet tab selected fd entry member
        simp [armedTimers, file, isArmed, target, armed] at empty

namespace TimerFrame

theorem of_heap {m next : KernelData} (frame : KernelKept m next) : TimerFrame m next := by
  obtain ⟨tid, task, phase, k, _, _, times, eq, _⟩ := frame
  have h := times.mapKernel (fun x => {m with openFiles := x.openFiles, time := x.time})
    (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm, rfl⟩)
  have files := congrArg KernelData.openFiles eq
  have clock := congrArg KernelData.time eq
  unfold TimerFrame
  change next.openFiles = k.openFiles at files
  change next.time = k.time at clock
  rw [files, clock]
  exact h

theorem count {m next : KernelData} (frame : TimerFrame m next) :
    armedCount next ≤ armedCount m := by
  have decreases {a b : KernelData} (h : TimersExpired a b) : armedCount b ≤ armedCount a := by
    induction h with
    | refl => exact Nat.le_refl _
    | expire tm found target armed _ ih =>
      have step := armedCount_expired _ _ _ _ _ tm found target armed
      omega
  have bound := decreases (b := {m with openFiles := next.openFiles, time := next.time}) frame
  exact bound

theorem trans {a b c : KernelData} (ab : TimerFrame a b) (bc : TimerFrame b c) : TimerFrame a c := by
  have append {x y z : KernelData} (xy : TimersExpired x y) (yz : TimersExpired y z) :
      TimersExpired x z := by
    induction xy with
    | refl => exact yz
    | expire tm found target armed _ ih => exact .expire tm found target armed (ih yz)
  have later := bc.mapKernel (fun x => {a with openFiles := x.openFiles, time := x.time})
    (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm, rfl⟩)
  exact append ab later

/-- Every armed description at return was already armed at entry with the same contents. -/
theorem armedAtEntry {m next : KernelData} (frame : TimerFrame m next) {id : OpenFileId}
    {opened : OpenFile} (found : (armedTimers next)[id]? = some opened) :
    (armedTimers m)[id]? = some opened := by
  have prior {a b : KernelData} (h : TimersExpired a b) :
      (armedTimers b)[id]? = some opened → (armedTimers a)[id]? = some opened := by
    induction h with
    | refl => exact fun h => h
    | @expire k _ file _ st dl tm _ _ _ _ ih =>
      intro later
      have before := ih later
      rw [(armedTimers_expired k file st dl tm).getElem?_eq, Std.TreeMap.getElem?_erase] at before
      split at before <;> simp_all
  exact prior frame found

theorem tableQuiet {m next : KernelData} (frame : TimerFrame m next)
    (tables : next.currentFileTable? = m.currentFileTable?) (q : TableQuiet m) : TableQuiet next := by
  intro tab selected fd entry member
  have empty := q tab (tables ▸ selected) fd entry member
  cases found : (armedTimers next)[entry.openFileId]? with
  | none => rfl
  | some f => rw [frame.armedAtEntry found] at empty; contradiction

end TimerFrame

end ProvableZdr.Llama2c.MapWeights
