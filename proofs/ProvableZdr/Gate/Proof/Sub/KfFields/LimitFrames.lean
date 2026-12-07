import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.LinuxLemmas.Fvpl
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- Each surviving process keeps its exact resource-limit map. A reaped
group can disappear between decisions. -/
def Back (pid : ProcessId) (k u : KernelData) : Prop :=
  ∀ limits, (u.process? pid).map Process.limits = some limits →
    (k.process? pid).map Process.limits = some limits

theorem Back.refl (pid k) : Back pid k k := fun _ => id

theorem Back.trans {pid k m u} (first : Back pid k m) (last : Back pid m u) : Back pid k u :=
  fun limits row => first limits (last limits row)

theorem Back.stored {pid k u} (st : Stored k u) : Back pid k u :=
  fun _ row => (st.limits pid) ▸ row

theorem Back.tables {pid k u} (same : u.processes = k.processes) : Back pid k u :=
  fun _ row => by simpa only [KernelData.process?,same] using row

private theorem reap {pid k} (gone parent total) : Back pid k
    ((k.reapProcess gone).modifyProcess parent fun p => {p with reapedUsage := p.reapedUsage.add total}) := by
  apply Back.trans (m := k.reapProcess gone) _ (Back.stored (.modifyGroup _ parent
    (fun p => {p with reapedUsage := p.reapedUsage.add total}) (fun _ => rfl)))
  intro limits h
  by_cases eq : gone = pid
  · subst gone
    simp [KernelData.reapProcess,KernelData.process?] at h
  · have same : (k.reapProcess gone).process? pid = k.process? pid := by
      simp only [KernelData.reapProcess,KernelData.process?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase]
      split
      · exact (eq (Std.LawfulEqCmp.eq_of_compare (by assumption))).elim
      · rfl
    simpa only [same] using h

instance (pid : ProcessId) (base : KernelData) : RetryWalk.Property (Back pid base) where
  tables prior _ _ _ _ _ groups := prior.trans (.tables groups)
  task prior _ _ _ _ := prior
  stores prior st := by cases Procs.MemoryFrame.of_stores st; exact prior
  queue _ _ prior := prior
  fatal _ _ _ _ prior := prior.trans (.stored (.groupExit ..))
  reap gone parent total prior := prior.trans (reap gone parent total)
  grow _ prior := by unfold StackGrowth.grow; split <;> exact prior

theorem Back.run {pid k u} (edits : RunEdits k u) : Back pid k u := by
  induction edits with
  | generated frame =>
    obtain ⟨_,eq | ⟨_,_,_,_,_,_,eq⟩⟩ := frame.changes <;> rw [eq] <;> exact .tables rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    exact .tables rfl
  | growth grow =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grow
    unfold StackGrowth.grow
    split <;> exact .tables rfl
  | syscall => exact .tables rfl
  | groupExit => exact .stored (.groupExit ..)
  | trans _ _ a b => exact a.trans b

theorem other_step {s u d es} (mi : MachineInv s) (pid : ProcessId)
    (step : Engine.step P s d = .next u es) (other : ∀ a, d ≠ .reply a) : Back pid s.external u.external := by
  cases d with
  | run i => exact .run (run_edits mi step)
  | schedule tid => exact .stored (schedule mi step).stored
  | resume tid a => exact RetryWalk.preserve (F := Back pid s.external) mi (Back.refl pid s.external) step
  | network id ev =>
    obtain ⟨sock,_,_,rfl,_⟩ := KernelFrame.accepted mi step
    exact LinuxLemmas.Fvpl.networkResult_preserves (P := Back pid s.external) _ _ _ (Back.refl pid s.external)
      (fun _ _ _ h => h)
  | reply a => exact (other a rfl).elim
  | trigger _ _ => exact (show False from KernelFrame.accepted mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (show False from KernelFrame.accepted mi step).elim

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
