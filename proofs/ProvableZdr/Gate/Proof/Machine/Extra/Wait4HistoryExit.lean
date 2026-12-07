import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryRelease
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryNotify
import ProvableZdr.Gate.Proof.Machine.Extra.NotifyStep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem exit_early_row {h s w tid t work a r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (peer : tid ≠ pid1) (cur : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .exiting work) (early : work.stage ≠ .notify)
    (ran : runOutcome s.external a (advanceExit work) (Engine.cpuInfo P) = .ok r) :
    r.outcome = .exits ∧ r.kernel.task? pid1 = s.external.task? pid1 := by
  cases st : work.stage with
  | notify => exact (early st).elim
  | cleanup =>
    obtain ⟨next,_,_,_,act⟩ := cleanup_outcome (answers := a) inv stop mi cur row phase st
    simp only [runOutcome,act] at ran
    cases a <;> cases ran
    refine ⟨rfl,?_⟩
    change (s.external.modifyTask tid (fun t => {t with phase := .exiting next})).task? pid1 = _
    rw [task?_modifyTask,ite_eq_right peer]
  | release =>
    obtain ⟨out,v,_,_,g,rfl,_,tables,_⟩ := KernelFrame.exit_release_result mi.pid1.noKvm mi.sockets cur row st ran
    refine ⟨out,?_⟩
    rw [KernelData.task?,tables.tasks]
    change (v.modifyTask tid _).task? pid1 = _
    rw [task?_modifyTask,ite_eq_right peer]
    exact show v.tasks.get? pid1 = _ by rw [g.quiet.tasks]; rfl

private theorem saved_reap (k : KernelData) (pid : ProcessId) (tid : Tid) :
    ((k.reapProcess pid).task? tid).bind (fun t => entryOf t.phase) =
    (k.task? tid).bind (fun t => entryOf t.phase) := by
  simp only [KernelData.task?, KernelData.reapProcess, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  cases row : k.tasks[tid]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some, Option.bind_some]
    split <;> first | rfl | split <;> simp_all [entryOf]

/-- A child's staged exit cannot discharge the parent's saved call, even when
notification would mark the parent's PID selector stale. -/
theorem exit_keeps_entry {h s w u tid t work a r es} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (peer : tid ≠ pid1) (cur : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (ran : runOutcome s.external a (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (fin : Engine.completeSyscall P s tid r = .next u es) : KeepsWait4Entry s u := by
  by_cases notify : work.stage = .notify
  · obtain ⟨out,v,st,nst,g,ret,published⟩ := KernelFrame.exit_notify_result mi cur row phase notify ran
    obtain ⟨_,facts⟩ := mi.procs
    have target := KernelFrame.completed_exit out fin
    have seen := (ret.publish st nst).task pid1
    rw [ite_eq_right peer] at seen
    have back : v.task? pid1 = s.external.task? pid1 := by simp only [KernelData.task?,g.quiet.tasks]
    intro task e found saved _ next now gone
    rw [target] at now
    rcases published with marked | reaped
    · rw [marked,seen,back,found] at now
      cases now; rw [saved] at gone; cases gone
    · rw [reaped] at now
      have kept := congrArg (fun x : Option Task => x.bind fun t => entryOf t.phase) now
      rw [saved_reap,seen,back,found] at kept
      change entryOf task.phase = entryOf next.phase at kept
      rw [saved,gone] at kept
      cases kept
  · obtain ⟨out,same⟩ := exit_early_row inv stop mi peer cur row phase notify ran
    exact .of_phases (by rw [KernelFrame.completed_exit out fin,same])

theorem exit_parent_phase {h s w u tid t work a r es} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (old : DefaultChildSignal s.external)
    (peer : tid ≠ pid1) (cur : s.external.current = some tid)
    (row : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (ran : runOutcome s.external a (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (fin : Engine.completeSyscall P s tid r = .next u es) :
    (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
  by_cases notify : work.stage = .notify
  · rw [KernelFrame.completed_exit (KernelFrame.exit_notify_result mi cur row phase notify ran).1 fin,
      exit_notify_parent_row mi old peer cur row notify ran]
  · obtain ⟨out,same⟩ := exit_early_row inv stop mi peer cur row phase notify ran
    rw [KernelFrame.completed_exit out fin,same]

end ProvableZdr.Gate.Proof.Extra.KernelStop
