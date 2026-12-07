import ProvableZdr.Gate.Proof.Machine.Extra.ExitCleanup
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem release_idle {k u : KernelData} {task es} (sockets : OnlyVsockSockets k)
    (idle : k.current = none) (released : k.releaseDepartedE [task] = .ok (u,es)) : u.current = none := by
  let A := fun (v : KernelData) => OnlyVsockSockets v ∧ v.current = none
  have rules : KernelFrame.ReleaseRules k A := by
    constructor
    · intro v hold id f; exact hold
    · intro v hold time last eq; rcases eq with rfl | rfl <;> exact hold
    · rintro v fd hold ⟨next,events⟩ ran
      exact ⟨(Files.release_open_survivors hold.1 ran).protocols hold.1,(Quiet.releaseChecked hold.1 ran).current.trans hold.2⟩
    · rintro v fd hold ⟨next,events⟩ ran
      exact ⟨(Files.release_one_survivors hold.1 ran).protocols hold.1,(Quiet.releaseOpenFile hold.1 ran).current.trans hold.2⟩
    · intro v hold t sp ft fs _ _ _; exact hold
  exact (KernelFrame.release_fold rules ⟨sockets,idle⟩ released).2

/-- Accepted exit handlers finish with nobody selected. The child is either
still exiting or has published its status and its task row has been removed. -/
theorem exit_reply_direct {h s w tid task work answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : KernelStop h s) (selected : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r) : replySafe.Direct tid r := by
  cases stage : work.stage with
  | cleanup =>
    obtain ⟨next,_,_,_,body⟩ := cleanup_outcome (answers := answers) inv stop mi selected found phase stage
    simp only [runOutcome,body] at ran
    cases answers <;> cases ran
    change ((((s.external.modifyTask tid (fun t => {t with phase := .exiting next})).task? tid).any (·.exitWork.isNone)) || false) = false
    simp [task?_modifyTask,found,Task.exitWork]
  | release =>
    obtain ⟨out,v,base,es,grows,rfl,release,tables,_⟩ := KernelFrame.exit_release_result mi.pid1.noKvm mi.sockets selected found stage ran
    have net : OnlyVsockSockets v := grows.induct_state mi.sockets (by
      intro k id start count region _ net
      unfold StackGrowth.grow
      split <;> exact net)
    have off := release_idle (k := {v.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none})
      (task := task) net rfl release
    have before : v.task? tid = some task := by simpa only [KernelData.task?,grows.quiet.tasks] using found
    have row : r.kernel.task? tid = some {task with phase := .exiting {work with stage := .notify}} := by
      rw [KernelData.task?,tables.tasks]
      change (v.modifyTask tid _).task? tid = _
      simp [task?_modifyTask,before]
    simp [replySafe.Direct,out,row,off,Task.exitWork]
  | notify =>
    obtain ⟨out,v,status,reported,growth,retired,finish⟩ := KernelFrame.exit_notify_result mi selected found phase stage ran
    have pub := retired.publish status reported
    have gone := pub.task tid
    simp only [ite_true] at gone
    unfold replySafe.Direct
    rw [out]
    rcases finish with eq | eq
    · rw [eq,pub.idle,gone]; rfl
    · rw [eq]
      have absent {k : KernelData} (gone : k.task? tid = none) :
          (k.reapProcess tid.toProcessId).task? tid = none := by
        change k.tasks[tid]? = none at gone
        simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map,gone,Option.map_none]
      rw [absent gone]
      have idle {k : KernelData} (off : k.current = none) : (k.reapProcess tid.toProcessId).current = none := off
      rw [idle pub.idle]; rfl

end ProvableZdr.Gate.Proof.Extra.KernelStop
