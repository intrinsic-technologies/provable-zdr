import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Held
import ProvableZdr.Gate.Proof.Machine.Extra.ExitCleanup

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs Walk

private theorem cleanup {ctx last : Context} {tid task work clear v}
    (waits : GateWaits ctx.kernel) (selected : ctx.kernel.current = some tid)
    (owner : ctx.kernel.task? tid = some task) (stage : work.stage = .cleanup)
    (store : work.childTidStore = none) (raw : (Exit.advance work clear).run ctx = .ok (v,last)) :
    ∃ mid next, KernelFrame.StoreEdits ctx.kernel mid ∧
      last.kernel = {mid.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none} ∧
      next.wait = work.wait ∧ next.childTidStore = none ∧ next.stage ≠ .notify := by
  unfold Exit.advance at raw
  obtain ⟨caller, _, getId, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, idEq⟩ := run_getCurrent getId
  obtain rfl : tid = caller := Option.some.inj (selected.symm.trans idEq)
  obtain ⟨t, _, getTask, raw⟩ := run_bind_ok raw
  obtain ⟨rfl, row⟩ := run_getCurrentTask getTask
  obtain rfl : task = t := by simpa only [KernelData.currentTask?, selected, Option.bind_some, owner,
    Option.some.injEq] using row
  have raw := Transfers.run_get_bind raw
  rw [stage] at raw
  dsimp only at raw
  rw [store] at raw
  dsimp only at raw
  split at raw
  · obtain ⟨_,_,update,finish⟩ := run_bind_ok raw
    cases update; cases finish
    exact ⟨_,_,.refl _,rfl,rfl,rfl,nofun⟩
  · obtain ⟨_,mid,cleaned,raw⟩ := run_bind_ok raw
    have edits := MemoryFrame.exitCleanup_edits waits cleaned
    obtain ⟨_,_,update,finish⟩ := run_bind_ok raw
    cases update; cases finish
    exact ⟨_,_,edits,rfl,rfl,rfl,nofun⟩

theorem cleanup_stage {h s} {c last : Context} {tid task work clear out} (held : Held h s c.kernel)
    (waits : GateWaits c.kernel) (sel : c.kernel.current = some tid) (row : c.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .cleanup)
    (ran : (Exit.advance work clear).run c = .ok (out,last)) : Held h s last.kernel := by
  have store := (held.stop.exitWork _ _ row).2 work (by simp [Task.exitWork,phase])
  obtain ⟨mid,next,edit,shape,wait,empty,due⟩ := cleanup waits sel row stage store ran
  have saved := held.stores edit
  have before : mid.task? tid = some task := by simpa only [KernelData.task?,(storeQuiet edit).tasks] using row
  refine ⟨collapse (m := paused s mid) (a := []) (b := []) (es := []) (fs := [])
    ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ExitCleanup ProvableZdr.Gate.Proof.Extra.KernelStop.cleanup_record)
      saved.stop saved.noStart before phase stage (by rw [shape]; rfl) wait empty due),?_⟩
  intro id t ctx addr found
  rw [shape] at found
  change (mid.modifyTask tid _).task? id = some t at found
  rw [Procs.task?_modifyTask] at found
  split at found
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
    exact nofun
  · exact saved.noStart _ _ _ _ found

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
