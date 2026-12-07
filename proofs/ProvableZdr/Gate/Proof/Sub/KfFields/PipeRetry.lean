import ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
import ProvableZdr.Gate.Proof.Machine.ChildPipeRetry
import ProvableZdr.Gate.Proof.Machine.Extra.RetryRelease

namespace ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame LinuxUser.Syscalls

private theorem head_of_read {w file} (pipe : ChildFds.PipeReadOf w file) :
    w.references.head? = some file := by
  rcases pipe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- A completed pipe read parks or interrupts the actor. On another block the
release sweep is empty and the open-file and KVM tables are the original ones. -/
private theorem pipe_outcome {k u : KernelData} {tid t entry old file}
    (pipe : ChildFds.PipeReadOf old file) (trace : Resume.RetryTrace k u tid t entry old)
    {new} (found : u.task? tid = some new) :
    (∀ e, new.phase ≠ .syscall e) ∧ (∀ e w, new.phase = .blocked e w →
      u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm) := by
  obtain ⟨chosen, start, ran, rec, released⟩ := trace
  cases rec with
  | exits => exact ((privconst% ProvableZdr.Gate.Proof.Machine.ChildPipeRetry
      ProvableZdr.Gate.Proof.ChildFds.pipe_body_noExit) pipe chosen ran).elim
  | blocked task saved why current pending =>
    obtain ⟨caller,b,en,reason,sel,row,ph,repark,update⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ChildPipeRetry
      ProvableZdr.Gate.Proof.ChildFds.pipe_step_reparked) pipe chosen ran
    rw [start] at sel row update
    cases Option.some.inj (show some tid = some caller from sel)
    have lastRow : (KernelData.setTask (Resume.started k tid t entry) tid
        {b with phase := .blocked en reason}).task? tid = some {b with phase := .blocked en reason} := by
      simp [task?_setTask]
    have clean := Extra.KernelStop.release_of_reblocked (old := old) (wait := reason) (tid := tid)
      (by rcases pipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> trivial)
      (by change (_ : KernelData).task? tid = _; rw [update]; exact lastRow)
      rfl ((head_of_read pipe).trans (head_of_read repark).symm) released
    rw [clean.1] at found ⊢
    change (_ : KernelData).task? tid = some new at found
    rw [show (_ : KernelData).task? tid = some {b with phase := .blocked en reason} from by
      change (_ : KernelData).task? tid = _; rw [update]; exact lastRow] at found
    cases found
    exact ⟨fun _ => nofun, fun _ _ _ => ⟨by change (_ : KernelData).openFiles = _; rw [update]; rfl,
      by change (_ : KernelData).drivers.kvm = _; rw [update]; rfl⟩⟩
  | returns caller cur val current row =>
    obtain ⟨_,releaseOk⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ChildPipeRetry
      ProvableZdr.Gate.Proof.ChildFds.pipe_body_rows) pipe chosen ran
    have sel := LinuxLemmas.ResumeCurrent.returns_current
      (by rcases pipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> trivial) chosen.chosen ran
    rw [current, start] at sel
    cases Option.some.inj (show some tid = some caller from sel.symm)
    have quiet := Resume.releaseMany (run := released) (by
      rcases releaseOk with sockets | fds
      · exact .inl sockets
      · refine .inr (fun fd mem => fds fd ?_)
        rcases pipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact (List.mem_filter.mp mem).1)
    rw [KernelData.task?,quiet.tasks] at found
    change ((_: KernelData).setTask tid (Resume.returnedTask cur entry old val)).task? tid = some new at found
    rw [task?_setTask, ite_eq_left rfl] at found
    cases found
    dsimp only [Resume.returnedTask]
    split <;> exact ⟨fun _ => nofun, fun _ _ => nofun⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
