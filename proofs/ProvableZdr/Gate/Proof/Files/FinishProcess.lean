import ProvableZdr.Gate.Proof.Files.Notify

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

/-- Parent disposition can auto-reap the zombie before it becomes waitable. -/
theorem prepare_parent_frame {k u : KernelData} {pid queue}
    (prepared : k.prepareParentNotification pid = .ok (u,queue)) : CopyFrame k u := by
  unfold KernelData.prepareParentNotification at prepared
  dsimp only [pure,bind,Except.bind] at prepared
  repeat' first
    | contradiction
    | (cases prepared; exact ⟨rfl,rfl,fun h => ⟨h.tree,h.cwd,h.opened,h.spaces,h.execs⟩⟩)
    | split at prepared

/-- Final process notification, including the optional immediate reap, keeps
the filesystem, socket table and bounds on allocator references. -/
theorem finish_process_frame {k u : KernelData} {pid status notify events}
    (finished : k.finishProcess pid status notify = .ok (u,events)) : CopyFrame k u := by
  unfold KernelData.finishProcess at finished
  dsimp only [pure,bind,Except.bind] at finished
  split at finished <;> try contradiction
  rename_i result run
  obtain ⟨v,queue⟩ := result
  have prepared := prepare_parent_frame run
  have update : CopyFrame k (k.modifyProcess pid fun p =>
      {p with groupExit := some status, leaderExitStatus := some notify}) :=
    ⟨rfl,rfl,fun h => ⟨h.tree,h.cwd,h.opened,h.spaces,h.execs⟩⟩
  cases queue <;> cases finished
  · exact update.trans prepared
  · exact (update.trans prepared).trans
      ⟨rfl,rfl,fun h => ⟨h.tree,h.cwd,h.opened,h.spaces,h.execs⟩⟩

end ProvableZdr.Gate.Proof.Files
