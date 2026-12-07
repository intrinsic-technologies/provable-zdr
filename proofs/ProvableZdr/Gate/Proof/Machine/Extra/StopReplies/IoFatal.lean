import ProvableZdr.Gate.Proof.Machine.Extra.ReleaseResources
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeEdits
import ProvableZdr.Gate.Proof.Machine.Extra.GroupExitStep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem map_fixed {α β : Type} {cmp : α → α → Ordering}
    (t : Std.TreeMap α β cmp) (f : α → β → β) (keep : ∀ p ∈ t.toList, f p.1 p.2 = p.2) :
    t.map f = t := by
  letI : Ord α := ⟨cmp⟩
  let tree := t.inner.inner
  have fix (x : Std.DTreeMap.Internal.Impl α (fun _ => β))
      (h : ∀ p ∈ x.toListModel, f p.1 p.2 = p.2) : x.map f = x := by
    induction x with
    | leaf => rfl
    | inner sz k v l r left right =>
      change Std.DTreeMap.Internal.Impl.inner sz k (f k v) (l.map f) (r.map f) = _
      rw [h ⟨k,v⟩ (by simp),left (fun p hp => h p (by simp [hp])),right (fun p hp => h p (by simp [hp]))]
  have id : tree.map f = tree := fix tree (by
    intro p mem
    apply keep (p.1,p.2)
    change (p.1,p.2) ∈ Std.DTreeMap.Internal.Impl.Const.toList tree
    rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map]
    exact List.mem_map.mpr ⟨p,mem,rfl⟩)
  obtain ⟨⟨tr,wf⟩⟩ := t
  change tr.map f = tr at id
  simpa only [Std.TreeMap.map,Std.DTreeMap.map,Std.TreeMap.mk.injEq,Std.DTreeMap.mk.injEq] using id

/-- With no epoll descriptions, publishing pipe readiness leaves the description tree intact. -/
theorem epoll_fixed {k : KernelData} (usable : usableFiles k) (f : Epoll.State → Epoll.State) :
    k.openFiles.mapEpolls f = k.openFiles := by
  unfold OpenFileTable.mapEpolls
  congr 1
  apply map_fixed
  rintro ⟨id,file⟩ mem
  have safe := usable id file (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem)
  cases tag : file.target <;> simp [tag,OpenTarget.testEpoll] at safe ⊢

/-- A fatal signal at a reachable handler stages one group while PID 1 remains present. -/
theorem staged_fatal {c last : Context} {pid status out} (ready : Files.DeliveryReady c.kernel)
    (ran : (Exit.fatal pid status).run c = .ok (out,last)) :
    ∃ proc, out = .exits ∧ last.kernel = VM.startGroupExitMembers c.kernel pid proc status (c.kernel.threadsInOrder pid) := by
  by_cases init : pid = .namespaceInit
  · rw [init] at ran
    unfold Exit.fatal at ran
    simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,ready.root] at ran
    contradiction
  have allowed : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,init]
  cases found : c.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,allowed,liftRequire,
      StateT.run_pure,Files.commit_group_eq,found] at ran
    contradiction
  | some p =>
    obtain ⟨t,row,group⟩ := Option.map_eq_some_iff.mp ready.init
    have peer := ChildKept.fewer_threads row (fun eq => init (eq.symm.trans group))
    rw [fatal_run_with_peer _ found (Nat.ne_of_lt peer) allowed] at ran
    cases ran
    exact ⟨p,rfl,rfl⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
