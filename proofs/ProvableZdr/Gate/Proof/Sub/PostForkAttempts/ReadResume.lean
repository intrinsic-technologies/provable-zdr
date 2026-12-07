import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadWindow

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- The held open description on a resumed scalar pipe read comes from the parent's
blocked read. Its saved buffer and capacity still match the original syscall. -/
theorem readResume {h s w e c i q args file id reader} (inv : Invariant installed h s w)
    (source : e.before = s) (cs : CallStep h e c i q) (nr : c.nr = 0)
    (retry : e.decision = .resume pid1 args) (atFile : e.callFile c = some file)
    (pipe : file.target = .pipe id) (heldId : callFileId e c = some reader) :
    ∃ entry addr count, ResumedWait e entry (.pipeRead reader addr count) := by
  subst s
  obtain ⟨_,task,entry,wait,found,phase,number,regs,_⟩ := Contracts.Attempt.call_resume retry cs.call
  have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
  have held : task.heldWait = some wait := by simp [Task.heldWait,phase]
  have first : wait.references.head? = some reader := by simpa [callFileId,retry,found,held] using heldId
  have row : e.before.external.openFiles.openFiles.get? reader = some file := by
    simpa [Edge.callFile,retry,found,held,first] using atFile
  have stop := inv.sourceFacts.extra.stop
  have valid := (stop.blocked pid1 task entry wait found phase (.inl rfl)).2.2.2 rfl
  have kind : ∃ addr n, wait = .pipeRead reader addr n := by
    cases wait with
    | pipeRead f addr n =>
      have eq : f = reader := Option.some.inj first
      exact ⟨addr,n,eq ▸ rfl⟩
    | socket sw =>
      cases sw with
      | vsock v =>
        have ok := List.all_eq_true.mp stop.sockets.1 (pid1,task)
          (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
        simp only [held] at ok
        simp only [Std.TreeMap.get?_eq_getElem?] at row
        cases v <;>
          simp only [Wait.references,SocketWait.references,List.head?_cons,Option.some.injEq] at first <;>
          subst first <;> simp [SocketTable.socketWaitValid,SocketTable.waitSocket?,row,pipe] at ok
    | _ => simp_all [Extra.KernelStop.ParentWaitArgs]
  obtain ⟨addr,n,rfl⟩ := kind
  obtain ⟨_,within,buffer⟩ := valid
  obtain ⟨off,_,bound⟩ := within ⟨addr.toNat,n⟩ (by simp)
  refine ⟨entry,addr,n,⟨task,found,phase,held⟩,⟨c,cs.call,cs.tid,number,regs⟩,?_⟩
  exact ⟨number.symm.trans nr,buffer,by dsimp at bound; omega,rfl⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
