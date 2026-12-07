import ProvableZdr.Llama2c.Musl.Stdio.FopenInvLayout

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- On an open error there is no allocation. On success the heap and FILE
pointer come from the returned child. A null allocation has one final close. -/
inductive HeapAt (a : Context) (tid : Tid) (o : Out) : List Event → Mallocng.HeapState → Prop where
  | denied {e raw m} : Reply a tid e raw m → Musl.ErrorResult raw → word o.values 0=0 → HeapAt a tid o [e] a.H
  | opened {e m v inner mid rs H} : Reply a tid e (fd a.token) m → Saved a.caller v →
      Child a.caller inner (spilled v m) a.token → Fdopen.Outcome (a.wrap inner) mid tid rs → Fdopen.EndAt (a.wrap inner) mid H →
      word mid.values 0≠0 → word o.values 0=word mid.values 0 → o.store=mid.store → HeapAt a tid o (e::rs) H
  | failed {e m v inner mid rs cleanup H} : Reply a tid e (fd a.token) m → Saved a.caller v →
      Child a.caller inner (spilled v m) a.token → Fdopen.Outcome (a.wrap inner) mid tid rs → Fdopen.EndAt (a.wrap inner) mid H →
      word mid.values 0=0 → Closed a tid cleanup mid.store o.store → word o.values 0=0 → HeapAt a tid o (e::rs++[cleanup]) H

private theorem noKvmOnNull {a o H} (h : Fdopen.EndAt a o H) (null : word o.values 0=0) : NoKvm o.store := by
  obtain ⟨v,m,A,_,fail|new⟩ := h
  · rw [fail.2.2]; exact A.heap.sys.ready.kvm
  · exact (new.file.rep.nonnull null).elim

theorem Result.preserve {a fs s phase o rs tid} {prior : Before a fs} (out : Result a tid o rs)
    (g : Persistent prior) (target : a.kind.target s.pty s.ckpt s.tok=.file a.inode)
    (inv : StdioInv s (FileHeap.owns a.H) fs phase a.caller.mem) :
    ∃ H', HeapAt a tid o rs H' ∧ StdioInv s (FileHeap.owns H') (filesAfter a o fs) phase o.store := by
  have enter := inv.afterStack (save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem) g.entry
  have childInv {e m v inner mid innerRs} (reply : Reply a tid e (fd a.token) m) (saved : Saved a.caller v)
      (child : Child a.caller inner (spilled v m) a.token) (done_ : Fdopen.Outcome (a.wrap inner) mid tid innerRs) :
      ∃ H, Fdopen.EndAt (a.wrap inner) mid H ∧ StdioInv s (FileHeap.owns H) (Fdopen.newFiles (a.wrap inner) mid fs) phase mid.store := by
    have atFn := (reply.preserve enter).afterStack child.frame (g.stack _ _ _ _ _ reply saved child)
    exact done_.preserve (fun _ _ => ⟨_,g.heap⟩) g.codeEq (regular a) (g.objects _ _ _ _ _ reply saved child) target atFn
  cases out with
  | denied reply err ax saved null frame errno _ =>
    refine ⟨_,.denied reply err null,?_⟩
    simp only [filesAfter,Fdopen.newFiles,null,ite_true]
    exact (reply.preserve enter).afterStack frame (g.denied _ _ _ _ _ reply err saved ax)
  | opened reply saved child done_ nz result store _ =>
    obtain ⟨H,actual,state⟩ := childInv reply saved child done_
    refine ⟨H,.opened reply saved child done_ actual nz result store,?_⟩
    simpa only [filesAfter,Fdopen.newFiles,result,store] using state
  | failed reply saved child done_ null cleanup zero _ =>
    obtain ⟨H,actual,state⟩ := childInv reply saved child done_
    refine ⟨H,.failed reply saved child done_ actual null cleanup zero,?_⟩
    simp only [Fdopen.newFiles,null,ite_true] at state
    simp only [filesAfter,Fdopen.newFiles,zero,ite_true]
    exact cleanup.preserve prior done_.2.2.1 (noKvmOnNull actual null) state

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
