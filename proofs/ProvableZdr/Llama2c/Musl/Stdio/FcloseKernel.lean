import ProvableZdr.Llama2c.Musl.Stdio.FcloseStart
import ProvableZdr.Llama2c.Musl.Stdio.FcloseRelease
import ProvableZdr.Llama2c.Musl.Stdio.FdopenAlloc

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem taskStore {m m' : KernelData} {tid ws} (t : CallsTaskEntry m tid) (h : KeptBytes m m' ws) : CallsTaskEntry m' tid := by
  obtain ⟨b,rfl⟩ := h.eq; exact t.of_tasks rfl rfl

theorem startTask {c f a tid} (t : CallsTaskEntry c.mem tid) (fchild : Child c f (pushed c) flushPC)
    (achild : Child c a (Fflush.emptyStore f) closePC) : CallsTaskEntry a.mem tid := by
  have ftask : CallsTaskEntry f.mem tid := by rw [fchild.mem]; exact taskStore (taskStore t (Fflush.pushFrame c)) (KeptBytes.store _ _ _)
  rw [achild.mem]; exact taskStore (taskStore (taskStore ftask (Fflush.pushFrame f)) (Fflush.clearFrame _ _)) (KeptBytes.store _ _ _)

theorem closedTask {a o rs tid} (h : Close.Ready a) (out : Close.Post a o rs) (t : CallsTaskEntry a.caller.mem tid) :
    CallsTaskEntry o.store tid ∧ NoArmedTimer o.store := by
  obtain ⟨_,_,before,_,id,args,k,m,_,cur,phase,_,_,_,result,back,_,_,_,_,_,store,_⟩ := out
  have initial : CallsTaskEntry (Close.saved a.caller) tid := taskStore t (Close.spillFrame _)
  have same := Option.some.inj (cur.symm.trans (phase.current.trans initial.current)); subst id
  have alone := initial.alone.phaseChanged phase
  obtain ⟨_,eq⟩ := (Close.spillFrame a.caller).eq
  have nk := phase.noKvm (show NoKvm (Close.saved a.caller) from by rw [eq]; exact ⟨h.kvm.files,h.kvm.vms⟩)
  obtain ⟨current,tasks,_,_⟩ := result.kept nk
  have only := alone.of_tasks tasks
  have dst : CallsTaskEntry m tid := ⟨back.current.trans (current.trans cur),only.phaseChanged back⟩
  have count := result.armedCount nk
  rw [armedCount_eq_zero (phase.noArmedTimer h.noTimer)] at count
  have nt := back.noArmedTimer (noArmedTimer_of_armedCount (Nat.eq_zero_of_le_zero count))
  rw [store]; have frame := KeptBytes.store m (a.caller.rsp-16) (0x40ef27 : Ptr)
  refine ⟨taskStore dst frame,?_⟩
  obtain ⟨_,eq⟩ := frame.eq; change NoArmedTimer (memStore m _ (0x40ef27 : Ptr)); rw [eq]; exact nt

theorem closedRecord {a o rs tid} (out : Close.Post a o rs) (cur : a.caller.mem.current=some tid) :
    ∃ e, rs=[e] ∧ CallRecord.Completed tid 3 (a.fd.signExtend 64) 0 e := by
  obtain ⟨_,_,before,ans,id,_,_,_,log,now_,phase,_,_,_,_,_,_,_,_,_,_,_,witness,_⟩ := out
  obtain ⟨_,mem⟩ := (Close.spillFrame a.caller).eq
  have old : (Close.saved a.caller).current=some tid := by rw [mem]; exact cur
  obtain rfl := Option.some.inj (now_.symm.trans (phase.current.trans old))
  exact ⟨(before,.reply ans),log,witness⟩

theorem releaseFrame {c m p n hd v a} (args : HookArgs .file c (dropped c m p n hd) v a) :
    ∃ ws, KeptBytes m a.mem ws := by
  have pre := (KeptBytes.store m (childSlot c) Hook.unlist.pc).trans
    ((KeptBytes.store (unlistStore c m) (childSlot c) Hook.lock.pc).trans (KeptBytes.store _ (childSlot c-16) (0x408d79 : Ptr)))
  have link := (neighborFrame (locked c m) p 112 n).trans (neighborFrame _ n 104 p)
  obtain ⟨ws,head⟩ : ∃ ws, KeptBytes (locked c m) (removed c m p n hd) ws := by
    unfold removed unlinked; dsimp only; split
    · exact ⟨_,link.trans (KeptBytes.store _ _ _)⟩
    · exact ⟨_,link⟩
  have tail_ := (KeptBytes.store (removed c m p n hd) (childSlot c) Hook.unlock.pc).trans
    ((KeptBytes.store (unlocked c m p n hd) (childSlot c) Hook.getln.pc).trans (KeptBytes.store _ (childSlot c) Hook.file.pc))
  rw [args.store]; exact ⟨_,(pre.trans head).trans tail_⟩

theorem freeTask {c m p n hd v a tid} (t : CallsTaskEntry m tid) (args : HookArgs .file c (dropped c m p n hd) v a) :
    CallsTaskEntry a.mem tid := by
  obtain ⟨_,fr⟩ := releaseFrame args; exact taskStore t fr

theorem afterUnlinkTimer {c m p n hd v a} (nt : NoArmedTimer m) (args : HookArgs .file c (dropped c m p n hd) v a) :
    NoArmedTimer a.mem := by
  obtain ⟨_,fr⟩ := releaseFrame args; obtain ⟨_,eq⟩ := fr.eq; rw [eq]; exact nt

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
