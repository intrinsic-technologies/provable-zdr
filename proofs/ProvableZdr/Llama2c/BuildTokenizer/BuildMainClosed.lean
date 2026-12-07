import ProvableZdr.Llama2c.BuildTokenizer.BuildMainClose

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio

/-- The same physical heap witnesses the removed FILE and its surviving
    allocations. The close packet precedes all free replies. -/
structure MainClosed (e : CloseEnv) (d : Call) (tid : Tid) (o : Out) (log : Log) : Prop where
  abi : d.Returns o
  code : word o.values 0=0
  df : o.values[22].get 1=0
  quiet : NoArmedTimer o.store
  history : SafeLog log
  heap : ∃ H, HeapInv e.env o.store H ∧ HeapSys o.store ∧ AllInjective o.store ∧
    StdioInv e.streams (FileHeap.owns H) [] e.phase o.store ∧
    (∀ x∈H.allocs, x.1≠Fclose.fp d) ∧
    (∀ x, x∈e.heap.allocs → x.1≠Fclose.fp d → x∈H.allocs)

private theorem closeNoTimer {a o rs} (h : Close.Ready a) (out : Close.Post a o rs) : NoArmedTimer o.store := by
  obtain ⟨_,_,_,_,_,_,_,m,_,_,phase,_,_,_,result,back,_,_,_,_,_,store,_⟩ := out
  obtain ⟨_,eq⟩ := (Close.spillFrame a.caller).eq
  have nk := phase.noKvm (show NoKvm (Close.saved a.caller) from by rw [eq]; exact ⟨h.kvm.files,h.kvm.vms⟩)
  have count := result.armedCount nk
  rw [armedCount_eq_zero (phase.noArmedTimer h.noTimer)] at count
  have quiet := back.noArmedTimer (noArmedTimer_of_armedCount (Nat.eq_zero_of_le_zero count))
  rw [store]
  obtain ⟨_,same⟩ := (KeptBytes.store m (a.caller.rsp-16) (0x40ef27#64)).eq
  change NoArmedTimer (memStore m _ (0x40ef27#64)); rw [same]; exact quiet

theorem mainFcloseReturnAt {e d tid o rs prior} (room : CloseRoom e d) (current : d.mem.current=some tid)
    (previous : SafeLog prior) (post : (CloseDirection.spec tid).post (e.context d) o rs) :
    MainClosed e d tid o (prior++rs) := by
  obtain ⟨⟨outcome,H,released,view,streams⟩,df⟩ := post
  obtain ⟨mid,records,allocation,w,inner,result,history,closed,hook,heap,store,_,allowed⟩ := released
  have raw : Fclose.Ready (e.context d).toContext := (closeSite (tid:=tid) room current).1.2.2
  obtain ⟨f,cb,flush,stop,_,ret⟩ := closed.calls
  have nt := closeNoTimer (raw.close f cb flush stop) ret
  have after_ : NoArmedTimer o.store := store ▸ Fdopen.quietAfterHeap heap (Fclose.afterUnlinkTimer nt hook)
  have trace : SafeLog rs := by
    rw [history]
    apply safeAppend _ (safeOfAllowed (tid:=tid) (fun r hr a packet c done_ => (allowed r hr a packet c done_).1))
    obtain ⟨e',eq,event⟩ := closed.record
    rw [eq]; apply safeOfAllowed (tid:=tid)
    intro q hq answers packet call actual
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨a,c,req,ran,good,_⟩ := event
    obtain rfl := Decision.reply.inj (req.symm.trans packet)
    exact Option.some.inj (ran.symm.trans actual) ▸ good
  refine ⟨outcome.1,outcome.2.1,df,after_,safeAppend previous trace,H,view.heap,store ▸ heap.sys,
    view.inj,streams,?_,?_⟩
  · rintro ⟨p,n⟩ h; exact ((view.owns p n).mp h).2
  · rintro ⟨p,n⟩ h ne; exact (view.owns p n).mpr ⟨h,ne⟩

theorem mainFcloseReturn {e d tid o rs prior} (room : CloseRoom e d) (task : CallsTaskEntry d.mem tid)
    (previous : SafeLog prior) (post : (CloseDirection.spec tid).post (e.context d) o rs) :
    MainClosed e d tid o (prior++rs) :=
  mainFcloseReturnAt room task.current previous post

end ProvableZdr.Llama2c.BuildTokenizer.Build
