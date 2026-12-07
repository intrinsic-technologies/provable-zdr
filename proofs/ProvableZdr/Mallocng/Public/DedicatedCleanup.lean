import ProvableZdr.Mallocng.Public.DedicatedOutcome

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word savedControls StepsLe)

abbrev cleanupPC : BitVec 64 := 0x4078d2

theorem dedicated_unlock {c v m J} (s : Frames) (hp : HeapPre c c.call.args c.call.mem)
    (p : PendingReturn c v m J) :
    ∃ w z, StepsLe image 16 (blk 37 Fn.__libc_malloc_impl.b37 v m s) (blk 38 Fn.__libc_malloc_impl.b38 w z s) ∧
      PendingReturn c w z J := by
  let z := memStore m (word v 4-8) cleanupPC
  obtain ⟨wr,caller⟩ := dedicated_push_frame hp p.caller p.rsp cleanupPC
  have pcEq : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 153=cleanupPC := by decide +kernel
  have entered : ∃ u, (blk 37 Fn.__libc_malloc_impl.b37 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__unlock" u z (.call "__libc_malloc_impl" 38 (some ⟨64,cleanupPC⟩)::s)) ∧
      word u 7=word v 14 ∧ word u 4=word v 4-8 ∧ word u 3=word v 3 ∧ word u 5=word v 5 ∧
      word u 12=word v 12 ∧ word u 14=word v 14 ∧ savedControls u=savedControls v ∧ u[22]=v[22] := by
    unfold word at wr
    rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b37_eval]
    simp only [wr,pcEq,↓reduceIte]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,call,arg,sp,bx,bp,len,lock,ctl,df⟩ := entered
  let d : Call := ⟨u,z⟩
  have ret : d.ret=cleanupPC := by
    change memLoad z (word u 4) 64=_; rw [sp]; exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ wr
  have loc : word u 4=c.call.rsp-80 := by rw [sp,p.rsp,BitVec.sub_sub];rfl
  have pre : Free.unlockDF.pre d u z := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,by rw [ret];decide⟩,?_⟩
    · change Readable z (word u 4) 8; rw [loc]
      have sub := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
      exact caller.read.sub sub.1 sub.2
    · change Readable z (word u 7) 4 ∧ memLoad z (word u 7) 32=0
      rw [arg,p.lock]
      exact caller.inv.2.1.fields (⟨mallocLockAddr,4,0⟩ : Field)
        (Ntf.static_mem_fields (List.mem_append_right _ (by simp [globalFields])))
  obtain ⟨o,⟨⟨back,store⟩,flag⟩,resume⟩ := StepsLe.call Free.unlockDF_within func_malloc call pre
  have path := resume (blk 38 Fn.__libc_malloc_impl.b38 o.values o.store s) (by rw [back.1,ret];rfl)
    (by rw [Thread.enter_of_func func_malloc];rfl)
  change o.store=z at store
  rw [store] at path
  obtain ⟨_,rsp,rbx,rbp,rlen,_,rlock,_,rctl⟩ := back
  have group : word o.values 3=word v 3 := rbx.trans bx
  refine ⟨_,z,path.mono ?_,⟨caller,?_,rctl.trans (ctl.trans p.control),?_,rbp.trans (bp.trans p.req),
    rlen.trans (len.trans p.len),rlock.trans (lock.trans p.lock),p.bounded,p.large,p.pages,p.init,group ▸ p.member,group ▸ p.placement,
    ScratchDepth.dedicated_push cleanupPC hp p.frame p.caller.inj p.caller.sys p.rsp wr⟩⟩
  · change max 1 (((Fn.__libc_malloc_impl.ir place___libc_malloc_impl).counts 37).length-0)+(4+1)≤16;decide
  · change word o.values 4=word u 4+8 at rsp;rw [rsp,loc];bv_omega
  · change o.values[22]=u[22] at flag;rw [flag,df,p.df]

inductive Ready38 (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {v m J} (physical : Unmap38 c s rs (blk 38 Fn.__libc_malloc_impl.b38 v m s))
      (state : PendingReturn c v m J) (trace : ∀ r∈rs,SiteReply c.E c.call.mem.current r) :
      Ready38 c s rs (blk 38 Fn.__libc_malloc_impl.b38 v m s)

theorem dedicated_cleanup : PureEdge (ResultAt Ready29 (· = 0) 29 Fn.__libc_malloc_impl.b29) Ready38 32 := by
  rintro c s rs t hp ⟨v,m,rfl,atMeta,zero⟩
  have physical := atMeta.physical
  cases atMeta with
  | @mk before after t d args m o start call ctx pre post trace =>
    obtain ⟨J,am,frame⟩ := post.2.2
    have returned := dedicated_meta_return hp ctx post am frame
    obtain ⟨w,step,_,_,kept⟩ := b29_result o.values o.store s
    rw [ite_eq_left zero] at step
    obtain ⟨u,z,run,state⟩ := dedicated_unlock s hp (returned.kept kept)
    have path := ((StepsLe.blockAt (n:=4) func_malloc step (by decide)).trans run).mono (show 4+16≤32 by decide)
    exact ⟨_,path,.mk (.mk physical path) state trace⟩

end ProvableZdr.Mallocng.Malloc.Public
