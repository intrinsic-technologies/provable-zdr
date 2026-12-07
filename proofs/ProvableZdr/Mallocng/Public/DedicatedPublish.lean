import ProvableZdr.Mallocng.Public.DedicatedPublication
import ProvableZdr.Mallocng.Public.DedicatedFreshReturn

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word StepsLe)
open AllocSlot (consGroup GroupOrigin initContext_apart)

/-- Real success branch from the metadata return to the shared slot-framing tail. -/
theorem dedicated_publish_at_depth : PureEdge (ResultAt Ready29 (· ≠ 0) 29 Fn.__libc_malloc_impl.b29) (FooterAt ScratchDepth.dedicatedDepth) 32 := by
  rintro c s rs t hp ⟨v,m,rfl,atMeta,nz⟩
  cases atMeta with
  | @mk before after t d args m o start call ctx pre post trace =>
    obtain ⟨H,am,frame⟩ := post.2.2
    have ret := dedicated_meta_return hp ctx post am frame
    have fresh := dedicated_fresh_return hp ctx am frame
    obtain ⟨w,step,ax,r15,kept⟩ := b29_result o.values o.store s
    rw [ite_eq_right nz] at step
    have state := ret.kept kept
    have bx : word w 3=word o.values 3 := by
      simp only [seqKept,seqValues,List.cons.injEq,and_true] at kept
      exact congrArg (Value.get 64) kept.1
    let r := pendingRegion c (word o.values 3)
    let g := dedicatedGroup c (word o.values 0) (word o.values 3)
    let X := attachOwner H r g.addr
    have shape := dedicated_shape (addr:=word o.values 0) ret.placement
    have extent : g.extent.2=r.len := shape.extent
    have fit : Within g.extent r.range := ⟨Nat.le_refl _,Nat.le_of_eq (congrArg (r.base.toNat+·) extent)⟩
    obtain ⟨xi,apart⟩ := attach_owner ret.caller.inv ret.member rfl g.addr
    have caller := caller_attach ret.caller ret.member xi
    have reg : {r with kind:=.group g.addr}∈X.regions := List.mem_append_right _ List.mem_cons_self
    have origin : GroupOrigin X g := by
      refine .mapped (shape.pages ▸ Nat.ne_of_gt shape.positive) ret.placement.aligned ⟨.mmap,?_⟩ ?_
      · change (⟨g.group,g.maplen*4096,.mmap,.group g.addr⟩ : Region)∈X.regions
        rw [show g.maplen=dedicatedPages c from shape.pages];exact reg
      · change g.extent.2≤g.maplen*4096
        rw [show g.maplen=dedicatedPages c from shape.pages];exact Nat.le_of_eq extent
    obtain ⟨slot,issued,unused⟩ := am.rel.fresh nz
    have bytes (a) (ha : InRange g.extent a.toNat) := fresh r List.mem_cons_self a ⟨Nat.le_trans fit.1 ha.1,Nat.lt_of_lt_of_le ha.2 fit.2⟩
    obtain ⟨final,transfer⟩ := publication_memory_at_depth hp caller origin (apart g fit) shape ⟨rfl,rfl,rfl,rfl,rfl⟩ slot issued unused (am.zero nz) bytes
    have area := (origin.backing xi.1).initArea xi.1.layout xi.2.1 slot hp.code
    have counter := (initContext_apart xi.1.layout 0 (by decide) (Or.inr rfl)).1
    obtain ⟨u,last,sp,rq,lo,idx,lock,addr,ctl,df⟩ := b30_publish w o.store s g area
      ⟨xi.2.1.ctxRW.1.sub counter.1 counter.2,hp.code ▸ xi.2.1.ctxRW.2.sub counter.1 counter.2⟩
      ax r15 bx state.req state.bounded rfl
    have rsp := sp.trans state.rsp
    have sub : Within (word u 4-8,8) (scratchBase c,stackScratch) := by
      rw [rsp,BitVec.sub_sub];exact stack_within (i:=80) hp (by decide) (by decide)
    have pages : (consGroup X g).dataPages=H.dataPages := attachOwner_pages ret.member rfl g.addr
    have budget : ReturnBudget c (consGroup X g) :=
      ⟨pages ▸ ret.pages,fun zero => False.elim ((by decide : (1 : BitVec 32) ≠ 0) (ret.init.symm.trans zero))⟩
    have piece : PieceCharge c (consGroup X g) := by
      intro small;have large := ret.large;unfold mmapThreshold at large;omega
    have selected : Selected c u (publishMem o.store g) (consGroup X g) g 0 :=
      ⟨⟨final.toMemoryState,rsp,ctl.trans state.control,df ▸ state.df,budget⟩,piece,List.mem_cons_self,
        .dedicated shape.cls shape.last shape.pages,Nat.zero_le _,by change (0 : BitVec 32).getLsbD 0=false;decide,by change (0 : BitVec 32).getLsbD 0=false;decide,shape.fits,?_,
        lock.trans state.lock,idx,rq.trans state.req,addr,by rw [lo];rfl,final.stackRegions,
        final.tlsRegions,final.read.sub sub.1 sub.2,final.write.sub sub.1 sub.2⟩
    case refine_1 =>
      intro t ht eq _
      obtain ⟨p,member,owner,_⟩ := ret.caller.inv.1.slotOk t ht
      exact unused (List.mem_append_left _ (List.mem_map.mpr ⟨p,member,owner.trans eq.symm⟩))
    exact ⟨_,((StepsLe.blockAt (n:=4) func_malloc step (by decide)).trans
      (StepsLe.blockAt (n:=28) func_malloc last (by decide))).mono (by decide),.selected selected (transfer (attach_frame ret.frame)) trace⟩

theorem dedicated_publish : PureEdge (ResultAt Ready29 (· ≠ 0) 29 Fn.__libc_malloc_impl.b29) Footer 32 :=
  ScratchDepth.pure_footer_forget dedicated_publish_at_depth

end ProvableZdr.Mallocng.Malloc.Public
