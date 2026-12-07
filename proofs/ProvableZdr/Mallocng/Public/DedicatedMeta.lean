import ProvableZdr.Mallocng.Public.DedicatedPush

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Range NumDisjoint)

/-- The first metadata call needs the startup vector at the actual pushed state. -/
def DedicatedAuxv : Prop := ∀ {c s rs v m}, HeapPre c c.call.args c.call.mem →
  Ready28 c s rs (blk 28 Fn.__libc_malloc_impl.b28 v m s) → c.H.ctx.initDone=0 →
  AuxvIn (c.call.rsp-336,amDepth+8) (dedicatedMetaMem v m)

def pendingMetaContext (c d : HeapCall) (args : Regs) (m : KernelData) : Prop :=
  dedicatedMetaContext c d args m ∧ ∃ v z, PendingState c v z ∧ DedicatedMetaRegs v args ∧
    m=dedicatedMetaMem v z ∧ CallerMemory c m d.H

abbrev Ready29 := ReturnedTo Ready28 "__malloc_alloc_meta" metaCallerSpec pendingMetaContext
  29 Fn.__libc_malloc_impl.b29 dedicatedMetaPC

theorem Ready29.physical {c s rs t} (h : Ready29 c s rs t) : Meta29 c s rs t := by
  cases h with
  | mk start call ctx pre post trace =>
    cases start with
    | mk atCall _ _ => exact ReturnedTo.mk atCall call ctx.1 pre post trace

theorem dedicated_meta_site (auxv : DedicatedAuxv)
    (room : ∀ c, HeapPre c c.call.args c.call.mem → DedicatedRoomAt c) :
    CallSite Ready28 Ready29 "__malloc_alloc_meta" metaCallerSpec 8 := by
  intro c s rs t hp start tid task
  cases start with
  | @mk v m atCall h trace =>
    have start := Ready28.mk atCall h trace
    obtain ⟨wr,push,access⟩ := dedicated_meta_push hp h
    obtain ⟨u,call,regs⟩ := b28_call v m s wr push
    let z := dedicatedMetaMem v m
    let d : HeapCall := {c with call:=⟨u,z⟩, H:=pendingHeap c (word v 3), keep:=metaKeep c}
    have sp : d.call.rsp=c.call.rsp-80 := by
      change word u 4=_; rw [regs.sp,h.regs.sp,BitVec.sub_sub]; rfl
    have bot : amScratchBase d=c.call.rsp-336 := by unfold amScratchBase; rw [sp,BitVec.sub_sub]; rfl
    have sub (n : Nat) (le : n≤336) : Within (amScratchBase d,n) (scratchBase c,stackScratch) := by
      rw [bot]; exact stack_within hp le (by decide)
    have same (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
    have sub264 := sub (amDepth+8) (by decide)
    have ext : Within (amScratchBase d,amDepth+8) (scratchBase c,stackScratch+8) :=
      ⟨sub264.1,Nat.le_trans sub264.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
    have ret : d.call.ret=dedicatedMetaPC := by
      change memLoad (dedicatedMetaMem v m) (word u 4) 64=_
      rw [regs.sp,dedicatedMetaMem,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ push]
    have fs := (congrArg Prod.fst (regs.ctl.trans h.regs.ctl)).trans hp.fs
    have dir : u[22].get 1=0 := by rw [regs.df,h.regs.df,hp.df]
    have context : dedicatedMetaContext c d u z :=
      ⟨⟨rfl,rfl,rfl,rfl,access.toMemoryState⟩,by change pendingHeap c _=pendingHeap c _;rw [regs.group]⟩
    have localPre : MetaPre d u z := by
      refine ⟨⟨rfl,rfl⟩,⟨?_,by rw [ret];decide⟩,access.inj,access.inv,access.errno,
        fs,hp.code,dir,access.sys,?_,⟨?_,?_,?_⟩,?_,?_⟩
      · rw [sp]; have span := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
        exact access.read.sub span.1 span.2
      · intro first; rw [bot]; exact auxv hp start first
      · have top : (c.call.rsp-80).toNat=c.call.rsp.toNat-80 := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 80≤stackScratch) hp.stack.1)
        rw [sp,top]
        have deep := hp.stack.1; unfold stackScratch at deep; unfold amDepth; omega
      · exact access.read.sub (sub amDepth (by decide)).1 (sub amDepth (by decide)).2
      · exact hp.code ▸ access.write.sub (sub amDepth (by decide)).1 (sub amDepth (by decide)).2
      · intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl
        · have sep := hp.scratchApart (c.tp,8) (.head _)
          exact ⟨sep.1,fun r hr => (access.tlsRegions r hr).symm,sep.2.2⟩
        · have sep := hp.scratchApart (errnoAddr c.tp,4) (by simp [scratch])
          exact ⟨sep.1,fun r hr => (access.errnoRegions r hr).symm,sep.2.2⟩
        · have sep := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
          exact ⟨NumDisjoint.within sub264 (same _) sep.1,
            fun r hr => NumDisjoint.within (same _) ext (access.stackRegions r hr),
            fun f hf => NumDisjoint.within (same _) sub264 (sep.2.2 f hf)⟩
      · exact ⟨NumDisjoint.within (same _) ext hp.tlsApart.1,NumDisjoint.within (same _) ext hp.tlsApart.2⟩
    have pre := localPre.withRoom (room c hp atCall context call)
    have current := access.frame.kernel.current
    have task' : CallsTaskEntry z tid := ⟨current.trans task.current,access.frame.kernel.taskAlone task.alone⟩
    refine ⟨d,u,z,29,some ⟨64,dedicatedMetaPC⟩,_,func_malloc,
      (by change max 1 (((Fn.__libc_malloc_impl.ir place___libc_malloc_impl).counts 28).length-0)≤8;decide),
      call,Nat.zero_le _,pre,task',?_,by simp [metaCallerSpec,amSiteSpec,amSpec]⟩
    intro o zs post
    obtain ⟨reps,J,am⟩ := metaCaller_sitePost post
    have tag := am.returns.1
    rw [ret] at tag
    refine ⟨_,ret_call_next image "__libc_malloc_impl" 29 _ s o _ (Fn.__libc_malloc_impl.b29 place___libc_malloc_impl)
      (by rw [tag];rfl) func_malloc rfl,ReturnedTo.mk start call
        (show pendingMetaContext c d u z from ⟨context,v,m,h,regs,rfl,access⟩) pre post ?_⟩
    intro r hr; rcases List.mem_append.mp hr with before|after
    · exact trace _ before
    · rw [←current];exact reps _ after

end ProvableZdr.Mallocng.Malloc.Public
