import ProvableZdr.Mallocng.Public.DedicatedCleanup

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word savedControls StepsLe NumDisjoint)
open ProvableZdr.Llama2c.Musl.Mman ProvableZdr.Llama2c.Musl.Mman.Unmap

abbrev dedicatedUnmapPC : BitVec 64 := 0x4078dd

structure UnmapRegs (v u : Regs) : Prop where
  ptr : word u 7=word v 3
  len : word u 6=word v 12
  sp : word u 4=word v 4-8
  ctl : savedControls u=savedControls v
  df : u[22]=v[22]

def pendingUnmapContext (c : HeapCall) (d : Call) (u : Regs) (m : KernelData) : Prop :=
  d=⟨u,m⟩ ∧ ∃ v J, PendingReturn c v m J ∧ UnmapRegs v u

abbrev Ready39 := ReturnedTo Ready38 "__munmap" munmapDFSpec pendingUnmapContext
  39 Fn.__libc_malloc_impl.b39 dedicatedUnmapPC

theorem b38_call (v : Regs) (m : KernelData) (s : Frames) (wr : Writable image.code m (word v 4-8) 8) :
    ∃ u, (blk 38 Fn.__libc_malloc_impl.b38 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__munmap" u (memStore m (word v 4-8) dedicatedUnmapPC)
        (.call "__libc_malloc_impl" 39 (some ⟨64,dedicatedUnmapPC⟩)::s)) ∧ UnmapRegs v u := by
  have pc : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 156=dedicatedUnmapPC := by decide +kernel
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b38_eval]
  unfold word at wr
  simp only [pc,wr,↓reduceIte]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem dedicated_unmap_site : CallSite Ready38 Ready39 "__munmap" munmapDFSpec 8 := by
  intro c s rs t hp start tid task
  cases start with
  | @mk v m J physical h trace =>
    have start := Ready38.mk physical h trace
    obtain ⟨wr,caller⟩ := dedicated_push_frame hp h.caller h.rsp dedicatedUnmapPC
    obtain ⟨u,call,regs⟩ := b38_call v m s wr
    let z := memStore m (word v 4-8) dedicatedUnmapPC
    let d : Call := ⟨u,z⟩
    let r := pendingRegion c (word v 3)
    have tight := ScratchDepth.dedicated_push dedicatedUnmapPC hp h.frame h.caller.inj h.caller.sys h.rsp wr
    have state : PendingReturn c v z J := {h with caller:=caller, frame:=tight}
    have sp : word u 4=c.call.rsp-80 := by rw [regs.sp,h.rsp,BitVec.sub_sub];rfl
    have fs : word u 53=c.tp := (congrArg Prod.fst (regs.ctl.trans h.control)).trans hp.fs
    have ret : d.ret=dedicatedUnmapPC := by
      change memLoad z (word u 4) 64=_;rw [regs.sp];exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ wr
    have entry := dedicated_wrapper_entry hp caller.sys caller.inj caller.errno sp fs
      (show d.ret.toNat<Memory.userLimit by rw [ret];decide) caller.read (hp.code ▸ caller.write)
    have slot := Free.slot_at caller.errno fs
    obtain ⟨space,present,valid⟩ := caller.sys.space
    have untagged : LinuxUser.Syscalls.Memory.Munmap.validOnlyUntagged (munmapArgs u) = false := by
      apply Free.untagged_of_low; show (word u 7).toNat < _; rw [regs.ptr]
      have := h.placement.ceiling; unfold AddressSpace.userAddressLimit BackingStore.pageSize at this; omega
    have pre : MunmapPre d u z := by
      refine ⟨⟨rfl,rfl⟩,entry,⟨space,present⟩,fun _ eq => Option.some.inj (eq.symm.trans present) ▸ valid,?_,untagged⟩
      intro x kept
      unfold UKeeps; rw [regs.ptr,regs.len,h.len,dedicated_length_pages h.bounded]
      apply Classical.byContradiction
      intro changed
      have hit : Free.InRegion r x := (h.placement.inside x).mp changed
      rcases kept with ⟨b,hb,rfl⟩|stack|tls|errno
      · exact caller.inv.1.regionsCode r h.member b (hp.code ▸ hb) hit
      · have loc : word u 4-BitVec.ofNat 64 mmapDepth=c.call.rsp-144 := by rw [sp,BitVec.sub_sub];rfl
        have span := stack_within (i:=144) (n:=72) hp (by decide) (by decide)
        have lower : (c.call.rsp-144).toNat=c.call.rsp.toNat-144 := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 144≤stackScratch) hp.stack.1)
        have top : (c.call.rsp-80).toNat=c.call.rsp.toNat-80 := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 80≤stackScratch) hp.stack.1)
        rw [loc,sp,lower,top] at stack
        apply Free.off_of_apart (caller.stackRegions r h.member) _ hit
        have lo := span.1; have hi := span.2
        change (scratchBase c).toNat≤(c.call.rsp-144).toNat at lo
        change (c.call.rsp-144).toNat+72≤(scratchBase c).toNat+stackScratch at hi
        rw [lower] at lo hi
        have deep := hp.stack.1; unfold stackScratch at deep
        change (scratchBase c).toNat≤x ∧ x<(scratchBase c).toNat+(stackScratch+8)
        omega
      · rw [fs] at tls;exact Free.off_of_apart (caller.tlsRegions r h.member).symm tls hit
      · rw [slot] at errno;exact Free.off_of_apart (caller.errnoRegions r h.member).symm errno hit
    have foreign : ∀ w ∈ c.E.foreign, ∀ x, w.1.toNat ≤ x → x < w.1.toNat + w.2 → UKeeps u x := by
      intro w hw x lo hi
      unfold UKeeps
      rw [regs.ptr,regs.len,h.len,dedicated_length_pages h.bounded]
      apply Classical.byContradiction
      intro inside
      exact Free.off_of_apart (caller.inv.1.regionsForeign r h.member w hw) ⟨lo,hi⟩
        ((h.placement.inside x).mp inside)
    have current := caller.frame.kernel.current
    have entering : CallsTaskEntry z tid := ⟨current.trans task.current,caller.frame.kernel.taskAlone task.alone⟩
    refine ⟨d,u,z,39,some ⟨64,dedicatedUnmapPC⟩,_,func_malloc,
      (by change max 1 (((Fn.__libc_malloc_impl.ir place___libc_malloc_impl).counts 38).length-0)≤8;decide),
      call,Nat.zero_le _,pre,entering,?_,by simp [munmapDFSpec,munmapSpec]⟩
    intro o zs post
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,back,_⟩ := post.1
    have tag := back.1;rw [ret] at tag
    refine ⟨_,ret_call_next image "__libc_malloc_impl" 39 _ s o _ (Fn.__libc_malloc_impl.b39 place___libc_malloc_impl)
      (by rw [tag];rfl) func_malloc rfl,ReturnedTo.mk start call
        (show pendingUnmapContext c d u z from ⟨rfl,v,J,state,regs⟩) pre post ?_⟩
    intro a ha;rcases List.mem_append.mp ha with before|after
    · exact trace a before
    · rw [←current]; exact munmap_siteReplies (c := d) foreign post.1 a after

end ProvableZdr.Mallocng.Malloc.Public
