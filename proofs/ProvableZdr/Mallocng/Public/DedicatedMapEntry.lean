import ProvableZdr.Mallocng.Public.Dedicated
import ProvableZdr.Mallocng.Free.UnmapEntry
import ProvableZdr.Llama2c.Img.Evals197

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint KeptBytes savedControls)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot (groupMmapArgs saved spills)

abbrev mapPC : BitVec 64 := 0x40780b

def dedicatedMapMem (v : Regs) (m : KernelData) := memStore m (word v 4-8) mapPC

structure DedicatedMapRegs (v u : Regs) : Prop where
  args : mmapArgs u = groupMmapArgs (word v 7 + 20)
  sp : word u 4 = word v 4-8
  len : word u 12 = word v 7 + 20
  bp : word u 5 = word v 5
  ctl : savedControls u = savedControls v
  df : u[22] = v[22]

theorem b24_call (v : Regs) (m : KernelData) (s : Frames)
    (wr : Writable image.code m (word v 4-8) 8) :
    ∃ u, (blk 24 Fn.__libc_malloc_impl.b24 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__mmap" u (dedicatedMapMem v m)
        (.call "__libc_malloc_impl" 25 (some ⟨64,mapPC⟩)::s)) ∧ DedicatedMapRegs v u := by
  have pc : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 108=mapPC := by decide +kernel
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b24_eval]
  simp only [word] at wr
  erw [ite_eq_left wr]
  rw [pc]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- Both public mmap and munmap enter with the pushed word 80 bytes below the
malloc caller's RSP. Their wrapper scratch comprises the next 64 bytes. -/
theorem dedicated_wrapper_entry {c : HeapCall} {u m} (hp : HeapPre c c.call.args c.call.mem)
    (sys : HeapSys m) (inj : ProvableZdr.Llama2c.AllInjective m) (err : ErrnoOk c.E m c.tp)
    (sp : word u 4 = c.call.rsp-80) (fs : word u 53=c.tp)
    (tag : (memLoad m (word u 4) 64).toNat < Memory.userLimit)
    (read : Readable m (scratchBase c) stackScratch)
    (write : Writable c.E.code m (scratchBase c) stackScratch) :
    Musl.WrapperEntry image.code u m mmapDepth := by
  have frame : Musl.wrapperFrame u mmapDepth=(c.call.rsp-144,64) := by
    refine Prod.ext ?_ rfl
    change word u 4-64=_
    rw [sp,BitVec.sub_sub]; rfl
  have sub := stack_within (i:=144) (n:=72) hp (by decide) (by decide)
  have ext : Within (c.call.rsp-144,72) (scratchBase c,stackScratch+8) :=
    ⟨sub.1,Nat.le_trans sub.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  have same (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have slot := Free.slot_at err fs
  have tp := err.1.1
  have low := Nat.le_trans sub.2 read.1
  refine ⟨sys.ready, AM.code_low, ?_, tag, ?_, fun x y _ _ ne cell => inj x y trivial trivial ne cell,
    ?_, ?_, ?_, ?_, ?_⟩
  · change Readable m (word u 4) 8
    rw [sp]; have span := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
    exact read.sub span.1 span.2
  · rw [frame,←hp.code]
    have span := stack_within (i:=144) (n:=64) hp (by decide) (by decide)
    exact ⟨write.sub span.1 span.2,read.sub span.1 span.2⟩
  · change Readable m (word u 53) 8; rw [fs]; exact err.1
  · change Apart m (word u 53) 8 _ _; rw [fs,frame]
    exact inj.apart tp low (NumDisjoint.within (same _) ext hp.tlsApart.1)
  · rw [slot,←hp.code]; exact err.2.2.2
  · rw [slot,frame]; exact inj.apart err.2.2.1.1 low (NumDisjoint.within (same _) ext hp.tlsApart.2)
  · change Apart m (word u 53) 8 (Musl.errnoSlotOf u _) 4
    rw [fs,slot]; apply inj.apart tp err.2.2.1.1
    left; change c.tp.toNat+8 ≤ (c.tp+BitVec.ofNat 64 52).toNat
    rw [toNat_add_small (by unfold Memory.userLimit at tp; omega)]; omega

/-- Execute public block 24 and admit the actual anonymous read-write call.
Its length is RDI+20 and both early refusal and real mmap replies return to 25. -/
theorem dedicated_map_site : CallSite Dedicated Map25 "__mmap" heapMmapSpec 16 := by
  intro c s rs t hp h tid task
  cases h with
  | @entry v large bounded arg regs =>
    have start := Dedicated.entry (s:=s) large bounded arg regs
    have pos : word v 4-8=c.call.rsp-80 := by rw [regs.sp,BitVec.sub_sub]; rfl
    have span := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
    have saves := ProvableZdr.Llama2c.StackWords.save_kept c.call (spills c.call) c.call.mem
    have push : Writable image.code (saved c.call) (word v 4-8) 8 := by
      rw [pos,←hp.code]; exact saves.writable (hp.stack.2.2.sub span.1 span.2)
    obtain ⟨u,call,entry⟩ := b24_call v (saved c.call) s push
    let z := dedicatedMapMem v (saved c.call)
    let d : Call := ⟨u,z⟩
    have all := saves.trans (KeptBytes.store (saved c.call) (word v 4-8) mapPC)
    have sys : HeapSys z := hp.sys.of_kept all
    have err := hp.errno.of_kept all hp.inj (by
      intro w hw
      have sub : Within w (scratchBase c,stackScratch) := by
        rcases List.mem_append.mp hw with old | last
        · exact saved_sites hp old
        · obtain rfl := List.mem_singleton.mp last; exact pos ▸ span
      exact ⟨Nat.le_trans sub.2 hp.stack.2.1.1,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
        (show Within w (scratchBase c,stackScratch+8) from
          ⟨sub.1,Nat.le_trans sub.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩) hp.tlsApart.1⟩)
    have tag : memLoad z (word u 4) 64 = mapPC := by
      change memLoad (memStore (saved c.call) (word v 4-8) mapPC) (word u 4) 64 = mapPC
      rw [entry.sp,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ push]
    have fs := (congrArg Prod.fst (entry.ctl.trans regs.ctl)).trans hp.fs
    have ready := dedicated_wrapper_entry hp sys (hp.inj.of_space all.space) err (entry.sp.trans pos) fs
      (by rw [tag]; decide) (all.readable hp.stack.2.1) (all.writable hp.stack.2.2)
    obtain ⟨sp,found,valid⟩ := sys.space
    have nonfixed : (mmapArgs u).flags ≠ 0x32 := by
      rw [entry.args]; exact (by decide : (0x22 : BitVec 64) ≠ 0x32)
    have pre : MmapPre d u z := ⟨⟨rfl,rfl⟩,ready,⟨sp,found⟩,fun _ eq => Option.some.inj (eq.symm.trans found) ▸ valid,
      sys.allocated.mapped,Or.inl (congrArg _ entry.args),by
        have off : word u 9=0 := congrArg LinuxUser.Syscalls.Memory.Mmap.Arguments.offset entry.args
        rw [off]; decide, fun fixed => (nonfixed fixed).elim, fun fixed => (nonfixed fixed).elim⟩
    obtain ⟨back,eq⟩ := all.eq
    change z = {c.call.mem with backing := back} at eq
    have current : CallsTaskEntry z tid := task.of_tasks (by rw [eq]) (by rw [eq])
    refine ⟨d,u,z,25,some ⟨64,mapPC⟩,_,func_malloc,
      (by change max 1 (((Fn.__libc_malloc_impl.ir place___libc_malloc_impl).counts 24).length-0)≤16; decide),
      call,Nat.zero_le _,pre,current,?_,fun _ _ impossible => impossible⟩
    intro o zs post
    have original : mmapSpec.post d o zs := post.1.1
    have ret : d.Returns o := by
      rcases original with ⟨_,_,_,_,_,_,_,_,_,_,r,_⟩|⟨_,_,r,_⟩ <;> exact r
    have guard := ret.1
    change o.tag=some ⟨64,memLoad z (word u 4) 64⟩ at guard
    rw [tag] at guard
    have trace := (HeapMmapSite.rwPrivate entry.args).siteReplies (E := c.E) (c:=d) (mmapFloor_of_private (by rw [entry.args])) original
    have cur : d.mem.current=c.call.mem.current := current.current.trans task.current.symm
    rw [cur] at trace
    refine ⟨_,ret_call_next image "__libc_malloc_impl" 25 _ s o _ (Fn.__libc_malloc_impl.b25 place___libc_malloc_impl)
      (by rw [guard]; simp [Frame.accepts]) func_malloc rfl, ?_⟩
    exact ReturnedTo.mk start call (show mapContext c d u z from rfl) pre post (by simpa using trace)

end ProvableZdr.Mallocng.Malloc.Public
