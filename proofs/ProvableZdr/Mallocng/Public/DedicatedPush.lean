import ProvableZdr.Mallocng.Public.DedicatedPending

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint KeptBytes savedControls)
open AllocSlot (CounterState sequenceAddr)

/-- Each dedicated call pushes one guard at the same word below the caller's frame. -/
theorem dedicated_push_frame {c H m v} (hp : HeapPre c c.call.args c.call.mem)
    (caller : CallerMemory c m H) (sp : word v 4=c.call.rsp-72) (pc : BitVec 64) :
    Writable image.code m (word v 4-8) 8 ∧ CallerMemory c (memStore m (word v 4-8) pc) H := by
  let a := word v 4-8
  have loc : a=c.call.rsp-80 := by dsimp [a]; rw [sp,BitVec.sub_sub]; rfl
  have sub : Within (a,8) (scratchBase c,stackScratch) := loc ▸ stack_within hp (by decide) (by decide)
  have ext : Within (a,8) (scratchBase c,stackScratch+8) :=
    ⟨sub.1,Nat.le_trans sub.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  have wr := caller.write.sub sub.1 sub.2
  have kb := KeptBytes.store m a pc
  have same (x : Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have away := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
  have fields := caller.inv.1.layout.apart_fields
    (fun f hf => NumDisjoint.within (same _) sub (away.2.2 f hf))
    (NumDisjoint.within (same _) sub away.1.symm)
    (fun r hr => NumDisjoint.within (same _) ext (caller.stackRegions r hr))
  have inv : HeapInv c.E (memStore m a pc) H := ⟨caller.inv.1,caller.inv.2.1.frame caller.inj kb (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact ⟨wr.1,fields⟩), caller.inv.2.2.of_kept kb⟩
  refine ⟨wr,(caller_stores 72 (by decide) (by decide) hp caller kb ?_ inv rfl rfl rfl).1⟩
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  exact .inl ⟨80,by decide,by change 72+8≤80;decide,loc⟩

abbrev dedicatedMetaPC : BitVec 64 := 0x40783f
def sequenceStore (v : Regs) (m : KernelData) := memStore m sequenceAddr ((word v 2).setWidth 8)
def dedicatedMetaMem (v : Regs) (m : KernelData) :=
  memStore (sequenceStore v m) (word v 4-8) dedicatedMetaPC

structure DedicatedMetaRegs (v u : Regs) : Prop where
  sp : word u 4=word v 4-8
  group : word u 3=word v 3
  bp : word u 5=word v 5
  len : word u 12=word v 12
  lock : word u 14=word v 14
  ctl : savedControls u=savedControls v
  df : u[22]=v[22]

theorem b28_call (v : Regs) (m : KernelData) (s : Frames)
    (counter : Writable image.code m sequenceAddr 1)
    (push : Writable image.code (sequenceStore v m) (word v 4-8) 8) :
    ∃ u, (blk 28 Fn.__libc_malloc_impl.b28 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__malloc_alloc_meta" u (dedicatedMetaMem v m)
        (.call "__libc_malloc_impl" 29 (some ⟨64,dedicatedMetaPC⟩)::s)) ∧ DedicatedMetaRegs v u := by
  have addr : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 119 + 6 +
      (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 12).signExtend 64=sequenceAddr := by decide +kernel
  have pc : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 121=dedicatedMetaPC := by decide +kernel
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b28_eval,addr,ite_eq_left counter]
  erw [ite_eq_left push]
  rw [pc]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem dedicated_meta_push {c v m} (hp : HeapPre c c.call.args c.call.mem)
    (h : PendingState c v m) :
    Writable image.code m sequenceAddr 1 ∧ Writable image.code (sequenceStore v m) (word v 4-8) 8 ∧
      CallerMemory c (dedicatedMetaMem v m) (pendingHeap c (word v 3)) := by
  have start := CounterState.start h.caller.inv h.caller.inj
  have put := start.put (k:=0x390) (by decide) (by decide) ((word v 2).setWidth 8)
  have counter := (start.byte hp.code 0x390 (by decide)).2
  have mid := (caller_stores 72 (by decide) (by decide) hp h.caller put.kept (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
    put.inv rfl rfl rfl).1
  exact ⟨counter,dedicated_push_frame hp mid h.regs.sp dedicatedMetaPC⟩

theorem dedicated_meta_push_at_depth {c v m} (hp : HeapPre c c.call.args c.call.mem)
    (h : PendingState c v m) :
    HeapFrameW c.H (ownWrites c ScratchDepth.dedicatedDepth) c.call.mem (dedicatedMetaMem v m)
      (pendingHeap c (word v 3)) := by
  have start := CounterState.start h.caller.inv h.caller.inj
  have put := start.put (k:=0x390) (by decide) (by decide) ((word v 2).setWidth 8)
  have mid := ScratchDepth.bounded_stores h.frame put.kept h.caller.inj h.caller.sys h.caller.inv
    (ScratchDepth.dedicated_stack hp h.caller.write) (J := pendingHeap c (word v 3)) rfl
    (fun w hw => List.mem_singleton.mp hw ▸ .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
  exact ScratchDepth.dedicated_push dedicatedMetaPC hp mid (h.caller.inj.of_space put.kept.space)
    (h.caller.sys.of_kept put.kept) h.regs.sp (dedicated_meta_push hp h).2.1

end ProvableZdr.Mallocng.Malloc.Public
