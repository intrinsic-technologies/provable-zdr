import ProvableZdr.Mallocng.Public.DedicatedMapEntry
import ProvableZdr.Mallocng.Public.MapFrame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot (groupMmapArgs saved spills)

private theorem mmap_inputs {a b : Regs} {m z : KernelData} {s : Frames}
    (eq : Thread.Outcome.ofOption (Thread.enterFn image "__mmap" a m s) =
      .ofOption (Thread.enterFn image "__mmap" b z s)) : a=b ∧ m=z := by
  simp only [Thread.enterFn_of_func func___mmap] at eq
  change Thread.Outcome.next (mBlock 0 Fn.__mmap.b0 a m s) = .next (mBlock 0 Fn.__mmap.b0 b z s) at eq
  simpa only [mBlock,Thread.Outcome.next.injEq,Thread.mk.injEq,CFG.Cursor.mk.injEq,
    heq_eq_eq,true_and,and_true] using eq

/-- Recover the real arguments and the public prologue from the recorded
block-24 step. This also pins the wrapper memory and length in arbitrary
witnesses of the return cut at block 25. -/
theorem map_origin {c s rs t d a m} (hp : HeapPre c c.call.args c.call.mem)
    (start : Dedicated c s rs t)
    (call : t.blockStep image = .ofOption (Thread.enterFn image "__mmap" a m
      (.call "__libc_malloc_impl" 25 (some ⟨64,mapPC⟩)::s)))
    (ctx : mapContext c d a m) :
    ∃ v, PublicRegs c v ∧ word v 7=word c.call.args 7 ∧ d=⟨a,dedicatedMapMem v (saved c.call)⟩ ∧
      DedicatedMapRegs v a ∧ m=dedicatedMapMem v (saved c.call) := by
  cases start with
  | @entry v large bounded arg regs =>
    have pos : word v 4-8=c.call.rsp-80 := by rw [regs.sp,BitVec.sub_sub];rfl
    have span := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
    have saves := ProvableZdr.Llama2c.StackWords.save_kept c.call (spills c.call) c.call.mem
    have push : Writable image.code (saved c.call) (word v 4-8) 8 := by
      rw [pos,←hp.code]; exact saves.writable (hp.stack.2.2.sub span.1 span.2)
    obtain ⟨u,step,entry⟩ := b24_call v (saved c.call) s push
    obtain ⟨rfl,rfl⟩ := mmap_inputs (step.symm.trans call)
    exact ⟨v,regs,arg,ctx,entry,rfl⟩

abbrev dedicatedWrites (c : HeapCall) : List Range := [(c.call.rsp-144,64),(errnoAddr c.tp,4)]

theorem dedicated_pushed {c d v} (hp : HeapPre c c.call.args c.call.mem)
    (regs : PublicRegs c v) (atCall : d=dedicatedMapMem v (saved c.call)) :
    CallerMemory c d c.H := by
  have pos : word v 4-8=c.call.rsp-80 := by rw [regs.sp,BitVec.sub_sub];rfl
  have span := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
  have prologue := ProvableZdr.Llama2c.StackWords.save_kept c.call (spills c.call) c.call.mem
  have put : KeptBytes (saved c.call) d [(word v 4-8,8)] := atCall ▸ KeptBytes.store _ _ mapPC
  have all := prologue.trans put
  have savedInv := saved_inv hp
  have inv : HeapInv c.E d c.H := ⟨savedInv.1,savedInv.2.1.frame (hp.inj.of_space prologue.space) put (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact ⟨pos ▸ Nat.le_trans span.2 hp.stack.2.1.1,scratch_fields hp hp.inv.1 rfl (pos ▸ span)⟩),savedInv.2.2.of_kept put⟩
  exact ⟨slot_memory hp inv rfl rfl rfl put (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact .inl ⟨80,by decide,by change 48+8≤80;decide,pos⟩),
    all.readable hp.stack.2.1,hp.code ▸ all.writable hp.stack.2.2,
    fun _ hr => outer_stack_regions hp hr,
    fun r hr => ((hp.scratchApart _ (.head _)).2.1 r hr).symm,
    fun r hr => ((hp.scratchApart (errnoAddr c.tp,4) (by simp [scratch])).2.1 r hr).symm⟩

/-- The heap effect of the first dedicated mmap, including an early wrapper
refusal. All wrapper writes fall in its stack frame or the public errno slot. -/
theorem dedicated_map_effect {c : HeapCall} {d : Call} {v : Regs} {o rs}
    (hp : HeapPre c c.call.args c.call.mem) (regs : PublicRegs c v)
    (mem : d.mem=dedicatedMapMem v (saved c.call)) (entry : DedicatedMapRegs v d.args)
    (pre : MmapPre d d.args d.mem) (post : mmapSpec.post d o rs) :
    ∃ extra, GroupEffect c.E c.H d.mem o.store (word o.values 0) 0
      (LinuxUser.Syscalls.Memory.Range.pageCount (word v 7+20)) extra (dedicatedWrites c) := by
  have pos : word v 4-8=c.call.rsp-80 := by rw [regs.sp,BitVec.sub_sub];rfl
  have old := dedicated_pushed hp regs mem
  have frame : Musl.wrapperFrame d.args mmapDepth=(c.call.rsp-144,64) := by
    refine Prod.ext ?_ rfl
    change word d.args 4-64=_
    rw [entry.sp,pos,BitVec.sub_sub];rfl
  have fs := (congrArg Prod.fst (entry.ctl.trans regs.ctl)).trans hp.fs
  have writes : wrapperWrites d=dedicatedWrites c := by
    rw [wrapperWrites,frame,Free.slot_at old.errno fs]
  rw [←writes]
  apply group_wrapper_effect 0 pre old.inv old.sys old.inj hp.code entry.args _ post
  intro w hw
  rw [writes] at hw
  rcases List.mem_cons.mp hw with rfl|rest
  · exact scratch_fields hp hp.inv.1 rfl (stack_within hp (by decide) (by decide))
  · obtain rfl := List.mem_singleton.mp rest
    have away := hp.scratchApart (errnoAddr c.tp,4) (by simp [scratch])
    exact hp.inv.1.layout.apart_fields away.2.2 away.1.symm away.2.1

end ProvableZdr.Mallocng.Malloc.Public
