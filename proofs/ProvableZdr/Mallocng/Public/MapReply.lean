import ProvableZdr.Mallocng.Public.Calls

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open LinuxUser.Syscalls.Memory ProvableZdr.Llama2c.Musl.Mman
open ProvableZdr.Llama2c (Call Regs word AllInjective)
open AllocSlot hiding blk

/-- The group-mapping theorem applied to the raw kernel state of the actual
reply. The caller transports its heap through the wrapper's stack writes. -/
def RawGroupEffect (len value : BitVec 64) (before after : KernelData) : Prop :=
  ∀ (E : HeapEnv) (H : HeapState) (owner : BitVec 64), HeapInv E before H → HeapSys before →
    AllInjective before → E.code=image.code → (∀ b ∈ E.code, (Memory.space before).mappingAt? b.1.toNat≠none) →
    let pages := Range.pageCount len
    let H' := {H with regions:=H.regions++[groupRegion value owner pages]}
    (after=before ∧ Musl.ErrorResult value) ∨
      (GroupPlacement before value pages ∧ HeapInv E after H' ∧ HeapSys after ∧ AllInjective after ∧
       H'.dataPages=H.dataPages+pages ∧ ∀ g : Meta, g.group=value → 16+g.stride*(g.lastIdx+1)≤pages*4096 →
       ∀ i, i≤g.lastIdx+1 → Field.Holds after ⟨g.slotStart i-4,1,0⟩)

private theorem raw_effect {v : Regs} {len raw value before after}
    (args : mmapArgs v=groupMmapArgs len) (r : MmapRaw v raw) (out : MmapOutcome before raw value after) :
    RawGroupEffect len value before after := by
  obtain ⟨task,sp,cur,space,choice,rfl,rfl⟩ := out
  have found : before.space? task.space=some sp := by
    simpa only [KernelData.currentSpace?,cur,Option.bind_some] using space
  have decoded := r.trans args
  intro E H owner inv sys inj code mapped
  generalize h : Mmap.Arguments.decode raw=arg at choice ⊢
  have same : arg=groupMmapArgs len := h.symm.trans decoded
  clear h
  subst arg
  exact groupMmap_heap_reply len owner inv sys inj code mapped cur found choice

/-- The wrapper witness retains its own raw value, effect kernel, errno
translation and post-call frame. An early libc refusal has an empty trace. -/
def MapReply (d : Call) (o : Output) (rs : Replies) : Prop :=
  (rs=[] ∧ MmapRefused d o) ∨
    ∃ tid s dec value k, d.mem.current=some tid ∧ rs=[(s,dec)] ∧
      Musl.CallReplied s dec Mmap.number (MmapRaw d.args) value k ∧
      (∀ len, mmapArgs d.args=groupMmapArgs len → RawGroupEffect len value s.external k) ∧
      word o.values 0=(if Musl.ErrorResult (mmapFix d.args value) then -1 else mmapFix d.args value) ∧
      Musl.CallsKeptApart k o.store tid id (Musl.wrapperFrame d.args mmapDepth ::
        Musl.errnoWrites (mmapFix d.args value) (Musl.errnoSlotOf d.args d.mem))

theorem map_reply {d o rs} (post : mmapSpec.post d o rs) : MapReply d o rs := by
  rcases post with ⟨tid,s,dec,value,k,cur,trace,_,reply,⟨raw,source,outcome⟩,_,rax,_,frame,_⟩ | refused
  · exact .inr ⟨tid,s,dec,value,k,cur,trace,reply,fun _ args => raw_effect args source outcome,rax,frame⟩
  · exact .inl refused

def heapMmapSpec : CallsSpec :=
  {mmapDFSpec with post := fun d o rs => mmapDFSpec.post d o rs ∧ MapReply d o rs}

/-- Add the raw heap effect to the mmap post while retaining register 22 on every return. -/
theorem heap_mmap_of_df (mmapDF : SatisfiesCalls image "__mmap" mmapDFSpec) :
    SatisfiesCalls image "__mmap" heapMmapSpec := by
  intro limit
  obtain ⟨budget,body⟩ := mmapDF limit
  refine ⟨budget,fun d v m small pre s => ?_⟩
  obtain ⟨t,entered,run⟩ := body d v m small pre s
  refine ⟨t,entered,fun K L tid cur alone α obs acc => ?_⟩
  apply ProvableZdr.Llama2c.Calls.mapEnd (run K L tid cur alone α obs acc)
  intro base u final
  rcases final with ⟨F,o,rs,found,last,frames,what,post,log⟩ | stop
  · exact CallsEnd.of_returnThread ⟨F,found,last,frames,what⟩ ⟨post,map_reply post.1⟩ log
  · exact .inr stop

theorem heap_mmap_satisfies : SatisfiesCalls image "__mmap" heapMmapSpec :=
  heap_mmap_of_df mmap_df_satisfies

end ProvableZdr.Mallocng.Malloc.Public
