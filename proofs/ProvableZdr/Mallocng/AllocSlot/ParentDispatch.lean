import ProvableZdr.Mallocng.AllocSlot.ParentCapacity

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe savedControls)

/-- Follow the last-index and map-length tests to the nominal stride of a regular parent.
The stack spill at block 103 now holds its full class capacity. -/
theorem parent_capacity_run {E H m} (v : Regs) (fs : List (Frame KernelData)) {p : Meta}
    (cls : p.sc<48) (active : H.active p.sc=p.addr) (mem : HeapMem E m H)
    (classReg : (word v 7).setWidth 32=BitVec.ofNat 32 p.sc) (ctx : word v 15=ctxAddr)
    (base : word v 8=sizeClassesAddr) (wr : Writable image.code m (word v 4+16) 4)
    (hp : p∈H.metas) (after : HeapMem E (capacityStore v m p.sc) H)
    (ordinary : ¬(p.lastIdx=0 ∧ p.maplen≠0)) :
    let z := capacityStore v m p.sc
    ∃ w, StepsLe image 42 (blk 103 Fn.alloc_slot.b103 v m fs) (blk 111 Fn.alloc_slot.b111 w z fs) ∧
      word w 0=BitVec.ofNat 64 p.stride ∧ word w 6=BitVec.ofNat 64 (p.stride-4) ∧
      parentLive w={parentLive v with parent:=p.addr} := by
  intro z
  have f : MetaFacts z p := MetaFacts.of_fields fun f hf => after.fields f (HeapState.mem_fields_meta hp hf)
  obtain ⟨a,s103,len,ptr,table,r1,r2,r3,r4,r5,r12,r13,r14,r15,df,ctrl⟩ :=
    b103_capacity v fs p.sc cls active mem classReg ctx base wr f
  have st : p.stride=16*sizeClass p.sc := by rw [Meta.stride,ite_eq_right ordinary]
  have cap : word a 6=BitVec.ofNat 64 (p.stride-4) := by simpa only [st,parentCapacity] using len
  have kept : parentLive a={parentLive v with parent:=p.addr} := by
    unfold parentLive; rw [r1,r2,r3,r4,r5,ptr,r12,r13,r14,r15,df,ctrl]
  have finish (b : Regs) (more : StepsLe image 30 (blk 103 Fn.alloc_slot.b103 v m fs) (blk 110 Fn.alloc_slot.b110 b z fs))
      (keeps : parentLive b=parentLive a) (sz : word b 6=word a 6) (tb : word b 8=sizeClassesAddr) :
      ∃ w, StepsLe image 42 (blk 103 Fn.alloc_slot.b103 v m fs) (blk 111 Fn.alloc_slot.b111 w z fs) ∧
        word w 0=BitVec.ofNat 64 p.stride ∧ word w 6=BitVec.ofNat 64 (p.stride-4) ∧
        parentLive w={parentLive v with parent:=p.addr} := by
    obtain ⟨w,last,sz0,eq,sz6⟩ := b110_parent b fs ((congrArg ParentLive.parent keeps).trans ptr) tb f after cls
    exact ⟨w,more.trans (StepsLe.blockAt (n:=12) func_alloc_slot last (by decide)),by simpa only [st] using sz0,
      sz6.trans (sz.trans cap),eq.trans (keeps.trans kept)⟩
  by_cases last : p.lastIdx=0
  · rw [ite_eq_left last] at s103
    have zero : p.maplen=0 := Classical.byContradiction fun ne => ordinary ⟨last,ne⟩
    obtain ⟨b,s104,live,l,t⟩ := b104_parent a z fs ptr f zero
    exact finish b (((StepsLe.blockAt (n:=20) func_alloc_slot s103 (by decide)).trans
      (StepsLe.blockAt (n:=8) func_alloc_slot s104 (by decide))).mono (by decide)) live l (t.trans table)
  · rw [ite_eq_right last] at s103
    exact finish a (StepsLe.blockAt func_alloc_slot s103 (by decide)) rfl rfl table

end ProvableZdr.Mallocng.AllocSlot
