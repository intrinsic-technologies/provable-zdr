import ProvableZdr.Llama2c.Main.Cleanup.TransformerWrappers
import ProvableZdr.Mallocng.Public.RoundedUnmap

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
abbrev checkpointLength : BitVec 64 := BitVec.ofNat 64 Spec.Llama2c.ckptLen

def modelOutside (base : Ptr) := Basic.Space.Outside (base.toNat / BackingStore.pageSize)
  (Syscalls.Memory.Range.pageCount checkpointLength)

/-- The kernel rounds the checkpoint to 1,748,133 pages, including the
unused suffix of its final page. -/
abbrev checkpointBytes := Syscalls.Memory.Range.byteLength checkpointLength

theorem checkpointInterval {base : Ptr} (align : base.toNat%4096=0) (x : Nat) :
    modelOutside base x ↔ ¬(base.toNat≤x ∧ x<base.toNat+checkpointBytes) := by
  change x/4096<base.toNat/4096 ∨ base.toNat/4096+1748133≤x/4096 ↔
    ¬(base.toNat≤x ∧ x<base.toNat+7160352768)
  omega

/-- Physical frame of the linked checkpoint wrapper, including failure
after a VMA split and an errno store. The abstract heap owns no part of
the checkpoint. The two concrete wrapper writes are retained explicitly. -/
structure CheckpointEffect (d : Call) (base : Ptr) (o : ProvableZdr.Llama2c.Free.Out) : Prop where
  memory : CallMem d.mem o.store (fun x => ¬modelOutside base x) (Mallocng.Free.wrapperWrites d)
  fileMappings : FileMappingsKept d.mem o.store
  sys : HeapSys o.store
  injective : AllInjective o.store
  pages : ∃ sp, o.store.currentSpace?=some sp ∧ sp.programBreak=(Memory.space d.mem).programBreak ∧
    spaceDataPages sp≤spaceDataPages (Memory.space d.mem)
  returned : d.Returns o
  df : o.values[22]=d.args[22]

theorem checkpointEffect {d : Call} {o rs base} (align : base.toNat%4096=0)
    (address : word d.args 7=base) (length : word d.args 6=checkpointLength)
    (ready : Musl.Mman.Unmap.munmapDFSpec.pre d d.args d.mem) (sys : HeapSys d.mem)
    (inj : AllInjective d.mem) (post : Musl.Mman.Unmap.munmapDFSpec.post d o rs) :
    CheckpointEffect d base o := by
  let span : Mallocng.Region := ⟨base,checkpointBytes,.mmap,.reserve⟩
  have args : Musl.Mman.Unmap.munmapArgs d.args=⟨base,checkpointLength⟩ := by
    unfold Musl.Mman.Unmap.munmapArgs; rw [address,length]
  have bounds (x : Nat) : modelOutside base x ↔ ¬Mallocng.Free.InRegion span x := checkpointInterval align x
  obtain ⟨value,_,result,removed⟩ := Malloc.Public.rounded_wrapper_effect_rax
    (mi:=(base,checkpointLength)) bounds args ready sys inj post.1
  have fileMappings : FileMappingsKept d.mem o.store := by
    intro x mp pg mapped file
    by_cases zero : value=0
    · by_cases outside : modelOutside base x
      · have unchanged : (Memory.space o.store).mappingAt? x = (Memory.space d.mem).mappingAt? x :=
          result.cm.maps x (by
            intro changed
            exact (bounds x).mp outside changed.2)
        exact ⟨mp,unchanged.symm.trans mapped,file⟩
      · have inside : Mallocng.Free.InRegion ⟨base,checkpointBytes,.mmap,.reserve⟩ x := by
          exact Classical.byContradiction (fun notInside => outside ((bounds x).mpr notInside))
        rw [removed zero x inside] at mapped
        cases mapped
    · have unchanged : (Memory.space o.store).mappingAt? x = (Memory.space d.mem).mappingAt? x :=
        result.cm.maps x (by
          intro changed
          rcases changed with ⟨eq, _⟩
          exact zero eq)
      exact ⟨mp,unchanged.symm.trans mapped,file⟩
  exact ⟨result.cm.mono (fun x h keep => (bounds x).mp keep h.2) (fun _ h => h),fileMappings,
    result.inv,result.inj,result.pages,result.ret,post.2⟩

/-- The allocator's own byte fields, mapped regions, program break and
data-page bound survive the release of this separate file mapping. -/
theorem CheckpointEffect.heap {E H d base o} (e : CheckpointEffect d base o)
    (inv : HeapInv E d.mem H) (current : ∃ sp, d.mem.currentSpace?=some sp)
    (region : ∀ r∈H.regions, Basic.Space.Covers (modelOutside base) r.base r.len)
    (context : Basic.Space.Covers (modelOutside base) ctxAddr ctxSize)
    (tables : ∀ f∈rodataFields++globalFields, Basic.Space.Covers (modelOutside base) f.addr f.width)
    (code : ∀ b∈E.code, modelOutside base b.1.toNat)
    (foreign : ∀ r ∈ E.foreign, Basic.Space.Covers (modelOutside base) r.1 r.2)
    (spills : ∀ w∈Mallocng.Free.wrapperWrites d, OffHeapRange H w) : HeapInv E o.store H := by
  have piece {a b : Range} (part : Within a b) (covered : Basic.Space.Covers (modelOutside base) b.1 b.2) :
      Basic.Space.Covers (modelOutside base) a.1 a.2 := by
    obtain ⟨lo,hi⟩ := part
    intro i lt
    have := covered (a.1.toNat-b.1.toNat+i) (by omega)
    rwa [show b.1.toNat+(a.1.toNat-b.1.toNat+i)=a.1.toNat+i by omega] at this
  have field (f : Field) (hf : f∈H.fields) : Basic.Space.Covers (modelOutside base) f.addr f.width := by
    rcases inv.1.layout.field_zone hf with fixed|ctx|⟨r,hr,within⟩
    · exact tables f fixed
    · exact piece (a:=f.range) ctx context
    · exact piece (a:=f.range) within (region r hr)
  have cover {p n} (h : Basic.Space.Covers (modelOutside base) p n) (i) (hi : i<n) : ¬¬modelOutside base (p.toNat+i) :=
    fun bad => bad (h i hi)
  have keepCode b (hb : b∈E.code) : ¬¬modelOutside base b.1.toNat := fun bad => bad (code b hb)
  refine ⟨inv.1,⟨fun f hf => AM.cm_holds e.memory (inv.2.1.fields f hf) (cover (field f hf))
    (Mallocng.Free.out_byte (fun w hw => fieldApart inv.1.layout (spills w hw) hf)),?_,?_⟩,?_⟩
  · intro r hr rw
    have prev := inv.2.1.rw r hr rw
    exact ⟨AM.cm_readable e.memory prev.1 (cover (region r hr)),
      AM.writable_through e.memory prev.2 (cover (region r hr)) keepCode⟩
  · exact ⟨AM.cm_readable e.memory inv.2.1.ctxRW.1 (cover context),
      AM.writable_through e.memory inv.2.1.ctxRW.2 (cover context) keepCode⟩
  obtain ⟨sp,selected⟩ := current
  obtain ⟨after_,found,brk,pages⟩ := e.pages
  have maps r (hr : r∈H.regions) x (lo : r.base.toNat≤x) (hi : x<r.base.toNat+r.len) :=
    e.memory.maps x (fun bad => bad (by
      have := region r hr (x-r.base.toNat) (by omega)
      rwa [Nat.add_sub_of_le lo] at this))
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [Memory.space,found,Option.getD_some] using Nat.le_trans pages inv.2.2.budget
  · intro r hr x lo hi p off loc
    rw [e.memory.files.1]; apply inv.2.2.noFile r hr x lo hi p off
    simpa only [Memory.location,AddressSpace.resolve,maps r hr x lo hi] using loc
  · intro r hr x lo hi
    rw [maps r hr x lo hi]; exact inv.2.2.regionsAnon r hr x lo hi
  · intro a ha
    have mapped := inv.2.2.foreignMapped a ha
    exact ⟨mapped.1,fun i hi => e.memory.maps _ (cover (foreign a ha) i hi) ▸ mapped.2 i hi⟩
  · intro postSpace postSelected
    obtain rfl := Option.some.inj (postSelected.symm.trans found)
    rw [brk]
    simpa only [Memory.space,selected,Option.getD_some] using inv.2.2.brk sp selected

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
