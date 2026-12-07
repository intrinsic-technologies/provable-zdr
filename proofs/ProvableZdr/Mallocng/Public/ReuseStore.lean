import ProvableZdr.Mallocng.Public.SlotCaller
import ProvableZdr.Mallocng.Public.RingFrame
import ProvableZdr.Mallocng.Public.RingState

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range KeptBytes)
open AllocSlot hiding blk

def HeapStores (H : HeapState) (m z : KernelData) : Prop :=
  ∃ W, KeptBytes m z W ∧ ∀ w∈W, (Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w) ∧ RingWrite H w

theorem HeapStores.refl (H : HeapState) (m : KernelData) : HeapStores H m m :=
  ⟨[],KeptBytes.refl _ _,by simp⟩

theorem HeapStores.trans {H m z v} (a : HeapStores H m z) (b : HeapStores H z v) : HeapStores H m v := by
  obtain ⟨W,k,f⟩ := a; obtain ⟨V,k',f'⟩ := b
  exact ⟨_,k.trans k',fun w h => (List.mem_append.mp h).elim (f w) (f' w)⟩

theorem HeapStores.transfer {H H' m z} (h : HeapStores H m z) (regions : H'.regions=H.regions)
    (users : H'.allocs=H.allocs) (metas : H'.metaAddrs=H.metaAddrs) : HeapStores H' m z := by
  obtain ⟨W,k,f⟩ := h; refine ⟨W,k,fun w hw => ⟨(f w hw).1.imp id ?_,(f w hw).2.transfer regions.symm metas.symm⟩⟩
  rintro ⟨⟨r,hr,rw,sub⟩,sep⟩
  exact ⟨⟨r,regions ▸ hr,rw,sub⟩,fun a ha => sep a (users ▸ ha)⟩

theorem head_store (H : HeapState) (m : KernelData) {sc : Nat} (cls : sc<48) (a : BitVec 64) :
    HeapStores H m (memStore m (activeAddr sc) a) :=
  ⟨_,KeptBytes.store _ _ _,fun w hw => List.mem_singleton.mp hw ▸ ⟨.inl (activeAddr_within cls),.ctx (activeAddr_within cls)⟩⟩

theorem index_store {E H g} (wf : HeapWF E H) (hg : g∈H.metas) (m : KernelData) (b : BitVec 8) :
    HeapStores H m (memStore m (g.group+8) b) := by
  let f : Field := ⟨g.group+8,1,g.activeByte.setWidth 64⟩
  have field : f∈HeapState.groupFieldsOf g := by simp [f,HeapState.groupFieldsOf]
  have zone : f∈H.groupZoneFields := List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,hg,field⟩))
  obtain ⟨r,hr,⟨o,kind⟩,lo,hi⟩ := wf.groupZone f zone
  exact ⟨_,KeptBytes.store _ _ _,fun w hw => List.mem_singleton.mp hw ▸ ⟨.inr
    ⟨⟨r,hr,by rw [kind];rfl,lo,hi⟩,fun x hx => wf.allocsApart x hx f (HeapState.mem_fields_group hg field)⟩,ring_expansion_write wf hg⟩⟩

theorem activated_stores {E H orig} (wf : HeapWF E H) (hg : orig∈H.metas) (m : KernelData) (g : Meta)
    (addr : g.addr=orig.addr) (cls : g.sc<48) : HeapStores H m (activatedStore m g) := by
  refine ⟨_,activatedStore_kept m g,?_⟩
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · rw [addr]; exact ⟨.inr (Free.mask_metaWrite wf hg),ring_mask_write wf hg (k:=28) (by decide)⟩
  · rw [addr]; exact ⟨.inr (availableWrite wf hg),ring_mask_write wf hg (k:=24) (by decide)⟩
  · have bound : bounceOffset g.sc+1≤ctxSize := by unfold bounceOffset ctxSize; omega
    have eq := toNat_add_small (a:=ctxAddr) (c:=bounceOffset g.sc) (by rw [ctxAddr_toNat]; unfold ctxSize at bound; omega)
    have part : Within (ctxAddr+BitVec.ofNat 64 (bounceOffset g.sc),1) (ctxAddr,ctxSize) := by
      constructor <;> dsimp only <;> omega
    exact ⟨.inl part,.ctx part⟩
  · rw [addr]; exact ⟨.inr (availableWrite wf hg),ring_mask_write wf hg (k:=24) (by decide)⟩

theorem rotation_stores {H m k Y z sc} (cls : sc<48) (h : HeadRotations sc H m k Y z) :
    Y.metas=H.metas ∧ Y.slots=H.slots ∧ Y.regions=H.regions ∧ Y.dataBase=H.dataBase ∧ HeapStores H m z := by
  induction h with
  | done => exact ⟨rfl,rfl,rfl,rfl,.refl _ _⟩
  | @step H m a rest k Y z ring more ih =>
    obtain ⟨me,sl,rg,db,stores⟩ := ih
    exact ⟨me,sl,rg,db,(head_store H m cls _).trans (stores.transfer rfl rfl rfl)⟩

end ProvableZdr.Mallocng.Malloc.Public
