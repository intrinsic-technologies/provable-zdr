import ProvableZdr.Mallocng.AllocMeta.Protected
import ProvableZdr.Mallocng.Malloc.SpillFrame
import ProvableZdr.Mallocng.AllocSlot.DequeueRun
import ProvableZdr.Mallocng.AllocSlot.ActivatedSlot

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

/-- Ring selection writes allocator context, an in-use metadata slot, or an existing group. -/
inductive RingWrite (H : HeapState) (w : Range) : Prop where
  | ctx : Within w (ctxAddr,ctxSize) → RingWrite H w
  | listed {a} : a ∈ H.metaAddrs → Within w (a,metaBytes) → RingWrite H w
  | group {r owner} : r ∈ H.regions → r.kind = .group owner → Within w r.range → RingWrite H w

theorem RingWrite.transfer {H J w} (h : RingWrite H w) (regions : H.regions=J.regions)
    (metas : H.metaAddrs=J.metaAddrs) : RingWrite J w := by
  cases h with
  | ctx part => exact .ctx part
  | listed mem part => exact .listed (metas ▸ mem) part
  | group mem kind part => exact .group (regions ▸ mem) kind part

theorem RingWrite.heldApart {E H w a} (wf : HeapWF E H) (h : RingWrite H w)
    (issued : H.Issued a) (unlisted : a ∉ H.metaAddrs++H.freeAddrs) :
    NumDisjoint (a,metaBytes) w := by
  have self (u : Range) : Within u u := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have held : AmRange H (a,metaBytes) := .held issued unlisted (self _)
  cases h with
  | ctx part => exact NumDisjoint.within (self _) part (held.apartCtx wf)
  | listed mem part =>
    have used := List.mem_append_left H.freeAddrs mem
    obtain ⟨A,hA,j,hj,e,_⟩ := wf.issued _ used
    have apart := held.apartSlot wf ⟨A,hA,j,hj,e⟩ (fun _ _ other eq => other (eq ▸ used))
    exact NumDisjoint.within (self _) part apart
  | group mem kind part =>
    obtain ⟨A,hA,j,hj,e,_⟩ := issued
    obtain ⟨r,hr,area,sub,_⟩ := wf.layout.slot_region (show AreaSlot H a from ⟨A,hA,j,hj,e⟩)
    apply NumDisjoint.within sub part (wf.layout.regions_disjoint hr mem ?_)
    rintro rfl
    rw [area] at kind
    cases kind

theorem ring_keeps_held {E H m z W} (wf : HeapWF E H) (inj : AllInjective m)
    (kb : KeptBytes m z W) (low : ∀ w∈W, w.1.toNat+w.2 ≤ Memory.userLimit)
    (writes : ∀ w∈W, RingWrite H w) {a} (issued : H.Issued a)
    (unlisted : a ∉ H.metaAddrs++H.freeAddrs) : BytesKept m z [(a,metaBytes)] := by
  have original := issued
  obtain ⟨A,ha,j,hj,e,_⟩ := issued
  obtain ⟨_,_,_,part,top⟩ := wf.layout.slot_region (show AreaSlot H a from ⟨A,ha,j,hj,e⟩)
  apply Free.bytes_of_disjoint kb inj
  · intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact Nat.le_trans part.2 top
  · intro k hk w hw
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨low w hw,(writes w hw).heldApart wf original unlisted⟩

open AllocSlot

theorem ring_dequeue_writes {E H g} (wf : HeapWF E H) (member : g∈H.metas)
    (ring : g.addr∈H.rings g.sc) {w} (hw : w∈dequeueWrites g) : RingWrite H w := by
  have listed (a) (h : a∈H.rings g.sc) : a∈H.metaAddrs := by
    obtain ⟨_,x,hx,eq,_⟩ := wf.ringClass g.sc a h
    exact eq ▸ List.mem_map_of_mem hx
  have links := (wf.neighbours member).1 ring
  rcases List.mem_append.mp hw with old|head
  · split at old
    · cases old
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at old
      rcases old with rfl|rfl
      · exact .listed (listed _ links.1)
          (struct_sub (wf.layout.struct_low (List.mem_append_left _ (listed _ links.1))) (o:=8) (n:=8) (by decide))
      · exact .listed (listed _ links.2) ⟨Nat.le_refl _,by simp [metaBytes]⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl|rfl
    · exact .ctx (activeAddr_within (wf.ringClass _ _ ring).1)
    · exact .listed (listed _ ring) ⟨Nat.le_refl _,by simp [metaBytes]⟩

theorem ring_mask_write {E H g} (wf : HeapWF E H) (member : g∈H.metas) {k : Nat} (bound : k+4≤metaBytes) :
    RingWrite H (g.addr+BitVec.ofNat 64 k,4) := by
  have listed : g.addr∈H.metaAddrs := List.mem_map_of_mem member
  exact .listed listed (struct_sub (wf.layout.struct_low (List.mem_append_left _ listed)) bound)

theorem ring_expansion_write {E H g} (wf : HeapWF E H) (member : g∈H.metas) :
    RingWrite H (g.group+8,1) := by
  let f : Field := ⟨g.group+8,1,g.activeByte.setWidth 64⟩
  have field : f∈HeapState.groupFieldsOf g := by simp [f,HeapState.groupFieldsOf]
  have zone : f∈H.groupZoneFields := List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,member,field⟩))
  obtain ⟨r,hr,⟨o,kind⟩,lo,hi⟩ := wf.groupZone f zone
  exact .group hr kind ⟨lo,hi⟩

theorem ring_activation_writes {E H g} (wf : HeapWF E H) (member : g∈H.metas) (cls : g.sc<48) {w : Range}
    (hw : w∈[(g.addr+28,4),(g.addr+24,4),(ctxAddr+BitVec.ofNat 64 (bounceOffset g.sc),1),(g.addr+24,4)]) :
    RingWrite H w := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact ring_mask_write wf member (k:=28) (by decide)
  · exact ring_mask_write wf member (k:=24) (by decide)
  · have bound : bounceOffset g.sc+1≤ctxSize := by unfold bounceOffset ctxSize; omega
    have eq := toNat_add_small (a:=ctxAddr) (c:=bounceOffset g.sc) (by rw [ctxAddr_toNat]; unfold ctxSize at bound; omega)
    apply RingWrite.ctx
    constructor <;> dsimp only <;> omega
  · exact ring_mask_write wf member (k:=24) (by decide)

end ProvableZdr.Mallocng.Malloc.Public
