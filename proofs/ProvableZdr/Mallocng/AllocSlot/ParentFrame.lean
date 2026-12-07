import ProvableZdr.Mallocng.AllocSlot.ParentGeometry
import ProvableZdr.Mallocng.AllocSlot.NestedFrame
import ProvableZdr.Mallocng.Malloc.SizeFrame

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes Range Call)
open ProvableZdr.Llama2c.StackWords
open Malloc (slotHeader slotHeader_kept)

theorem interior_within {p : Meta} {i w} (ix : i≤p.lastIdx) (site : SlotInterior p i w) : Within w p.extent := by
  have stop := Nat.mul_le_mul_left p.stride (Nat.succ_le_succ ix)
  change p.stride*(i+1)≤p.stride*(p.lastIdx+1) at stop
  obtain ⟨start,end_⟩ := site
  constructor <;> dsimp only [Meta.extent] <;> omega

theorem parent_header_sites {E H p s} (wf : HeapWF E H) (hp : p∈H.metas) (geom : SlotGeom p s)
    {w : Range} (hw : w∈[(s.ptr-3,1),(s.ptr-2,2)]) : SlotInterior p s.idx w := by
  rcases List.mem_cons.mp hw with rfl|tail
  · exact nestedTag_interior wf hp geom
  · obtain rfl := List.mem_singleton.mp tail
    have start := geom.ptrNat wf hp
    obtain ⟨beginAt,last⟩ := geom.inSlot
    have off : (s.ptr-2).toNat=s.ptr.toNat-2 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 2≤s.ptr.toNat)
    constructor <;> dsimp only <;> omega

/-- Stores confined to a vacant slot keep the existing heap and every live
user byte, including when the group itself is nested. -/
theorem vacantStores_preserve {E H m z p i W} (inv : HeapInv E m H) (inj : AllInjective m) (hp : p∈H.metas)
    (ix : i≤p.lastIdx) (vacant : ∀ t∈H.slots,p.addr=t.owner → i≠t.idx) (keep : KeptBytes m z W)
    (inside : ∀ w∈W,SlotInterior p i w) : HeapInv E z H ∧ BytesKept m z H.allocs := by
  have cap {w : Range} (hw : w∈W) := Nat.le_trans (interior_within ix (inside w hw)).2 (inv.1.extentLow hp)
  refine ⟨⟨inv.1,inv.2.1.frame inj keep (fun w hw => ⟨cap hw,inv.1.vacantRangeApart hp ix (inside w hw) vacant⟩),
    inv.2.2.of_kept keep⟩,?_⟩
  intro a ha j hj
  obtain ⟨r,hr,_,l,h⟩ := inv.1.allocsGroup a ha
  have al := Nat.le_trans h (inv.1.regionsLow r hr)
  have pos := toNat_add_ofNat al hj
  have byte : Within (a.1+BitVec.ofNat 64 j,1) a := ⟨by dsimp only;omega,by dsimp only;omega⟩
  apply keep.bytes _ (by omega)
  intro w hw
  exact inj.apart (by omega) (cap hw) (NumDisjoint.within byte ⟨Nat.le_refl _,Nat.le_refl _⟩
    (inv.1.vacantRangeAllocs hp ix (inside w hw) vacant a ha))

theorem vacantStores_load {E H m z p i W} (wf : HeapWF E H) (inj : AllInjective m) (hp : p∈H.metas)
    (ix : i≤p.lastIdx) (keep : KeptBytes m z W) (inside : ∀ w∈W,SlotInterior p i w)
    {a : BitVec 64} {n : Nat} (low : a.toNat+n/8≤Memory.userLimit) (apart : NumDisjoint (a,n/8) p.extent) :
    memLoad z a n=memLoad m a n := by
  apply keep.load_disj inj low
  intro w hw
  have win := interior_within ix (inside w hw)
  exact ⟨Nat.le_trans win.2 (wf.extentLow hp),NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ win apart⟩

theorem vacantStores_saved {E H m z p i W c} (wf : HeapWF E H) (inj : AllInjective m) (hp : p∈H.metas)
    (ix : i≤p.lastIdx) (keep : KeptBytes m z W) (inside : ∀ w∈W,SlotInterior p i w)
    (stk : SlotStack c H) (saved : SavedWords c m) : SavedWords c z := by
  obtain ⟨root,_,prov,reg,part⟩ := wf.groupRoot p hp
  apply saved.kept keep
  intro j w hw
  have site := (interior_within ix (inside w hw)).trans part
  exact inj.apart (saved.rd j).1 (Nat.le_trans site.2 (wf.regionsLow _ reg))
    (NumDisjoint.within site ⟨Nat.le_refl _,Nat.le_refl _⟩ (stk.regions _ reg j)).symm

end ProvableZdr.Mallocng.AllocSlot
