import ProvableZdr.Mallocng.AllocSlot.NestedMarkHeap
import ProvableZdr.Mallocng.AllocSlot.NestedReads
import ProvableZdr.Mallocng.AllocSlot.PublishFrame

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (KeptBytes NumDisjoint Range AllInjective Call)
open ProvableZdr.Llama2c.StackWords

theorem nestedMark_savedInputs {E H m p s addr} (inv : HeapInv E m H) (hp : p∈H.metas) (geom : SlotGeom p s)
    (code : E.code=image.code) (issued : H.Issued addr) (inj : AllInjective m) {b : BitVec 64}
    (rd : Readable m b 16) (stack : ∀ r∈H.regions,NumDisjoint (b,16) r.range) :
    let z := nestedMark m addr s.ptr s.hdr
    memLoad z addr 128=memLoad m addr 128 ∧ memLoad z b 128=memLoad m b 128 := by
  intro z
  have area := nestedMark_area inv hp geom code issued
  have k := nestedMark_kept m addr s.ptr s.hdr
  have first : Within (addr,16) (addr,40) := ⟨Nat.le_refl _,by dsimp; omega⟩
  have off : (addr+32).toNat=addr.toNat+32 := toNat_add_small (c:=32)
    (by have h:=area.metaR.1; unfold Memory.userLimit at h;omega)
  have hdr := area.fields ⟨s.ptr-3,1,s.hdr.setWidth 64⟩ (by simp [HeapState.slotFieldsOf])
  have left := (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ first hdr.2.2).symm
  constructor
  · apply k.load_disj inj (Nat.le_trans first.2 area.metaR.1)
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨area.tag.1.1,left⟩
    · exact ⟨area.raw.1.1,.inl (by dsimp;omega)⟩
    · exact ⟨area.tag.1.1,left⟩
  · apply k.load_disj inj rd.1
    intro w hw
    obtain ⟨r,hr,win⟩ := nestedMark_scope inv.1 hp geom issued hw
    exact ⟨Nat.le_trans win.2 (inv.1.regionsLow r hr),NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ win (stack r hr)⟩

def nestedWrites (s : Slot) (g : Meta) : List Range :=
  [(s.ptr-3,1),(g.addr+32,8),(s.ptr-3,1)]++
    boundaryWrites g.group g.stride (g.lastIdx+2) 0++publishWrites g

noncomputable def nestedOutput (m : KernelData) (s : Slot) (g : Meta) : KernelData :=
  publishedMem (clearBoundaries g.group g.stride (g.lastIdx+2) 0 (nestedMark m g.addr s.ptr s.hdr)) g

theorem nestedOutput_kept (m : KernelData) (s : Slot) (g : Meta) : KeptBytes m (nestedOutput m s g) (nestedWrites s g) :=
  ((nestedMark_kept m g.addr s.ptr s.hdr).trans (clearBoundaries_kept _ _ _ _ _)).trans (published_kept _ g)

theorem nestedWrites_scope {E H m p s g} (inv : HeapInv E m H) (hp : p∈H.metas) (geom : SlotGeom p s)
    (issued : H.Issued g.addr) (back : HasBacking H g) (code : E.code=image.code) (cls : g.sc<48)
    {w : Range} (hw : w∈nestedWrites s g) :
    (Within w (ctxAddr,ctxSize) ∧ ctxAddr.toNat+8≤w.1.toNat) ∨ ∃ r∈H.regions,Within w r.range := by
  rcases List.mem_append.mp hw with prep|pub
  · rcases List.mem_append.mp prep with mark|loop
    · exact .inr (nestedMark_scope inv.1 hp geom issued mark)
    · have site := (boundaryWritesWithin (back.low inv.1.layout) _ _ (by omega) loop).1
      obtain ⟨r,hr,_,win⟩ := back
      exact .inr ⟨r,hr,site.trans win⟩
  · obtain ⟨a,ha,k,hk,eq,_⟩ := issued
    exact mappedWrites_scope inv ⟨a,ha,k,hk,eq⟩ back code cls (List.mem_append_right _ pub)

theorem nestedOutput_saved {E H m p s g c} (inv : HeapInv E m H) (inj : AllInjective m) (hp : p∈H.metas)
    (geom : SlotGeom p s) (issued : H.Issued g.addr) (back : HasBacking H g) (code : E.code=image.code)
    (cls : g.sc<48) (stk : SlotStack c H) (saved : SavedWords c m) : SavedWords c (nestedOutput m s g) := by
  apply saved.kept (nestedOutput_kept m s g)
  intro i w hw
  rcases nestedWrites_scope inv hp geom issued back code cls hw with ⟨win,offset⟩|⟨r,hr,win⟩
  · exact inj.apart (saved.rd i).1 (Nat.le_trans win.2 inv.2.1.ctxRW.1.1) (stk.ctxInterior win offset i).symm
  · exact inj.apart (saved.rd i).1 (Nat.le_trans win.2 (inv.1.regionsLow _ hr))
      (NumDisjoint.within win ⟨Nat.le_refl _,Nat.le_refl _⟩ (stk.regions r hr i)).symm

end ProvableZdr.Mallocng.AllocSlot
