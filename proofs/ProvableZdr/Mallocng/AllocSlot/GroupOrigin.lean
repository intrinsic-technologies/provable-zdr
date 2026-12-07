import ProvableZdr.Mallocng.AllocSlot.PublishedFields

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86Proofs LinuxUser LinuxUserProofs

/-- The two sources of a newly initialized group. A nested child starts at
the parent allocation's returned pointer and fits through its slot boundary. -/
inductive GroupOrigin (H : HeapState) (g : Meta) : Prop
  | mapped (pages : g.maplen≠0) (aligned : g.group.toNat % 4096=0)
      (region : ∃ prov, (⟨g.group,g.maplen*4096,prov,.group g.addr⟩ : Region)∈H.regions)
      (fits : 16+g.stride*(g.lastIdx+1)≤g.maplen*4096)
  | nested (pages : g.maplen=0) (s : Slot) (member : s∈H.slots)
      (occupant : s.occ=.group g.addr) (ptr : s.ptr=g.group)
      (p : Meta) (parent : p∈H.metas) (owner : p.addr=s.owner) (larger : g.sc<p.sc)
      (fits : 16*s.offset+16+g.stride*(g.lastIdx+1)≤p.stride*(s.idx+1))

theorem GroupOrigin.backing {E H g} (origin : GroupOrigin H g) (wf : HeapWF E H) : HasBacking H g := by
  cases origin with
  | mapped _ _ reg fits =>
    obtain ⟨prov,hr⟩ := reg
    exact ⟨_,hr,⟨_,rfl⟩,Nat.le_refl _,Nat.add_le_add_left fits _⟩
  | nested _ s hs _ ptr p hp owner _ fits =>
    obtain ⟨q,hq,addr,geom⟩ := wf.slotOk s hs
    have eq := wf.layout.meta_unique hp hq (addr.trans owner.symm)
    subst q
    have pos := geom.ptrNat wf hp
    rw [ptr] at pos
    obtain ⟨root,_,prov,reg,inside⟩ := wf.groupRoot p hp
    have hi : p.stride*(s.idx+1) ≤ p.stride*(p.lastIdx+1) := Nat.mul_le_mul_left p.stride (Nat.succ_le_succ geom.idxLe)
    refine ⟨_,reg,⟨_,rfl⟩,Within.trans ?_ inside⟩
    constructor <;> dsimp only [Meta.extent] <;> omega

theorem GroupOrigin.aligned {E H g} (origin : GroupOrigin H g) (wf : HeapWF E H) : g.group.toNat % 16=0 := by
  cases origin with
  | mapped _ aligned _ _ => omega
  | nested _ s hs _ ptr p hp owner _ _ =>
    obtain ⟨q,hq,addr,geom⟩ := wf.slotOk s hs
    have eq := wf.layout.meta_unique hp hq (addr.trans owner.symm)
    subst q
    have pos := geom.ptrNat wf hp
    rw [ptr] at pos
    have old := (wf.groupOk p hp).1
    omega

end ProvableZdr.Mallocng.AllocSlot
