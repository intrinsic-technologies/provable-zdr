import ProvableZdr.Llama2c.BuildTokenizer.BuildMainBytes

namespace ProvableZdr.Llama2c.BuildTokenizer.Build.BytePieces
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
set_option maxRecDepth 6000

private theorem storeApart {m p guard off bits j n} (g : Layout m p guard)
    (lo : off<544) (fit : off+bits/8≤544) (idx : j<544) (end_ : j+n/8≤544)
    (sep : off+bits/8≤j ∨ j+n/8≤off) (val : BitVec n) :
    memLoad (memStore m (p+BitVec.ofNat 64 j) val) (p+BitVec.ofNat 64 off) bits=memLoad m (p+BitVec.ofNat 64 off) bits := by
  have l := toNat_add_ofNat g.object.1 lo
  have r := toNat_add_ofNat g.object.1 idx
  have lim := g.object.1
  apply (KeptBytes.store _ _ _).load (by omega)
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  apply g.injective.apart (by omega) (by change (p+BitVec.ofNat 64 j).toNat+n/8≤Memory.userLimit; omega)
  change (p+BitVec.ofNat 64 off).toNat+bits/8≤(p+BitVec.ofNat 64 j).toNat ∨ (p+BitVec.ofNat 64 j).toNat+n/8≤(p+BitVec.ofNat 64 off).toNat
  omega

private theorem copyLow {m p guard off bits} (g : Layout m p guard) (small : off+bits/8≤32)
    {i n} (fit : i+n≤32) : memLoad (copy p i n m) (p+BitVec.ofNat 64 off) bits=memLoad m (p+BitVec.ofNat 64 off) bits := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    let value := memLoad m (rom i) 128
    have fr := KeptBytes.store m (dest p i) value
    exact (ih (g.kept fr) (i:=i+1) (by omega)).trans
      (storeApart (j:=32+16*i) g (by omega) (by omega) (by omega) (by change 32+16*i+16≤544; omega) (.inl (by omega)) value)

private theorem initialTail {v m off bits} (g : Layout m (word v 5) (slot v)) (small : off+bits/8≤32) :
    let p := word v 5
    let a := memStore m (p+8) (word v 0)
    let b := memStore a (dest p 0) (memLoad m (rom 0) 128)
    let c := memStore b (p+16) (0:BitVec 64)
    memLoad (openedMem v m) (p+BitVec.ofNat 64 off) bits=memLoad c (p+BitVec.ofNat 64 off) bits := by
  let p := word v 5
  let a := memStore m (p+8) (word v 0)
  let b := memStore a (dest p 0) (memLoad m (rom 0) 128)
  let c := memStore b (p+16) (0:BitVec 64)
  have ga : Layout a p (slot v) := g.kept (KeptBytes.store _ _ _)
  have gb : Layout b p (slot v) := ga.kept (KeptBytes.store _ _ _)
  have gc : Layout c p (slot v) := gb.kept (KeptBytes.store _ _ _)
  have g1 := gc.kept (KeptBytes.store c (dest p 1) (memLoad b (rom 1) 128))
  have g5 := g1.kept (copyFrame p 2 3 _)
  have g12 := g5.kept (copyFrame p 5 7 _)
  have g19 := g12.kept (copyFrame p 12 7 _)
  have g26 := g19.kept (copyFrame p 19 7 _)
  have g32 := g26.kept (copyFrame p 26 6 _)
  have first := storeApart (off:=off) (bits:=bits) (j:=48) gc (by omega) (by omega) (by decide) (by decide : 48+128/8≤544) (.inl (by omega)) (memLoad b (rom 1) 128)
  have full := (copyLow g26 small (by decide : 26+6≤32)).trans ((copyLow g19 small (by decide : 19+7≤32)).trans
    ((copyLow g12 small (by decide : 12+7≤32)).trans ((copyLow g5 small (by decide : 5+7≤32)).trans
    ((copyLow g1 small (by decide : 2+3≤32)).trans first))))
  refine Eq.trans ?_ full
  have fr := KeptBytes.store (copy p 26 6 (copy p 19 7 (copy p 12 7 (copy p 5 7 (initial v m))))) (slot v) (0x404402:Ptr)
  have addr : (p+BitVec.ofNat 64 off).toNat=p.toNat+off := toNat_add_ofNat g.object.1 (by omega : off<544)
  have sub : Within (p+BitVec.ofNat 64 off,bits/8) (p,544) :=
    ⟨by change p.toNat≤(p+BitVec.ofNat 64 off).toNat; omega,by change (p+BitVec.ofNat 64 off).toNat+bits/8≤p.toNat+544; omega⟩
  apply fr.load (Nat.le_trans sub.2 g.object.1)
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  exact g32.injective.apart (Nat.le_trans sub.2 g.object.1) g.guardLow (NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ g.guardObject)

/-- Below the 32 copied vectors, the second malloc result is stored at
    offset eight and the sorted index is cleared. Vocab and count survive. -/
theorem openedWords {v m} (g : Layout m (word v 5) (slot v)) :
    let p := word v 5
    memLoad (openedMem v m) p 64=memLoad m p 64 ∧ memLoad (openedMem v m) (p+8) 64=word v 0 ∧
    memLoad (openedMem v m) (p+16) 64=0 ∧ memLoad (openedMem v m) (p+24) 32=memLoad m (p+24) 32 := by
  let p := word v 5
  let a := memStore m (p+8) (word v 0)
  let b := memStore a (dest p 0) (memLoad m (rom 0) 128)
  have ga : Layout a p (slot v) := g.kept (KeptBytes.store _ _ _)
  have gb : Layout b p (slot v) := ga.kept (KeptBytes.store _ _ _)
  have vec (k bits : Nat) (small : k+bits/8≤32) :=
    storeApart (off:=k) (bits:=bits) (j:=32) ga (by omega) (by omega) (by decide)
      (by decide : 32+128/8≤544) (.inl small) (memLoad m (rom 0) 128)
  have wr (k : Nat) (lt : k<544) (fit : k+8≤544) : Writable Img.code m (p+BitVec.ofNat 64 k) 8 := by
    have addr : (p+BitVec.ofNat 64 k).toNat=p.toNat+k := toNat_add_ofNat g.object.1 lt
    exact g.object.sub (by change p.toNat≤_; omega) (by change (p+BitVec.ofNat 64 k).toNat+8≤p.toNat+544; omega)
  have load8 : memLoad a (p+8) 64=word v 0 :=
    memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ (wr 8 (by decide) (by decide))
  have load16 : memLoad (memStore b (p+16) (0:BitVec 64)) (p+16) 64=0 :=
    memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ (by
      have f := (KeptBytes.store m (p+8) (word v 0)).trans (KeptBytes.store a (dest p 0) (memLoad m (rom 0) 128))
      exact f.writable (wr 16 (by decide) (by decide)))
  have k0 := ((initialTail (off:=0) (bits:=64) g (by decide)).trans
    (storeApart (j:=16) gb (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) (0:BitVec 64))).trans
    ((vec 0 64 (by decide)).trans (storeApart (j:=8) g (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) (word v 0)))
  refine ⟨by simpa using k0,?_,(initialTail (off:=16) (bits:=64) g (by decide)).trans load16,?_⟩
  · exact ((initialTail (off:=8) (bits:=64) g (by decide)).trans
      (storeApart (j:=16) gb (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) (0:BitVec 64))).trans
      ((vec 8 64 (by decide)).trans load8)
  · exact ((initialTail (off:=24) (bits:=32) g (by decide)).trans
      (storeApart (j:=16) gb (by decide) (by decide) (by decide) (by decide) (.inr (by decide)) (0:BitVec 64))).trans
      ((vec 24 32 (by decide)).trans (storeApart (j:=8) g (by decide) (by decide) (by decide) (by decide) (.inr (by decide)) (word v 0)))

end ProvableZdr.Llama2c.BuildTokenizer.Build.BytePieces
