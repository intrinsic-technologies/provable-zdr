import ProvableZdr.Llama2c.MapWeights.EmbeddingSite

/-! # The content built so far, as one carried fact

`Built p g sealed slots C m`: the content `C` reads only bytes of the saved registers, of the
object slots at the offsets `slots`, and of the `sealed` grants. A store into the mapper's
locals, an unused object slot or an unsealed grant keeps it (`Built.stores`), and so does each
internal malloc call (`Built.call`). -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

/-- Direct mapper stack writes below its six saved registers. -/
abbrev localsRange (p : Plan) : Range := (p.outer.rsp-144,96)

def objSlot (p : Plan) (off : Nat) : Range := (word p.outer.args 7+BitVec.ofNat 64 off,8)

def Old (p : Plan) (sealed : List Grant) (slots : List Nat) (x : Range) : Prop :=
  Within x (savesRange p) ∨ (∃ off∈slots, off%8=0 ∧ off+8≤104 ∧ Within x (objSlot p off)) ∨
    ∃ e∈sealed, Within x (e.ptr,e.alloc.bytes)

def Fresh (p : Plan) (g sealed : List Grant) (slots : List Nat) (x : Range) : Prop :=
  Within x (localsRange p) ∨ (∃ off, off∉slots ∧ off%8=0 ∧ off+8≤104 ∧ Within x (objSlot p off)) ∨
    ∃ e∈g, e∉sealed ∧ Within x (e.ptr,e.alloc.bytes)

def Built (p : Plan) (g sealed : List Grant) (slots : List Nat) (C : KernelData → Prop) (m : KernelData) : Prop :=
  (∀ e∈sealed, e∈g) ∧ ∃ F, Content p g F C m ∧ ∀ x∈F, Old p sealed slots x

section
variable {p : Plan} {g : List Grant} {H : HeapState} {m : KernelData} (r : Ready p) (lv : Live p g H m)
include r lv
set_option linter.unusedSectionVars false

theorem Live.objSlotNat {off : Nat} (h : off+8≤104) :
    (word p.outer.args 7+BitVec.ofNat 64 off).toNat=(word p.outer.args 7).toNat+off :=
  toNat_add_ofNat (n:=104) (lv.objBound r) (by omega)

/-- Distinct grants own disjoint bytes. -/
theorem Live.grantsApart {e e' : Grant} (he : e∈g) (he' : e'∈g) (ne : e≠e') :
    NumDisjoint (e.ptr,e.alloc.bytes) (e'.ptr,e'.alloc.bytes) := by
  have pw := Calloc.allocs_disjoint lv.heap.inv
  rw [lv.allocs,allocated_eq] at pw
  have fresh := (List.pairwise_append.mp pw).1
  rw [List.pairwise_reverse,List.pairwise_map] at fresh
  exact (pairwise_of_mem (fun a b h => h.symm) fresh he he' ne).symm

theorem Fresh.piece {sealed slots x} (h : Fresh p g sealed slots x) : Piece p g x := by
  rcases h with w|⟨off,_,_,lim,w⟩|⟨e,he,_,w⟩
  · exact .inl ⟨w.1,Nat.le_trans w.2 (Nat.add_le_add_left (show 96≤144 by decide) _)⟩
  · right; left
    have e := lv.objSlotNat r lim
    have inObj : Within (objSlot p off) (objRange p) :=
      ⟨by unfold objSlot; dsimp only; rw [e]; omega,by unfold objSlot; dsimp only; rw [e]; omega⟩
    exact withinTrans w inObj
  · exact .inr (.inr ⟨e,he,w⟩)

/-- Old footprints are apart from fresh stores. -/
theorem Old.apart {sealed slots x y} (sub : ∀ e∈sealed, e∈g) (hx : Old p sealed slots x)
    (hy : Fresh p g sealed slots y) : NumDisjoint x y := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have win := r.window
  have base : (p.outer.rsp-BitVec.ofNat 64 1168).toNat=p.outer.rsp.toNat-1168 := win.base
  have base' : (p.outer.rsp-144).toNat=p.outer.rsp.toNat-144 := win.at_ (k:=144) (by decide)
  have s48 : (p.outer.rsp-48).toNat=p.outer.rsp.toNat-48 := win.at_ (k:=48) (by decide)
  have foreign {z : Range} (hz : Within z (windowRange p.outer.rsp 1168 p.above)) {e : Grant} (he : e∈g) :
      NumDisjoint z (e.ptr,e.alloc.bytes) :=
    (alloc_foreign lv.heap.inv (lv.owns r he) (r.foreignOf hz)).symm
  have savesW : Within (savesRange p) (windowRange p.outer.rsp 1168 p.above) := by
    unfold Within; dsimp only; rw [s48,base]; omega
  have localsW : Within (localsRange p) (windowRange p.outer.rsp 1168 p.above) := by
    unfold Within; dsimp only; rw [base',base]; omega
  have slotW {off : Nat} (lim : off+8≤104) : Within (objSlot p off) (windowRange p.outer.rsp 1168 p.above) := by
    have e := lv.objSlotNat r lim
    unfold Within objSlot; dsimp only; rw [e,base]; omega
  have savesL : NumDisjoint (savesRange p) (localsRange p) := by
    unfold NumDisjoint; dsimp only; rw [s48,base']; omega
  have slotApart {off : Nat} (lim : off+8≤104) {z : Range} (hz : Within z (windowRange p.outer.rsp 1168 p.above))
      (below : z.1.toNat+z.2≤p.outer.rsp.toNat) : NumDisjoint (objSlot p off) z := by
    have e := lv.objSlotNat r lim
    unfold NumDisjoint objSlot; dsimp only; rw [e]; omega
  have slots {off off' : Nat} (lim : off+8≤104) (lim' : off'+8≤104) (m8 : off%8=0) (m8' : off'%8=0) (ne : off≠off') :
      NumDisjoint (objSlot p off) (objSlot p off') := by
    have e := lv.objSlotNat r lim
    have e' := lv.objSlotNat r lim'
    unfold NumDisjoint objSlot; dsimp only; rw [e,e']; omega
  have savesTop : (savesRange p).1.toNat+(savesRange p).2≤p.outer.rsp.toNat := by dsimp only; rw [s48]; omega
  have localsTop : (localsRange p).1.toNat+(localsRange p).2≤p.outer.rsp.toNat := by dsimp only; rw [base']; omega
  rcases hx with wx|⟨off,mem,m8,lim,wx⟩|⟨e,he,wx⟩ <;> rcases hy with wy|⟨off',nm,m8',lim',wy⟩|⟨e',he',ns,wy⟩
  · exact NumDisjoint.within wx wy savesL
  · exact NumDisjoint.within wx wy (slotApart lim' savesW savesTop).symm
  · exact NumDisjoint.within wx wy (foreign savesW he')
  · exact NumDisjoint.within wx wy (slotApart lim localsW localsTop)
  · exact NumDisjoint.within wx wy (slots lim lim' m8 m8' (fun h => nm (h ▸ mem)))
  · exact NumDisjoint.within wx wy (foreign (slotW lim) he')
  · exact (NumDisjoint.within wy wx (foreign localsW (sub e he))).symm
  · exact (NumDisjoint.within wy wx (foreign (slotW lim') (sub e he))).symm
  · have ne : e≠e' := fun h => ns (h ▸ he)
    exact NumDisjoint.within wx wy (lv.grantsApart r (sub e he) he' ne)

theorem Built.stores {sealed slots C} (h : Built p g sealed slots C m) {m' : KernelData} {W : List Range}
    (fr : KeptBytes m m' W) (fresh : ∀ w∈W, Fresh p g sealed slots w) : Built p g sealed slots C m' := by
  obtain ⟨sub,F,c,old⟩ := h
  exact ⟨sub,F,c.stores r lv fr (fun w hw => (fresh w hw).piece r lv)
    (fun x hx y hy => (old x hx).apart r lv sub (fresh y hy)),old⟩

/-- **Built content survives an internal malloc call** made from `m`. -/
theorem Built.call {sealed slots C} (h : Built p g sealed slots C m) {o : Out} {e : Grant}
    (keptCall : BytesKept m o.store (callKeep p)) (keptAllocs : BytesKept m o.store H.allocs) :
    Built p (g++[e]) sealed slots C o.store := by
  obtain ⟨sub,F,c,old⟩ := h
  exact ⟨fun d hd => List.mem_append_left _ (sub d hd),F,c.call r lv keptCall keptAllocs,old⟩

end

theorem Old.mono {p sealed sealed' slots slots' x} (h : Old p sealed slots x) (s1 : ∀ e∈sealed, e∈sealed')
    (s2 : ∀ o∈slots, o∈slots') : Old p sealed' slots' x := by
  rcases h with w|⟨off,mem,m8,lim,w⟩|⟨e,he,w⟩
  · exact .inl w
  · exact .inr (.inl ⟨off,s2 _ mem,m8,lim,w⟩)
  · exact .inr (.inr ⟨e,s1 _ he,w⟩)

/-- Add a content whose footprint is old for the extended seal and slot lists. -/
theorem Built.add {p g sealed sealed' slots slots' C D m} {G : List Range} (h : Built p g sealed slots C m)
    (d : Content p g G D m) (sub : ∀ e∈sealed', e∈g) (s1 : ∀ e∈sealed, e∈sealed') (s2 : ∀ o∈slots, o∈slots')
    (old : ∀ x∈G, Old p sealed' slots' x) : Built p g sealed' slots' (fun m => C m ∧ D m) m := by
  obtain ⟨_,F,c,oldF⟩ := h
  exact ⟨sub,F++G,c.add d.1 d.2.1 d.2.2,fun x hx => (List.mem_append.mp hx).elim
    (fun a => (oldF x a).mono s1 s2) (old x)⟩

theorem Built.holds {p g sealed slots C m} (h : Built p g sealed slots C m) : C m := h.2.choose_spec.1.1

end ProvableZdr.Llama2c.MapWeights
