import ProvableZdr.Mallocng.AllocSlot.RecursiveCallEntry
import ProvableZdr.Mallocng.AllocSlot.ParentLocal

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word KeptBytes AllInjective NumDisjoint Range Call)
open ProvableZdr.Llama2c.StackWords (slot)

structure RecursiveWindow (rsp : BitVec 64) : Prop where
  floor : 8≤rsp.toNat
  low : rsp.toNat+32≤Memory.userLimit

theorem RecursiveWindow.words {rsp : BitVec 64} (h : RecursiveWindow rsp) :
    (rsp-8).toNat=rsp.toNat-8 ∧ (rsp+16).toNat=rsp.toNat+16 ∧ (rsp+24).toNat=rsp.toNat+24 :=
  ⟨ProvableZdr.Llama2c.rsp_sub_toNat h.floor,toNat_add_ofNat h.low (by decide : 16<32),toNat_add_ofNat h.low (by decide : 24<32)⟩

theorem RecursiveWindow.site {v : Regs} (h : RecursiveWindow (word v 4)) {w : Range} (hw : w∈recursiveWrites v) :
    Within w (word v 4-8,40) := by
  obtain ⟨b,x,y⟩ := h.words
  have pos := h.floor
  simp only [recursiveWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> constructor <;> dsimp only <;> omega

/-- All three writes in block 101 leave the heap, live users, the outer saves
and the staged pointer pair intact. -/
theorem recursiveCall_frame {E H m} (c : Call) (v : Regs) (inv : HeapInv E m H) (inj : AllInjective m)
    (win : RecursiveWindow (word v 4)) (sp : word v 4=c.rsp-88) (depth : 88≤c.rsp.toNat)
    (saved : SavedWords c m) (paired : Readable m (word v 4) 16)
    (ctx : NumDisjoint (ctxAddr,ctxSize) (word v 4-8,40))
    (regions : ∀ r∈H.regions,NumDisjoint r.range (word v 4-8,40))
    (statics : ∀ f∈rodataFields++globalFields,NumDisjoint f.range (word v 4-8,40)) :
    let z := nestedCallMem v m
    HeapInv E z H ∧ AllInjective z ∧ BytesKept m z H.allocs ∧ SavedWords c z ∧
      memLoad z (word v 4) 128=memLoad m (word v 4) 128 := by
  intro z
  have k := recursiveCall_kept v m
  obtain ⟨b,x,y⟩ := win.words
  have floor := win.floor
  have low := win.low
  have bound {w : Range} (hw : w∈recursiveWrites v) : w.1.toNat+w.2≤Memory.userLimit := by
    have hi := (win.site hw).2
    dsimp only at hi
    omega
  obtain ⟨heap,users⟩ := localStore_preserve inv inj k (fun _ hw => bound hw)
    (fun _ hw => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (win.site hw) ctx)
    (fun _ hw r hr => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (win.site hw) (regions r hr))
    (fun _ hw f hf => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (win.site hw) (statics f hf))
  refine ⟨heap,inj.of_space k.space,users,saved.kept k ?_,k.load_disj inj paired.1 ?_⟩
  · intro i w hw
    have hi := (win.site hw).2
    have lim : 8*i.val≤48 := by have := i.isLt;omega
    have start : (slot c i).toNat=c.rsp.toNat-8*i.val := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
    have rsp : (word v 4).toNat=c.rsp.toNat-88 := sp ▸ ProvableZdr.Llama2c.rsp_sub_toNat depth
    apply inj.apart (saved.rd i).1 (bound hw)
    right;dsimp only at hi ⊢;omega
  · intro w hw
    refine ⟨bound hw,?_⟩
    simp only [recursiveWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · left;dsimp;omega
    · left;dsimp;omega
    · right;dsimp;omega

/-- Read back both spilled words and the return address at the recursive entry. -/
theorem recursiveCall_words (v : Regs) (m : KernelData) (inj : AllInjective m) (win : RecursiveWindow (word v 4))
    (cw : Writable image.code m (word v 4+24) 8) (sw : Writable image.code m (word v 4+16) 4)
    (pw : Writable image.code m (word v 4-8) 8) :
    let z := nestedCallMem v m
    memLoad z (word v 4+24) 64=word v 2 ∧ memLoad z (word v 4+16) 32=(word v 7).setWidth 32 ∧
      memLoad z (word v 4-8) 64=(0x4073cd:BitVec 64) := by
  intro z
  let x := word v 4+24
  let y := word v 4+16
  let b := word v 4-8
  let m1 := memStore m x (word v 2)
  let m2 := recursiveSpills v m
  have first : KeptBytes m m1 [(x,8)] := KeptBytes.store _ _ _
  have second : KeptBytes m1 m2 [(y,4)] := KeptBytes.store _ _ _
  have last : KeptBytes m2 z [(b,8)] := KeptBytes.store _ _ _
  have ⟨nb,ny,nx⟩ := win.words
  have clean := win.low
  have positive := win.floor
  have lx : x.toNat+8≤Memory.userLimit := by dsimp only [x];omega
  have ly : y.toNat+4≤Memory.userLimit := by dsimp only [y];omega
  have lb : b.toNat+8≤Memory.userLimit := by dsimp only [b];omega
  have after := second.trans last
  have xval : memLoad m1 x 64=word v 2 := memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ cw
  have yval : memLoad m2 y 32=(word v 7).setWidth 32 :=
    memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (first.writable sw)
  refine ⟨(after.load_disj (inj.of_space first.space) lx ?_).trans xval,
    (last.load_disj (inj.of_space (first.trans second).space) ly ?_).trans yval,
    memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ ((first.trans second).writable pw)⟩
  · intro w hw
    change w∈[(y,4),(b,8)] at hw
    rcases List.mem_cons.mp hw with rfl|tail
    · exact ⟨ly,.inr (by dsimp only [x,y];omega)⟩
    · obtain rfl := List.mem_singleton.mp tail;exact ⟨lb,.inr (by dsimp only [x,b];omega)⟩
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨lb,.inr (by dsimp only [y,b];omega)⟩

end ProvableZdr.Mallocng.AllocSlot
