import ProvableZdr.Mallocng.AllocSlot.ParentLocal
import ProvableZdr.Mallocng.AllocSlot.ParentCapacity
import ProvableZdr.Mallocng.AllocSlot.NestedMarkArea

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word KeptBytes NumDisjoint Call AllInjective)

/-- State on both sides of the capacity spill at block 103. The 32-bit
write is above the 16-byte meta spill and below all six callee saves. -/
structure CapacityFrame (c : Call) (E : HeapEnv) (H : HeapState) (m z : KernelData)
    (rsp a : BitVec 64) (cls : Nat) : Prop where
  inv : HeapInv E z H
  inj : AllInjective z
  users : BytesKept m z H.allocs
  saved : SavedWords c z
  capR : Readable z (rsp+16) 4
  cap : memLoad z (rsp+16) 32=BitVec.ofNat 32 (parentCapacity cls)
  pairR : Readable z rsp 16
  pair : memLoad z rsp 128=pairOf a
  zero : memLoad z a 128=0

theorem capacity_frame {E H m a} (c : Call) (v : Regs) (cls : Nat) (inv : HeapInv E m H)
    (inj : AllInjective m) (issued : H.Issued a) (saved : SavedWords c m)
    (sp : word v 4=c.rsp-88) (room : 88≤c.rsp.toNat) (low : (word v 4).toNat+32≤Memory.userLimit)
    (rd : Readable m (word v 4+16) 4) (wr : Writable image.code m (word v 4+16) 4)
    (pairR : Readable m (word v 4) 16) (pair : memLoad m (word v 4) 128=pairOf a)
    (zero : memLoad m a 128=0) (ctx : NumDisjoint (ctxAddr,ctxSize) (word v 4,32))
    (regions : ∀ r∈H.regions,NumDisjoint r.range (word v 4,32))
    (statics : ∀ f∈rodataFields++globalFields,NumDisjoint f.range (word v 4,32)) :
    CapacityFrame c E H m (capacityStore v m cls) (word v 4) a cls := by
  let rsp := word v 4
  let x : ProvableZdr.Llama2c.Range := (rsp+16,4)
  let z := capacityStore v m cls
  have k : KeptBytes m z [x] := KeptBytes.store _ _ _
  have at16 : (rsp+16).toNat=rsp.toNat+16 := toNat_add_ofNat low (by decide : 16<32)
  have win : Within x (rsp,32) := by constructor <;> dsimp only [x] <;> omega
  have bound (w) (hw : w∈[x]) : w.1.toNat+w.2≤Memory.userLimit := by obtain rfl := List.mem_singleton.mp hw;exact rd.1
  have site (w) (hw : w∈[x]) : Within w (rsp,32) := (List.mem_singleton.mp hw) ▸ win
  obtain ⟨keep,bytes⟩ := localStore_preserve inv inj k bound
    (fun w hw => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (site w hw) ctx)
    (fun w hw r hr => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (site w hw) (regions r hr))
    (fun w hw f hf => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (site w hw) (statics f hf))
  have al := localStore_saved room saved inj k bound (fun w hw => sp ▸ site w hw)
  have savedPair : memLoad z rsp 128=pairOf a := by
    refine (k.load_disj inj pairR.1 ?_).trans pair
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨rd.1,.inl (by dsimp only [x];omega)⟩
  obtain ⟨area,ha,j,hj,offset,_⟩ := issued
  obtain ⟨r,hr,rw,part,_⟩ := inv.1.layout.slot_region (show AreaSlot H a from ⟨area,ha,j,hj,offset⟩)
  have metaHead : Within (a,16) (a,40) := ⟨Nat.le_refl _,by dsimp;omega⟩
  have locate := metaHead.trans part
  have keepZero : memLoad z a 128=0 := by
    refine (k.load_disj inj (Nat.le_trans locate.2 (inv.1.regionsLow _ hr)) ?_).trans zero
    intro w hw
    exact ⟨bound w hw,NumDisjoint.within locate (site w hw) (regions r hr)⟩
  exact ⟨keep,inj.of_space k.space,bytes,al,k.readable rd,memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ wr,
    k.readable pairR,savedPair,keepZero⟩

end ProvableZdr.Mallocng.AllocSlot
