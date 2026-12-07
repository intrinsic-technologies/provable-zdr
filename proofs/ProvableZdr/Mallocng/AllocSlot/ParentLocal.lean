import ProvableZdr.Mallocng.AllocSlot.Stack
import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Mallocng.AllocSlot.Epilogue

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes Range Call)
open ProvableZdr.Llama2c.StackWords (slot)

/-- Local spill writes separated from every region, the context and the static fields
preserve both the concrete heap and the contents of old allocations. -/
theorem localStore_preserve {E H m z W} (inv : HeapInv E m H) (inj : AllInjective m) (k : KeptBytes m z W)
    (lo : ∀ w∈W,w.1.toNat+w.2≤Memory.userLimit)
    (ctx : ∀ w∈W,NumDisjoint (ctxAddr,ctxSize) w)
    (rgn : ∀ w∈W,∀ r∈H.regions,NumDisjoint r.range w)
    (stat : ∀ w∈W,∀ f∈rodataFields++globalFields,NumDisjoint f.range w) :
    HeapInv E z H ∧ BytesKept m z H.allocs := by
  have fields (w : Range) (hw : w∈W) (f : Field) (hf : f∈H.fields) : NumDisjoint f.range w := by
    rcases fields_withCtx' (H:=H) H.ctx (Or.inl rfl) hf with c | other
    · exact NumDisjoint.within (ctxField_within c) ⟨Nat.le_refl _,Nat.le_refl _⟩ (ctx w hw)
    · exact AM.fields_apart_of inv.1.layout (rgn w hw) (stat w hw) other
  refine ⟨⟨inv.1,inv.2.1.frame inj k (fun w hw => ⟨lo w hw,fields w hw⟩),inv.2.2.of_kept k⟩,?_⟩
  intro a ha j hj
  obtain ⟨r,hr,_,part⟩ := inv.1.allocsGroup a ha
  have inHeap : Within a r.range := part
  have al := Nat.le_trans part.2 (inv.1.regionsLow r hr)
  have pos := toNat_add_ofNat al hj
  have byte : Within (a.1+BitVec.ofNat 64 j,1) a := ⟨by dsimp only;omega,by dsimp only;omega⟩
  apply k.bytes _ (by omega)
  intro w hw
  exact inj.apart (by omega) (lo w hw) (NumDisjoint.within (byte.trans inHeap) ⟨Nat.le_refl _,Nat.le_refl _⟩ (rgn w hw r hr))

/-- The spill words in the first 32 bytes of the 88-byte frame end below every
callee save and the outer return address. -/
theorem localStore_saved {c : Call} {m z W} (stk : 88≤c.rsp.toNat)
    (saved : SavedWords c m) (inj : AllInjective m) (k : KeptBytes m z W)
    (low : ∀ w∈W,w.1.toNat+w.2≤Memory.userLimit)
    (locals : ∀ w∈W,Within w (c.rsp-88,32)) : SavedWords c z := by
  refine saved.kept k ?_
  intro i w hw
  have le : 8*i.val≤48 := by have := i.isLt; omega
  have p : (slot c i).toNat=c.rsp.toNat-8*i.val := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have base := ProvableZdr.Llama2c.rsp_sub_toNat (a:=c.rsp) (k:=88) stk
  have hi := (locals w hw).2
  apply inj.apart (saved.rd i).1 (low w hw)
  right
  dsimp only at hi ⊢
  change (c.rsp-88).toNat=c.rsp.toNat-88 at base
  rw [base] at hi
  omega

end ProvableZdr.Mallocng.AllocSlot
