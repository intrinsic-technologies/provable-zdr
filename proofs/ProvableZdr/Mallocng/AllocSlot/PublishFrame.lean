import ProvableZdr.Mallocng.AllocSlot.MappedFrame
import ProvableZdr.Mallocng.AllocSlot.Epilogue
import ProvableZdr.Mallocng.AllocSlot.Stack

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (KeptBytes NumDisjoint Range AllInjective Call)
open ProvableZdr.Llama2c.StackWords

def mappedWrites (g : Meta) : List Range := [(g.addr+32,8),(ctxAddr+12,4)]++publishWrites g

theorem mappedPublish_kept (m : KernelData) (g : Meta) (pages : Nat) :
    KeptBytes m (publishedMem (mappedSetup m g.addr pages) g) (mappedWrites g) :=
  (mappedSetup_kept m g.addr pages).trans (published_kept _ g)

/-- All mapped construction writes lie inside the context after its first word,
or in one of the heap's regions. In particular they preserve the outer return
address, all six callee saves, and every foreign byte outside these ranges. -/
theorem mappedWrites_scope {E H m g} (inv : HeapInv E m H) (slot : AreaSlot H g.addr) (back : HasBacking H g)
    (code : E.code=image.code) (cls : g.sc<48) {w : Range} (hw : w∈mappedWrites g) :
    (Within w (ctxAddr,ctxSize) ∧ ctxAddr.toNat+8≤w.1.toNat) ∨ ∃ r∈H.regions,Within w r.range := by
  have area := back.initArea inv.1.layout inv.2.1 slot code
  obtain ⟨r,hr,_,part,_⟩ := inv.1.layout.slot_region slot
  have metaSite {u : Range} (inside : Within u (g.addr,40)) : ∃ r∈H.regions,Within u r.range :=
    ⟨r,hr,inside.trans part⟩
  rcases List.mem_append.mp hw with first|rest
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
    rcases first with rfl|rfl
    · exact .inr (metaSite (struct_sub area.metaR.1 (o:=32) (n:=8) (by decide)))
    · exact .inl ⟨(initContext_apart inv.1.layout 0 (by decide) (Or.inr rfl)).1,by decide⟩
  · rcases List.mem_append.mp rest with init|queue
    · rcases initWrites_sites area init with rfl|mw|gw
      · have off : (usageAddr g.sc).toNat=ctxAddr.toNat+464+8*g.sc := by
          rw [usageAddr,toNat_add_small (by rw [ctxAddr_toNat]; omega)]; omega
        exact .inl ⟨(initContext_apart inv.1.layout g.sc cls (Or.inl rfl)).1,by dsimp; omega⟩
      · exact .inr (metaSite mw)
      · obtain ⟨t,ht,_,group⟩ := back
        have header : Within (g.group,9) g.extent := ⟨Nat.le_refl _,by dsimp [Meta.extent]; omega⟩
        exact .inr ⟨t,ht,gw.trans (header.trans group)⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at queue
      rcases queue with rfl|rfl
      · exact .inr (metaSite ⟨Nat.le_refl _,by dsimp; omega⟩)
      · exact .inl ⟨activeAddr_within cls,by dsimp; rw [activeAddr_toNat cls,ctxAddr_toNat]; omega⟩

theorem mappedPublish_saved {E H m g c} (inv : HeapInv E m H) (inj : AllInjective m) (slot : AreaSlot H g.addr)
    (back : HasBacking H g) (code : E.code=image.code) (cls : g.sc<48) (pages : Nat) (stk : SlotStack c H)
    (saved : SavedWords c m) : SavedWords c (publishedMem (mappedSetup m g.addr pages) g) := by
  apply saved.kept (mappedPublish_kept m g pages)
  intro i w hw
  rcases mappedWrites_scope inv slot back code cls hw with ⟨win,offset⟩|⟨r,hr,win⟩
  · exact inj.apart (saved.rd i).1 (Nat.le_trans win.2 inv.2.1.ctxRW.1.1) (stk.ctxInterior win offset i).symm
  · exact inj.apart (saved.rd i).1 (Nat.le_trans win.2 (inv.1.regionsLow _ hr))
      (NumDisjoint.within win ⟨Nat.le_refl _,Nat.le_refl _⟩ (stk.regions r hr i)).symm

end ProvableZdr.Mallocng.AllocSlot
