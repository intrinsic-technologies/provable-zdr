import ProvableZdr.Mallocng.Public.SlotFootprint

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot save_kept)
open AllocSlot (saved spills SavedWords)

/-- Transport the public allocation observations through a finite list of
writes to the inner stack, the malloc context and allocator-owned metadata. -/
theorem slot_memory {c m H W} (hp : HeapPre c c.call.args c.call.mem)
    (inv : HeapInv c.E m H) (regions : H.regions=c.H.regions)
    (allocs : H.allocs=c.H.allocs) (base : H.dataBase=c.H.dataBase)
    (kb : KeptBytes (saved c.call) m W) (sites : ∀ w∈W, SlotWrite c 48 w) : MemoryState c m H := by
  have original := SavedWords.prologue c.call (stack_words hp 6 (by decide))
  have prologue := save_kept c.call (spills c.call) c.call.mem
  have inj := hp.inj.of_space prologue.space
  have same (r : Range) : Within r r := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have foot := original.kept kb (by
    intro i w hw
    have low := hp.stack.1
    have hi := i.isLt
    have pos : (slot c.call i).toNat=c.call.rsp.toNat-8*i.val :=
      ProvableZdr.Llama2c.rsp_sub_toNat (by unfold stackScratch at low; omega)
    rcases sites w hw with stk|ctx|heap
    · have bound := Nat.le_trans (stk.sub hp).2 hp.stack.2.1.1
      obtain ⟨k,hk,dist,addr⟩ := stk
      apply inj.apart (original.rd i).1 bound
      right; change w.1.toNat+w.2≤(slot c.call i).toNat
      rw [addr,pos,ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans hk low)]; omega
    · have apart : NumDisjoint (slot c.call i,8) (ctxAddr,ctxSize) := by
        by_cases zero : i=0
        · subst i; simpa [slot] using (hp.scratchApart (c.call.rsp,8) (by simp)).1
        · exact NumDisjoint.within (slotInside hp i zero) (same _) ((hp.scratchApart _ (by simp [scratch])).1)
      exact inj.apart (original.rd i).1 (Nat.le_trans ctx.2 hp.inv.2.1.ctxRW.1.1)
        (NumDisjoint.within (same _) ctx apart)
    · obtain ⟨r,hr,_,sub⟩ := heap.region
      exact inj.apart (original.rd i).1 (Nat.le_trans sub.2 (hp.inv.1.regionsLow r hr))
        (NumDisjoint.within (same _) sub (savedRegions hp r hr i).symm))
  have touches : ∀ w ∈ ProvableZdr.Llama2c.StackWords.ranges c.call (spills c.call) ++ W, LocalWrite c stackScratch w := by
    intro w hw
    rcases List.mem_append.mp (show w ∈ ProvableZdr.Llama2c.StackWords.ranges c.call (spills c.call) ++ W from hw) with h|h
    · exact .inl (saved_sites hp h)
    · exact (sites w h).localWrite hp
  have all := prologue.trans kb
  obtain ⟨err,keep,frame,anchors,users⟩ := hp.localEffects regions all touches
  exact ⟨inv,hp.inj.of_space all.space,err,hp.sys.of_kept all,frame,keep,users,allocs,base,anchors,foot⟩

end ProvableZdr.Mallocng.Malloc.Public
