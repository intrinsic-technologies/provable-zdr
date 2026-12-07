import ProvableZdr.Mallocng.AllocSlot.PartialReturn

/-! Ring and frame facts for following a singleton's link back to itself. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call NumDisjoint AllInjective KeptBytes)
open ProvableZdr.Llama2c.StackWords

theorem singleton_next {E H g} (wf : HeapWF E H) (member : g ∈ H.metas) (head : H.rings g.sc = [g.addr]) :
    g.next = g.addr := by
  obtain ⟨x, hx, atZero, _, next⟩ := wf.ringLinked g.sc 0 (by simp [head])
  have same : x = g := wf.layout.meta_unique member hx (by simpa [head] using atZero)
  subst x; simpa [head] using next

theorem cold_freed {E H g} (wf : HeapWF E H) (member : g ∈ H.metas)
    (noneActive : g.freed &&& actMask g = 0) (incomplete : g.activeIdx < g.lastIdx) :
    g.freed ≠ 0 ∧ g.freed ≠ allMask32 g := by
  obtain ⟨last, _, _, masks, _⟩ := wf.metaOk g member
  constructor
  · intro zero
    have found := masks.inactiveFreed g.lastIdx incomplete (Nat.le_refl _)
    rw [zero] at found; simp at found
  · intro full
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 0) noneActive
    change (g.freed &&& actMask g).getLsbD 0 = (0 : BitVec 32).getLsbD 0 at bit
    rw [BitVec.getLsbD_and, full, Ntf.allMask_bit g (Nat.zero_le _) last, actMask_getLsbD] at bit
    simp at bit

theorem sameHead_inv {E H m} {g : Meta} (inv : HeapInv E m H) (inj : AllInjective m)
    (head : H.rings g.sc = [g.addr]) :
    HeapInv E (memStore m (activeAddr g.sc) g.addr) H := by
  have cls := (inv.1.ringClass _ _ (head ▸ List.mem_cons_self)).1
  have unchanged : H.setRing g.sc (H.rings g.sc) = H := by
    have rings : (fun i => if i = g.sc then H.rings g.sc else H.rings i) = H.rings := by
      funext i; by_cases h : i = g.sc <;> simp [h]
    simp only [HeapState.setRing, rings]
  have mem := HeapMem.setActive inv.1.layout inv.2.1 inj cls (H.rings g.sc)
  rw [unchanged, head] at mem
  exact ⟨inv.1, mem, inv.2.2.of_kept (KeptBytes.store m (activeAddr g.sc) g.addr)⟩

theorem sameHead_saved {E H c m} (inv : HeapInv E m H) (inj : AllInjective m) (sc : Nat) (cls : sc < 48)
    (x : BitVec 64) (stack : SlotStack c H) (saved : SavedWords c m) :
    SavedWords c (memStore m (activeAddr sc) x) := by
  have off := activeAddr_within cls
  have low := ((inv.2.1.ctxRW.1).sub off.1 off.2).1
  refine saved.kept (KeptBytes.store m _ _) ?_
  intro i w hw; obtain rfl := List.mem_singleton.mp hw
  apply inj.apart (saved.rd i).1 low
  exact (stack.ctxInterior off (by rw [activeAddr_toNat cls, ctxAddr_toNat]; omega) i).symm

end ProvableZdr.Mallocng.AllocSlot
