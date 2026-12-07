import ProvableZdr.Mallocng.AllocSlot.Singleton
import ProvableZdr.Mallocng.AllocSlot.FastRun

/-! A singleton class ring with an available or freed slot always returns a
previously unused index. The three cases retain the exact memory writes and
abstract heap seen by the caller. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call ExecWithin AllInjective word)

/-- If all slots are active the active mask contains every freed bit. -/
theorem partial_of_cold {g : Meta} (ok : g.MasksOk) (freed : g.freed ≠ 0)
    (cold : g.freed &&& actMask g = 0) : g.activeIdx < g.lastIdx := by
  apply Nat.lt_of_le_of_ne ok.activeLe
  intro full
  have mask : g.activeMask = g.allMask := by simp only [Meta.activeMask, Meta.allMask, full]
  apply freed
  apply BitVec.eq_of_toNat_eq
  calc g.freed.toNat = g.freed.toNat &&& g.allMask := ok.freedIn.symm
    _ = (g.freed &&& actMask g).toNat := by rw [BitVec.toNat_and, actMask_toNat, mask]
    _ = _ := congrArg BitVec.toNat cold

/-- Exact store, heap and slot index on the three paths through try_avail. -/
def SingletonResult (c : Call) (H : HeapState) (g : Meta) (m : KernelData) (H' : HeapState) (i : Nat) : Prop :=
  let mask := g.avail - BitVec.twoPow 32 g.avail.ctz.toNat
  let z := memStore (saved c) (activeAddr g.sc) g.addr
  let z' := if g.freed = allMask32 g then memStore z (activeAddr g.sc) g.addr else z
  (m = memStore (saved c) (g.addr + 24) mask ∧ H' = H.updMetas (setAvail g.addr mask) ∧ i = g.avail.ctz.toNat) ∨
    (m = activatedStore z' g ∧ H' = activatedHeap H g ∧ i = (g.freed &&& actMask g).ctz.toNat) ∨
    ∃ j ≤ 168,
      let b := expandedByte g (g.activeIdx + 2 + j)
      let y := {g with activeByte := b}
      m = activatedStore (memStore z (g.group + 8) b) y ∧ H' = activatedHeap (activeState H g b) y ∧
        i = (g.freed &&& actMask y).ctz.toNat

theorem singleton_reuse {E H g} (c : Call) (inv : HeapInv E c.mem H) (inj : AllInjective c.mem)
    (member : g ∈ H.metas) (head : H.rings g.sc = [g.addr]) (arg : word c.args 7 = BitVec.ofNat 64 g.sc)
    (codeEq : E.code = code) (room : g.avail ≠ 0 ∨ g.freed ≠ 0) (stack : SlotStack c H) (ret : c.Returnable) :
    ∃ o H' i, ExecWithin image 4470 (blk 0 Fn.alloc_slot.b0 c.args c.mem []) o ∧ c.Returns o ∧
      HeapInv E o.store H' ∧ word o.values 0 = BitVec.ofNat 64 i ∧ o.values[22] = c.args[22] ∧
      i ≤ g.lastIdx ∧ (∀ t ∈ H.slots, t.owner = g.addr → t.idx ≠ i) ∧ SingletonResult c H g o.store H' i := by
  by_cases empty : g.avail = 0
  · have freed := room.resolve_left (fun nz => nz empty)
    by_cases cold : g.freed &&& actMask g = 0
    · have partialGroup := partial_of_cold (inv.1.metaOk g member).2.2.2.1 freed cold
      obtain ⟨o, j, cap, run, returns, store, post, index, df, _, bound, fresh⟩ :=
        singleton_entry c inv inj member head arg codeEq empty cold partialGroup stack ret
      exact ⟨o, _, _, run, returns, post, index, df, bound, fresh, .inr (.inr ⟨j, cap, store, rfl, rfl⟩)⟩
    · obtain ⟨o, run, returns, store, post, index, df, _, bound, fresh⟩ :=
        singleton_active_entry c inv inj member head arg codeEq empty cold stack ret
      exact ⟨o, _, _, run.mono (by decide), returns, post, index, df, bound, fresh, .inr (.inl ⟨store, rfl, rfl⟩)⟩
  · have cls := (inv.1.ringClass _ _ (head ▸ List.mem_cons_self)).1
    have active : H.active g.sc = g.addr := by simp [HeapState.active, head]
    obtain ⟨o, run, returns, index, df, store, post⟩ :=
      available_run c g.sc cls arg codeEq inv inj stack ret g member active empty
    have valid := available_index inv.1 member empty
    exact ⟨o, _, _, run.mono (by decide), returns, post, index, df, valid.2.1, valid.2.2.2, .inl ⟨store, rfl, rfl⟩⟩

end ProvableZdr.Mallocng.AllocSlot
