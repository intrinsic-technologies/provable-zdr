import ProvableZdr.Mallocng.AllocSlot.RingReturn

/-! Record the rotations that precede selection. Each rotation changes one
class head in both the abstract ring list and the concrete context. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word ExecWithin AllInjective savedControls)

inductive HeadRotations (sc : Nat) : HeapState → KernelData → Nat → HeapState → KernelData → Prop where
  | done (H m) : HeadRotations sc H m 0 H m
  | step {H m a rest k H' m'} (ring : H.rings sc = a :: rest)
      (more : HeadRotations sc (H.setRing sc (rest ++ [a]))
        (memStore m (activeAddr sc) ((rest ++ [a]).headD 0)) k H' m') :
      HeadRotations sc H m (k + 1) H' m'

def RingTake (E : HeapEnv) (H : HeapState) (m : KernelData) (sc limit : Nat)
    (o : CFG.Output Value KernelData Reg.count) : Prop :=
  ∃ k ≤ limit, ∃ Y z y, HeadRotations sc H m k Y z ∧ y ∈ H.metas ∧ y.sc = sc ∧ y.avail = 0 ∧
    Y.active sc = y.addr ∧
    let i := (y.freed &&& actMask y).ctz.toNat
    o.store = activatedStore z y ∧ HeapInv E o.store (activatedHeap Y y) ∧
    word o.values 0 = BitVec.ofNat 64 i ∧ i ≤ y.activeIdx ∧ i ≤ y.lastIdx ∧
    ∀ t ∈ H.slots, t.owner = y.addr → t.idx ≠ i

theorem RingTake.mono {E H m sc n o n'} (h : RingTake E H m sc n o) (le : n ≤ n') :
    RingTake E H m sc n' o := by
  obtain ⟨k, hk, tail⟩ := h
  exact ⟨k, Nat.le_trans hk le, tail⟩

theorem RingTake.prepend {E H m sc n o a rest} (ring : H.rings sc = a :: rest)
    (h : RingTake E (H.setRing sc (rest ++ [a]))
      (memStore m (activeAddr sc) ((rest ++ [a]).headD 0)) sc n o) : RingTake E H m sc (n + 1) o := by
  obtain ⟨k, bound, Y, z, y, walk, facts⟩ := h
  exact ⟨k + 1, by omega, Y, z, y, .step ring walk, facts⟩

/-- Block 5 on a non-singleton ring performs at most one further head rotation. -/
theorem multi_from_test {E H g tail} (c : Call) (v : Regs) (m : KernelData)
    (inv : HeapInv E m H) (inj : AllInjective m) (member : g ∈ H.metas)
    (ring : H.rings g.sc = g.addr :: tail) (multi : tail ≠ []) (codeEq : E.code = code)
    (ptr : word v 6 = g.addr) (bits : word v 2 = g.freed.setWidth 64)
    (ctx : word v 15 = ctxAddr) (sc : word v 14 = BitVec.ofNat 64 g.sc)
    (empty : g.avail = 0) (freed : g.freed ≠ 0) (stack : SlotStack c H) (frame : SavedWords c m)
    (sp : word v 4 = c.rsp - 88) (ret : c.Returnable) (ctl : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin image 284 (blk 5 Fn.alloc_slot.b5 v m []) o ∧ c.Returns o ∧
      o.values[22] = v[22] ∧ RingTake E H m g.sc 1 o := by
  cases tail with
  | nil => exact (multi rfl).elim
  | cons a rest =>
    obtain ⟨_, x, hx, xa, clsX⟩ := inv.1.ringClass g.sc a (ring ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    subst a
    obtain ⟨o, run, returns, store, post, result, df, active, last, fresh⟩ :=
      ring_candidate_return c v m inv inj member hx ring codeEq ptr bits ctx sc empty freed stack frame sp ret ctl
    refine ⟨o, run, returns, df, ?_⟩
    by_cases cold : g.freed &&& actMask g = 0
    · simp only [ite_eq_left cold] at store post result active last fresh
      refine ⟨1, Nat.le_refl _, _, _, x, .step ring (.done _ _), hx, clsX, (inv.1.ringTail g.sc x.addr (by rw [ring]; exact List.mem_cons_self) x hx rfl).1, ?_,
        store, post, result, active, last, fresh⟩
      simp [HeapState.active, HeapState.setRing]
    · simp only [ite_eq_right cold] at store post result active last fresh
      refine ⟨0, by decide, H, m, g, .done _ _, member, rfl, empty, ?_, store, post, result, active, last, fresh⟩
      simp [HeapState.active, ring]

end ProvableZdr.Mallocng.AllocSlot
