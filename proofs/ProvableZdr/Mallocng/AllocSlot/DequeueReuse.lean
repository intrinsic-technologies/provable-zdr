import ProvableZdr.Mallocng.AllocSlot.DequeueEntry
import ProvableZdr.Mallocng.AllocSlot.MultiReuse
import ProvableZdr.Mallocng.AllocSlot.SingleReuse

/-! The complete exhausted-head path when at least one group remains. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call ExecWithin AllInjective)

/-- The store and heap produced by activating a remaining group. Expansion changes
the active-index byte before activation. In both cases the return index is vacant. -/
def ActivatedTake (E : HeapEnv) (H : HeapState) (g : Meta) (m : KernelData)
    (o : CFG.Output Value KernelData Reg.count) : Prop :=
  let i := (g.freed &&& actMask g).ctz.toNat
  o.store = activatedStore m g ∧ HeapInv E o.store (activatedHeap H g) ∧
    word o.values 0 = BitVec.ofNat 64 i ∧ i ≤ g.activeIdx ∧ i ≤ g.lastIdx ∧
    ∀ t ∈ H.slots, t.owner = g.addr → t.idx ≠ i

/-- Exact outcome of a nonempty ring after removing its head. The heap and
store parameters are the state just after the unlink. -/
def DequeueTake (E : HeapEnv) (H : HeapState) (m : KernelData) (sc : Nat)
    (o : CFG.Output Value KernelData Reg.count) : Prop :=
  RingTake E H m sc 2 o ∨ ∃ x ∈ H.metas, H.rings sc = [x.addr] ∧ x.sc = sc ∧ x.avail = 0 ∧
    (ActivatedTake E H x (if x.freed = allMask32 x then memStore m (activeAddr sc) x.addr else m) o ∨
      ∃ j ≤ 168, let b := expandedByte x (x.activeIdx + 2 + j)
        ActivatedTake E (activeState H x b) {x with activeByte := b} (memStore m (x.group + 8) b) o)

/-- From normal entry an exhausted head with a successor returns an unoccupied
index from a remaining group. The real execution restores the caller and DF. -/
theorem exhausted_reuse {E H g a rest} (c : Call) (inv : HeapInv E c.mem H) (inj : AllInjective c.mem)
    (hg : g ∈ H.metas) (head : H.rings g.sc = g.addr :: a :: rest)
    (arg : word c.args 7 = BitVec.ofNat 64 g.sc) (codeEq : E.code = code)
    (avail : g.avail = 0) (freed : g.freed = 0) (stack : SlotStack c H) (ret : c.Returnable) :
    ∃ o, ExecWithin image 4528 (blk 0 Fn.alloc_slot.b0 c.args c.mem []) o ∧ c.Returns o ∧
      o.values[22] = c.args[22] ∧ DequeueTake E (dequeueState H g) (dequeuedStore (saved c) g) g.sc o := by
  let H' := dequeueState H g
  let z := dequeuedStore (saved c) g
  have nextOn : a ∈ (H.rings g.sc).tail := by rw [head]; exact List.mem_cons_self
  obtain ⟨_, x, hx, xa, cls⟩ := inv.1.ringClass _ _ (List.mem_of_mem_tail nextOn)
  have nz : a ≠ 0 := xa ▸ inv.1.layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hx))
  let y := dequeueMeta g x
  have sh : SameShape x y := dequeueMeta_shape g x
  have masks := dequeueMeta_masks g x
  have addr : y.addr = a := sh.addr.trans xa
  have classEq : y.sc = g.sc := sh.sc.trans cls
  have member : y ∈ H'.metas := List.mem_map_of_mem hx
  obtain ⟨xEmpty, xFreed⟩ := inv.1.ringTail _ _ nextOn x hx xa
  have empty : y.avail = 0 := masks.1.trans xEmpty
  have available : y.freed ≠ 0 := masks.2 ▸ xFreed
  have ring : H'.rings y.sc = y.addr :: rest := by simp [H', dequeueState, HeapState.setRing,
    HeapState.updMetas, classEq, head, addr]
  have stack' : SlotStack c H' := ⟨stack.room, stack.depth, stack.align, stack.ctx, stack.regions, stack.statics⟩
  obtain ⟨v, entryPath, ptr, regs, post, inj', frame⟩ := exhausted_entry c [] inv inj hg head arg codeEq avail freed stack
  change Llama2c.StepsLe image 120 _ (if a = 0 then blk 131 Fn.alloc_slot.b131 v z [] else blk 4 Fn.alloc_slot.b4 v z []) at entryPath
  rw [ite_eq_right nz] at entryPath
  have owner := (ptr nz).trans addr.symm
  have sc : word v 14 = BitVec.ofNat 64 y.sc := classEq ▸ regs.class14
  cases rest with
  | cons b tail =>
    obtain ⟨o, suffix, returns, df, taken⟩ := multi_from_mask c v z post inj' member ring (by simp) codeEq
      owner regs.context sc empty available stack' frame regs.stack ret regs.controls
    rw [classEq] at taken
    exact ⟨o, (entryPath.exec suffix).mono (by decide), returns, df.trans regs.df, .inl taken⟩
  | nil =>
    have singleton : H'.rings g.sc = [y.addr] := classEq ▸ ring
    have finish {o} (timed : ExecWithin image 4408 (blk 4 Fn.alloc_slot.b4 v z []) o) (returns : c.Returns o)
        (df : o.values[22] = v[22]) (result :
          ActivatedTake E H' y (if y.freed = allMask32 y then memStore z (activeAddr y.sc) y.addr else z) o ∨
          ∃ j ≤ 168, let b := expandedByte y (y.activeIdx + 2 + j)
            ActivatedTake E (activeState H' y b) {y with activeByte := b} (memStore z (y.group + 8) b) o) :
        ∃ o, ExecWithin image 4528 (blk 0 Fn.alloc_slot.b0 c.args c.mem []) o ∧ c.Returns o ∧
          o.values[22] = c.args[22] ∧ DequeueTake E H' z g.sc o := by
      rw [classEq] at result
      exact ⟨o, entryPath.exec timed, returns, df.trans regs.df, .inr ⟨y, member, singleton, classEq, empty, result⟩⟩
    by_cases cold : y.freed &&& actMask y = 0
    · have partialGroup := partial_of_cold (post.1.metaOk y member).2.2.2.1 available cold
      obtain ⟨o, j, bound, timed, returns, store, invariant, index, df, active, last, fresh⟩ :=
        singleton_cold_return c v z post inj' member ring codeEq empty cold partialGroup stack' frame
          owner regs.context regs.stack ret regs.controls
      exact finish timed returns df (.inr ⟨j, bound, store, invariant, index, active, last, fresh⟩)
    · obtain ⟨w, test, invW, injW, frameW, ownerW, bits, ctxW, spW, ctlW, dfW⟩ :=
        singleton_mask_test c v z post inj' member ring codeEq stack' frame owner sc regs.context regs.stack regs.controls
      obtain ⟨o, suffix, returns, store, invariant, index, df, active, last, fresh⟩ :=
        singleton_warm_return c w _ invW injW member ring codeEq empty cold stack' frameW ownerW bits ctxW spW ret ctlW
      exact finish ((test.exec suffix).mono (by decide)) returns (df.trans dfW)
        (.inl ⟨store, invariant, index, active, last, fresh⟩)

end ProvableZdr.Mallocng.AllocSlot
