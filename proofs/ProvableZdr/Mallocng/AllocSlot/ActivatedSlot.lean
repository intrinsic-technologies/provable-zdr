import ProvableZdr.Mallocng.AllocSlot.Bounce
import ProvableZdr.Mallocng.AllocSlot.Select

/-! From a group ready for activation through the common slot-selection epilogue. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word AllInjective KeptBytes Range savedControls)

def activatedStore (m : KernelData) (g : Meta) : KernelData :=
  memStore (bounceMem (activationMem m g) g.sc) (g.addr + 24) (remainingAvail (activateMeta g.addr g))

def activatedHeap (H : HeapState) (g : Meta) : HeapState :=
  (H.updMetas (activateMeta g.addr)).updMetas (setAvail g.addr (remainingAvail (activateMeta g.addr g)))

/-- Between activation and the epilogue, the two meta masks and the optional
bounce-counter byte are the only possible writes. -/
theorem activatedStore_kept (m : KernelData) (g : Meta) :
    KeptBytes m (activatedStore m g) [(g.addr + 28, 4), (g.addr + 24, 4),
      (ctxAddr + BitVec.ofNat 64 (bounceOffset g.sc), 1), (g.addr + 24, 4)] := by
  let a := ctxAddr + BitVec.ofNat 64 (bounceOffset g.sc)
  let u := activationMem m g
  have masks : KeptBytes m u [(g.addr + 28, 4), (g.addr + 24, 4)] :=
    (KeptBytes.store m (g.addr + 28) (g.freed &&& ~~~actMask g)).trans
      (KeptBytes.store _ (g.addr + 24) (g.freed &&& actMask g))
  have counter : KeptBytes u (bounceMem u g.sc) [(a, 1)] := by
    simp only [bounceMem]
    split
    · exact KeptBytes.store _ _ _
    · exact KeptBytes.refl _ _
  exact (masks.trans counter).trans (KeptBytes.store _ _ _)

/-- Activating the empty ring head reaches the epilogue with the index of an
unoccupied active slot in RAX. Its two mask writes, optional counter update and slot
selection preserve the heap invariant, stack pointer, direction flag and controls. -/
theorem activated_slot_run {E H g} (entry : ActivationEntry) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (inv : HeapInv E m H) (inj : AllInjective m) (member : g ∈ H.metas) {rest} (head : H.rings g.sc = g.addr :: rest)
    (codeEq : E.code = code) (ctx : word v 15 = ctxAddr) (owner : entry.owner v = g.addr)
    (empty : g.avail = 0) (ok : g.freed &&& actMask g ≠ 0) :
    let i := (g.freed &&& actMask g).ctz.toNat
    ∃ w, StepsLe image 212 (entry.thread v m s) (blk 33 Fn.alloc_slot.b33 w (activatedStore m g) s) ∧
      HeapInv E (activatedStore m g) (activatedHeap H g) ∧ word w 0 = BitVec.ofNat 64 i ∧
      i ≤ g.activeIdx ∧ i ≤ g.lastIdx ∧ (∀ t ∈ H.slots, t.owner = g.addr → t.idx ≠ i) ∧
      word w 4 = word v 4 ∧ w[22] = v[22] ∧ savedControls w = savedControls v := by
  let y := activateMeta g.addr g
  let Y := H.updMetas (activateMeta g.addr)
  let z := activationMem m g
  have shape := activateMeta_shape g.addr g
  have haddr : y.addr = g.addr := shape.addr
  have cls : g.sc < 48 := (inv.1.ringClass _ _ (head ▸ List.mem_cons_self)).1
  have hy : y ∈ Y.metas := List.mem_map_of_mem member
  have ha : y.avail = g.freed &&& actMask g := by simp [y, activateMeta]
  obtain ⟨a, run, inv', inj', owner', bits, ka⟩ := activation_run_inv entry v m s inv inj member head codeEq owner empty ok
  have nz : y.avail ≠ 0 := ha ▸ ok
  obtain ⟨act, last, _, unused⟩ := available_index inv'.1 hy nz
  have keep15 : a[15] = v[15] := by apply ka <;> decide
  obtain ⟨p, decay, inv'', inj'', ptr, kp⟩ := bounce_run a z s inv' inj' hy (shape.sc ▸ cls) codeEq
    ((congrArg (Value.get 64) keep15).trans ctx) (haddr ▸ owner')
  have maskReg : (word p 0).setWidth 32 = y.avail := by
    have reg : p[0] = a[0] := by apply kp <;> decide
    rw [word, reg]
    change (word a 0).setWidth 32 = y.avail
    rw [bits, ha]; exact setWidth_32 _
  obtain ⟨w, selection, post, index, kw⟩ := select_run p _ s inv'' inj'' hy codeEq ptr maskReg nz
  have joined := (run.trans decay).trans selection
  rw [show y.sc = g.sc from shape.sc, haddr] at joined post
  have same (i : Nat) (hi : i = 4 ∨ i = 22 ∨ i = 39 ∨ i = 53) :
      w[i]'(by rcases hi with rfl | rfl | rfl | rfl <;> decide) =
        v[i]'(by rcases hi with rfl | rfl | rfl | rfl <;> decide) := by
    rcases hi with rfl | rfl | rfl | rfl <;> rw [kw, kp, ka] <;> decide
  exact ⟨w, joined, post, ha ▸ index, ha ▸ shape.activeIdx ▸ act, ha ▸ shape.lastIdx ▸ last,
    ha ▸ haddr ▸ unused, congrArg (Value.get 64) (same 4 (by decide)), same 22 (by decide),
    by unfold savedControls; rw [same 53 (by decide), same 39 (by decide)]⟩

end ProvableZdr.Mallocng.AllocSlot
