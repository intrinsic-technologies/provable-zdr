import ProvableZdr.Mallocng.Free.Mask

/-! From validated masks, dispatch to the release helper or perform the fast mask store. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe AllInjective)

def fastCase (g : Meta) (idx : Nat) : Prop :=
  g.freed ≠ 0 ∧ selfMask idx + (g.freed ||| g.avail) ≠ allMask32 g

noncomputable abbrev markFreed (m : KernelData) (g : Meta) (idx : Nat) :=
  memStore m (g.addr + 28) (g.freed ||| selfMask idx)

theorem needLocks_zero {E H m} (inv : HeapInv E m H) :
    Readable m needLocksAddr 1 ∧ memLoad m needLocksAddr 8 = 0 :=
  inv.2.1.fields (⟨needLocksAddr,1,0⟩ : Field) (Ntf.static_mem_fields
    (List.mem_append_right _ (by simp [globalFields])))

theorem mask_dispatch {E H g s} (v : Regs) (m : KernelData) (inv : HeapInv E m H)
    (member : g ∈ H.metas) (geom : SlotGeom g s) (inj : AllInjective m) (code : E.code = image.code)
    (transit : ∀ x ∈ H.slots, x.owner = g.addr → x.idx ≠ s.idx)
    (addr : word v 3 = g.addr) (mask : word v 0 = (g.avail ||| g.freed).setWidth 64)
    (freed : word v 2 = g.freed.setWidth 64) (self : word v 6 = (selfMask s.idx).setWidth 64)
    (all : word v 7 = (allMask32 g).setWidth 64) :
    (fastCase g s.idx ∧ ∃ w, StepsLe image 20 (blk 17 Fn.__libc_free.b17 v m [])
        (blk 21 Fn.__libc_free.b21 w (markFreed m g s.idx) []) ∧ MaskFrame w = MaskFrame v ∧
        HeapInv E (markFreed m g s.idx) (H.updMetas (orMeta g s.idx))) ∨
    (¬ fastCase g s.idx ∧ ∃ w, StepsLe image 20 (blk 17 Fn.__libc_free.b17 v m [])
        (blk 29 Fn.__libc_free.b29 w m []) ∧ MaskFrame w = MaskFrame v) := by
  obtain ⟨a, step, fa, m0, m2, m6, m7⟩ := b17_step v m g freed
  by_cases z : g.freed = 0
  · rw [ite_eq_left z] at step
    exact .inr ⟨fun h => h.1 z, a, StepsLe.blockAt func_free step (by decide), fa⟩
  rw [ite_eq_right z] at step
  obtain ⟨b, test, fb, b2, b6⟩ := b18_step a m g s.idx
    ((congrArg (Value.get 64) m0).trans mask) ((congrArg (Value.get 64) m6).trans self)
    ((congrArg (Value.get 64) m7).trans all)
  by_cases full : selfMask s.idx + (g.freed ||| g.avail) = allMask32 g
  · rw [ite_eq_left full] at test
    exact .inr ⟨fun h => h.2 full, b, ((StepsLe.blockAt func_free step (n := 2) (by decide)).trans
      (StepsLe.blockAt func_free test (n := 4) (by decide))).mono (by decide), fb.trans fa⟩
  rw [ite_eq_right full] at test
  have locks := needLocks_zero inv
  have idx : s.idx < 32 := by have := geom.hdrIdx; omega
  obtain ⟨d, read, fd, bits⟩ := b19_unlocked b m g s
    ((congrArg (Value.get 64) (b6.trans m6)).trans self) ((congrArg (Value.get 64) (b2.trans m2)).trans freed)
    geom idx locks.1 locks.2
  have frame := fd.trans (fb.trans fa)
  obtain ⟨w, store, fw, after⟩ := b28_store d m ((congrArg Prod.fst frame).trans addr) bits member
    inv inj code geom.idxLe geom.availClear geom.freedClear transit z
  exact .inl ⟨⟨z,full⟩, w, ((StepsLe.blockAt func_free step (n := 2) (by decide)).trans
    ((StepsLe.blockAt func_free test (n := 4) (by decide)).trans ((StepsLe.blockAt func_free read (n := 6) (by decide)).trans
    (StepsLe.blockAt func_free store (n := 2) (by decide))))).mono (by decide), fw.trans frame, after⟩

end ProvableZdr.Mallocng.Free
