import ProvableZdr.Mallocng.AllocSlot.ActivateWF
import ProvableZdr.Llama2c.Img.Evals177

/-! The decay of the class-specific bounce counter between activation and slot selection. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)

def BounceKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 1 → i ≠ 2 → i ≠ 16 → i ≠ 19 → w[i] = v[i]

private theorem BounceKeeps.trans {v w z} (h : BounceKeeps v w) (j : BounceKeeps w z) : BounceKeeps v z :=
  fun i hi h1 h2 h16 h19 => (j i hi h1 h2 h16 h19).trans (h i hi h1 h2 h16 h19)

def bounceOffset (sc : Nat) : Nat := 0x370 + (sc - 7)

private theorem bounceTest : ∀ sc, sc < 48 →
    let x := (BitVec.ofNat 64 sc - 7).setWidth 32
    ((cmpSpec x 31).CF || (cmpSpec x 31).ZF) = decide (7 ≤ sc ∧ sc ≤ 38) := by decide +kernel

private theorem bounceOffset_word : ∀ sc, sc < 48 → 7 ≤ sc →
    BitVec.signExtend 64 ((BitVec.ofNat 64 sc).setWidth 32 - 7) = BitVec.ofNat 64 (sc - 7) := by decide +kernel

private theorem bounceAddr_eq : ∀ sc, sc < 48 →
    ctxAddr + BitVec.ofNat 64 (sc - 7) + 880 = ctxAddr + BitVec.ofNat 64 (bounceOffset sc) := by decide +kernel

private theorem b29_class {E H g} (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (mem : HeapMem E m H)
    (member : g ∈ H.metas) (cls : g.sc < 48) (owner : word v 6 = g.addr) :
    ∃ w, (blk 29 Fn.alloc_slot.b29 v m s).blockStep image = .next
      (if 7 ≤ g.sc ∧ g.sc ≤ 38 then blk 15 Fn.alloc_slot.b15 w m s else blk 30 Fn.alloc_slot.b30 w m s) ∧
      word w 2 = BitVec.ofNat 64 g.sc ∧ BounceKeeps v w := by
  obtain ⟨read, value⟩ : Readable m (g.addr + 32) 2 ∧ memLoad m (g.addr + 32) 16 = g.word.setWidth 16 :=
    mem.fields ⟨g.addr + 32, 2, g.word⟩ (HeapState.mem_fields_meta member (by simp [HeapState.metaFieldsOf]))
  have classBits :
      ((mergeGPR 16 ((g.word.setWidth 16) >>> 6) ((g.word.setWidth 16).setWidth 64)).setWidth 32 &&& 63).setWidth 64 =
        BitVec.ofNat 64 g.sc := by simpa [Meta.sc] using GetMeta.sc_bits g.word
  change Value.get 64 v[6] = _ at owner
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b29_eval]
  simp only [owner, read, value, classBits, bounceTest g.sc cls, ↓reduceIte]
  by_cases mid : 7 ≤ g.sc ∧ g.sc ≤ 38
  all_goals
    first
    | simp only [decide_eq_true mid, ite_eq_left mid, ↓reduceIte]
    | simp only [decide_eq_false mid, Bool.false_eq_true, ite_eq_right mid, ↓reduceIte]
    refine ⟨?_, ?step, ?sc, ?keep⟩
    case step => alloc_slot_jump
    case sc => exact BitVec.setWidth_eq _
    case keep => alloc_slot_regs

private theorem b15_byte (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc : Nat)
    (cls : sc < 48) (lo : 7 ≤ sc) (ctx : word v 15 = ctxAddr) (classReg : word v 2 = BitVec.ofNat 64 sc)
    (b : BitVec 8) (rd : Readable m (ctxAddr + BitVec.ofNat 64 (bounceOffset sc)) 1)
    (loaded : memLoad m (ctxAddr + BitVec.ofNat 64 (bounceOffset sc)) 8 = b) :
    ∃ w, (blk 15 Fn.alloc_slot.b15 v m s).blockStep image = .next
      (if b = 0 then blk 30 Fn.alloc_slot.b30 w m s else blk 16 Fn.alloc_slot.b16 w m s) ∧
      word w 1 = b.setWidth 64 ∧ word w 2 = BitVec.ofNat 64 (sc - 7) ∧ BounceKeeps v w := by
  change Value.get 64 v[15] = _ at ctx
  change Value.get 64 v[2] = _ at classReg
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b15_eval]
  have flag : (testFlags (b &&& b)).ZF.getD false = decide (b = 0) := by
    change (b &&& b == 0) = decide (b = 0)
    rw [BitVec.and_self]
    exact Bool.eq_iff_iff.mpr (by simp)
  simp only [ctx, classReg, bounceOffset_word sc cls lo, bounceAddr_eq sc cls, rd, loaded, flag, ↓reduceIte]
  by_cases z : b = 0
  all_goals
    simp only [z, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?byte, ?idx, ?keep⟩
    case step => alloc_slot_jump
    case byte => exact BitVec.setWidth_eq _
    case idx => exact BitVec.setWidth_eq _
    case keep => alloc_slot_regs

private theorem b16_dec (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (sc : Nat)
    (cls : sc < 48) (ctx : word v 15 = ctxAddr) (index : word v 2 = BitVec.ofNat 64 (sc - 7))
    (b : BitVec 8) (val : word v 1 = b.setWidth 64)
    (wr : Writable image.code m (ctxAddr + BitVec.ofNat 64 (bounceOffset sc)) 1) :
    ∃ w, (blk 16 Fn.alloc_slot.b16 v m s).blockStep image = .next
      (blk 30 Fn.alloc_slot.b30 w (memStore m (ctxAddr + BitVec.ofNat 64 (bounceOffset sc)) (b - 1)) s) ∧
      BounceKeeps v w := by
  change Value.get 64 v[15] = _ at ctx
  change Value.get 64 v[2] = _ at index
  change Value.get 64 v[1] = _ at val
  have dec : ((b.setWidth 64).setWidth 32 - 1).setWidth 8 = b - 1 := by
    exact (by decide +kernel : ∀ x : BitVec 8, ((x.setWidth 64).setWidth 32 - 1).setWidth 8 = x - 1) b
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b16_eval]
  simp only [ctx, index, val, bounceAddr_eq sc cls, dec, wr, ↓reduceIte]
  refine ⟨?_, ?step, ?keep⟩
  case step => alloc_slot_jump
  case keep => alloc_slot_regs

private theorem b30_owner (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 30 Fn.alloc_slot.b30 v m s).blockStep image = .next (blk 31 Fn.alloc_slot.b31 w m s) ∧
      word w 2 = word v 6 ∧ BounceKeeps v w := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b30_eval]
  refine ⟨?_, ?step, ?own, ?keep⟩
  case step => alloc_slot_jump
  case own => exact BitVec.setWidth_eq _
  case keep => alloc_slot_regs

/-- Exact effect of `decay_bounces` on the unpinned context byte. -/
def bounceMem (m : KernelData) (sc : Nat) : KernelData :=
  let addr := ctxAddr + BitVec.ofNat 64 (bounceOffset sc)
  let b := memLoad m addr 8
  if (7 ≤ sc ∧ sc ≤ 38) ∧ b ≠ 0 then memStore m addr (b - 1) else m

/-- From the activated mask, decay finishes at the shared selection block. The only
possible write decrements the nonzero counter of a size class between 7 and 38. -/
theorem bounce_run {E H g} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (inv : HeapInv E m H) (inj : ProvableZdr.Llama2c.AllInjective m) (member : g ∈ H.metas) (cls : g.sc < 48)
    (codeEq : E.code = code) (ctx : word v 15 = ctxAddr) (owner : word v 6 = g.addr) :
    ∃ w, StepsLe image 80 (blk 29 Fn.alloc_slot.b29 v m s) (blk 31 Fn.alloc_slot.b31 w (bounceMem m g.sc) s) ∧
      HeapInv E (bounceMem m g.sc) H ∧ ProvableZdr.Llama2c.AllInjective (bounceMem m g.sc) ∧
      word w 2 = g.addr ∧ BounceKeeps v w := by
  let sc := g.sc
  let a := ctxAddr + BitVec.ofNat 64 (bounceOffset sc)
  let b := memLoad m a 8
  obtain ⟨u, step29, classReg, k29⟩ := b29_class v m s inv.2.1 member cls owner
  have finish (z : KernelData) (p : Regs) (n : Nat) (bound : n + 4 ≤ 80)
      (path : StepsLe image n (blk 29 Fn.alloc_slot.b29 v m s) (blk 30 Fn.alloc_slot.b30 p z s))
      (eq : z = bounceMem m sc) (post : HeapInv E z H) (inj' : ProvableZdr.Llama2c.AllInjective z) (kept : BounceKeeps v p) :
      ∃ w, StepsLe image 80 (blk 29 Fn.alloc_slot.b29 v m s) (blk 31 Fn.alloc_slot.b31 w (bounceMem m sc) s) ∧
        HeapInv E (bounceMem m sc) H ∧ ProvableZdr.Llama2c.AllInjective (bounceMem m sc) ∧
        word w 2 = g.addr ∧ BounceKeeps v w := by
    obtain ⟨w, last, ptr, kw⟩ := b30_owner p z s
    have ptr' : word p 6 = word v 6 := congrArg (Value.get 64) (kept 6 (by decide) (by decide) (by decide) (by decide) (by decide))
    exact ⟨w, eq ▸ (path.trans (StepsLe.blockAt (n := 4) func_alloc_slot last (by decide))).mono bound,
      eq ▸ post, eq ▸ inj', ptr.trans (ptr'.trans owner), kept.trans kw⟩
  by_cases mid : 7 ≤ sc ∧ sc ≤ 38
  · rw [ite_eq_left mid] at step29
    have hlow : 0x1d0 ≤ bounceOffset sc := by unfold bounceOffset; omega
    have high : bounceOffset sc + 1 ≤ 0x398 := by unfold bounceOffset; omega
    have addrNat : a.toNat = ctxAddr.toNat + bounceOffset sc := toNat_add_small (by rw [ctxAddr_toNat]; omega)
    have inCtx : Within (a, 1) (ctxAddr, ctxSize) := by unfold Within; dsimp only; rw [addrNat]; unfold ctxSize; omega
    have ku : word u 15 = ctxAddr := (congrArg (Value.get 64) (k29 15 (by decide) (by decide) (by decide) (by decide) (by decide))).trans ctx
    obtain ⟨t, step15, byte, offset, k15⟩ := b15_byte u m s sc cls mid.1 ku classReg b
      (inv.2.1.ctxRW.1.sub inCtx.1 inCtx.2) rfl
    have path29 := StepsLe.blockAt (n := 24) func_alloc_slot step29 (by decide)
    by_cases zero : b = 0
    · rw [ite_eq_left zero] at step15
      apply finish m t (24 + 20) (by decide) (path29.trans (StepsLe.blockAt func_alloc_slot step15 (by decide)))
        _ inv inj (k29.trans k15)
      exact (ite_eq_right (fun h => h.2 zero)).symm
    · rw [ite_eq_right zero] at step15
      have kt : word t 15 = ctxAddr := (congrArg (Value.get 64) (k15 15 (by decide) (by decide) (by decide) (by decide) (by decide))).trans ku
      have wr : Writable E.code m a 1 := inv.2.1.ctxRW.2.sub inCtx.1 inCtx.2
      rw [codeEq] at wr
      obtain ⟨p, step16, k16⟩ := b16_dec t m s sc cls kt offset b byte wr
      have write := ProvableZdr.Llama2c.KeptBytes.store m a (b - 1)
      have post : HeapInv E (memStore m a (b - 1)) H :=
        ⟨inv.1, HeapMem.ctxScratch inv.1.layout inv.2.1 inj hlow high (b - 1), inv.2.2.of_kept write⟩
      apply finish _ p (24 + 20 + 12) (by decide)
        ((path29.trans (StepsLe.blockAt (n := 20) func_alloc_slot step15 (by decide))).trans
          (StepsLe.blockAt (n := 12) func_alloc_slot step16 (by decide))) _ post
        (ProvableZdr.Llama2c.AllInjective.of_space write.space inj) ((k29.trans k15).trans k16)
      exact (ite_eq_left (And.intro mid zero)).symm
  · rw [ite_eq_right mid] at step29
    apply finish m u 24 (by decide) (StepsLe.blockAt func_alloc_slot step29 (by decide)) _ inv inj k29
    simp [bounceMem, mid]

end ProvableZdr.Mallocng.AllocSlot
