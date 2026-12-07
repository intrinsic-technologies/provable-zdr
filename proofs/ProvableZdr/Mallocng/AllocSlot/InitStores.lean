import ProvableZdr.Mallocng.AllocSlot.InitialMasks
import ProvableZdr.Mallocng.AllocSlot.CountEntry
import ProvableZdr.Llama2c.Img.Evals182
import ProvableZdr.Llama2c.Img.Evals183

/-! The common initialization stores of a nested or mapped mallocng group. -/
namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word AllInjective KeptBytes NumDisjoint)

def usageAddr (sc : Nat) : BitVec 64 := ctxAddr + BitVec.ofNat 64 (464 + 8 * sc)

def initGroupStore (m : KernelData) (g : Meta) : KernelData :=
  memStore (memStore m (usageAddr g.sc)
    (memLoad m (usageAddr g.sc) 64 + BitVec.ofNat 64 (g.lastIdx + 1))) (g.addr + 16) g.group

/-- In the common initializer the stack, meta pointer, group pointer, class
index, context pointer and caller controls survive. -/
def InitKeeps (v w : Regs) : Prop :=
  ∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 12 → i ≠ 19 → w[i] = v[i]

private theorem initialCountWord : ∀ i, i < 32 →
    (((BitVec.ofNat 64 i).setWidth 32).setWidth 8).toNat = i := by decide +kernel

/-- Add the count to the class usage, install the group's base, and prepare the two mask shifts. -/
theorem b69_init {E H} (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (mem : HeapMem E m H) (code : E.code = image.code) (cls : g.sc < 48)
    (last : g.lastIdx < 32) (active : g.activeIdx ≤ g.lastIdx) (ctx : word v 15 = ctxAddr)
    (cls12 : word v 12 = BitVec.ofNat 64 g.sc) (cls14 : word v 14 = BitVec.ofNat 64 g.sc)
    (ptr : word v 5 = g.addr) (base : word v 6 = g.group)
    (count : word v 2 = BitVec.ofNat 64 (g.lastIdx + 1))
    (count3 : word v 3 = BitVec.ofNat 64 (g.lastIdx + 1))
    (act : word v 7 = BitVec.ofNat 64 g.activeIdx) (endIdx : word v 8 = BitVec.ofNat 64 g.lastIdx)
    (wr : Writable image.code m (g.addr + 16) 8) :
    ∃ w, (blk 69 Fn.alloc_slot.b69 v m s).blockStep image =
        .next (blk 70 Fn.alloc_slot.b70 w (initGroupStore m g) s) ∧
      (word w 0).setWidth 32 = (2 : BitVec 32) <<< g.lastIdx ∧
      (word w 2).setWidth 32 = ((2 : BitVec 32) <<< g.activeIdx) - 1 ∧
      (word w 3).setWidth 32 = BitVec.ofNat 32 g.lastIdx ∧
      (word w 12).setWidth 32 = (BitVec.ofNat 32 g.sc <<< 6) ∧ InitKeeps v w := by
  have bounds : ∀ i, i < 48 → ctxAddr.toNat ≤ (usageAddr i).toNat ∧
      (usageAddr i).toNat + 8 ≤ ctxAddr.toNat + ctxSize ∧
      ctxAddr + (BitVec.ofNat 64 i <<< 3) + 464 = usageAddr i := by decide +kernel
  obtain ⟨lo, hi, atUsage⟩ := bounds g.sc cls
  have write := mem.ctxRW.2.sub lo hi
  rw [code] at write
  have writeMeta := wr.memStore (usageAddr g.sc)
    (memLoad m (usageAddr g.sc) 64 + BitVec.ofNat 64 (g.lastIdx + 1))
  simp only [word] at ctx cls12 cls14 ptr base count count3 act endIdx
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b69_eval]
  simp only [ctx, cls12, cls14, ptr, base, count, count3, act, endIdx, atUsage, write,
    writeMeta, ↓reduceIte]
  refine ⟨?_, ?jump, ?all, ?avail, ?last, ?sc, ?kept⟩
  case jump => alloc_slot_jump
  case all =>
    change (((2 : BitVec 32) <<< shiftCount 32 (((BitVec.ofNat 64 g.lastIdx).setWidth 32).setWidth 8)).setWidth 64).setWidth 32 = _
    rw [Ntf.shiftCount32, initialCountWord _ last, Nat.mod_eq_of_lt last]
    simp
  case avail =>
    have lt : g.activeIdx < 32 := by omega
    change ((((2 : BitVec 32) <<< shiftCount 32 (((BitVec.ofNat 64 g.activeIdx).setWidth 32).setWidth 8)) - 1).setWidth 64).setWidth 32 = _
    rw [Ntf.shiftCount32, initialCountWord _ lt, Nat.mod_eq_of_lt lt]
    simp
  case last =>
    change ((((BitVec.ofNat 64 (g.lastIdx + 1)).setWidth 32 - 1) &&& 31).setWidth 64).setWidth 32 = _
    exact (show ∀ i, i < 32 → ((((BitVec.ofNat 64 (i+1)).setWidth 32 - 1) &&& 31).setWidth 64).setWidth 32 = BitVec.ofNat 32 i by decide) _ last
  case sc =>
    change ((((BitVec.ofNat 64 g.sc).setWidth 32 &&& 63) <<< 6).setWidth 64).setWidth 32 = _
    exact (show ∀ i, i < 48 → ((((BitVec.ofNat 64 i).setWidth 32 &&& 63) <<< 6).setWidth 64).setWidth 32 = (BitVec.ofNat 32 i <<< 6) by decide) _ cls
  case kept => alloc_slot_regs

/-- Bounds and access rights at a separately issued meta and the new group's header. -/
structure InitArea (m : KernelData) (g : Meta) : Prop where
  metaR : Readable m g.addr 40
  metaW : Writable image.code m g.addr 40
  groupR : Readable m g.group 9
  groupW : Writable image.code m g.group 9
  separate : NumDisjoint (g.addr,40) (g.group,9)

private theorem fieldOffset {p : BitVec 64} {off len : Nat} (low : p.toNat + len ≤ Memory.userLimit)
    (ok : off ≤ len) : (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
  toNat_add_small (by unfold Memory.userLimit at low; omega)

theorem InitArea.metaRW {m g} (a : InitArea m g) (off width : Nat) (ok : off + width ≤ 40) :
    Readable m (g.addr + BitVec.ofNat 64 off) width ∧ Writable image.code m (g.addr + BitVec.ofNat 64 off) width := by
  have addr := fieldOffset a.metaR.1 (show off ≤ 40 by omega)
  exact ⟨a.metaR.sub (by omega) (by omega), a.metaW.sub (by omega) (by omega)⟩

theorem InitArea.groupRW {m g} (a : InitArea m g) (off width : Nat) (ok : off + width ≤ 9) :
    Readable m (g.group + BitVec.ofNat 64 off) width ∧ Writable image.code m (g.group + BitVec.ofNat 64 off) width := by
  have addr := fieldOffset a.groupR.1 (show off ≤ 9 by omega)
  exact ⟨a.groupR.sub (by omega) (by omega), a.groupW.sub (by omega) (by omega)⟩

theorem InitArea.kept {m m' g W} (a : InitArea m g) (k : KeptBytes m m' W) : InitArea m' g :=
  ⟨k.readable a.metaR, k.writable a.metaW, k.readable a.groupR, k.writable a.groupW, a.separate⟩

def maskStore (m : KernelData) (g : Meta) : KernelData :=
  memStore (memStore (memStore m (g.addr + 24) g.avail) (g.addr + 28) g.freed) g.group g.addr

theorem maskStore_kept (m : KernelData) (g : Meta) :
    KeptBytes m (maskStore m g) [(g.addr + 24, 4), (g.addr + 28, 4), (g.group, 8)] :=
  ((KeptBytes.store m (g.addr + 24) g.avail).trans (KeptBytes.store _ (g.addr + 28) g.freed)).trans
    (KeptBytes.store _ g.group g.addr)

/-- The two mask writes and the group back-pointer leave the meta's group pointer,
both links, its page count and the byte holding the active index untouched. -/
theorem maskStore_reads {m g} (a : InitArea m g) (inj : AllInjective m) :
    (∀ off width : Nat, off + width ≤ 24 ∨ 32 ≤ off ∧ off + width ≤ 40 →
      memLoad (maskStore m g) (g.addr + BitVec.ofNat 64 off) (8*width) =
        memLoad m (g.addr + BitVec.ofNat 64 off) (8*width)) ∧
    memLoad (maskStore m g) (g.group + 8) 8 = memLoad m (g.group + 8) 8 := by
  have low := a.metaR.1
  have endGroup := a.groupR.1
  have apart := a.separate
  unfold NumDisjoint at apart; dsimp only at apart
  have d24 : (g.addr + 24).toNat = g.addr.toNat + 24 := fieldOffset (off := 24) low (by decide)
  have d28 : (g.addr + 28).toNat = g.addr.toNat + 28 := fieldOffset (off := 28) low (by decide)
  have d8 : (g.group + 8).toNat = g.group.toNat + 8 := fieldOffset (off := 8) endGroup (by decide)
  constructor
  · intro off width bounds
    have d := fieldOffset low (show off ≤ 40 by omega)
    apply (maskStore_kept m g).load_disj inj (by omega)
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only [NumDisjoint] <;> omega
  · apply (maskStore_kept m g).load_disj inj (by omega)
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only [NumDisjoint] <;> omega

/-- Block 70 writes both masks and the back-pointer, then reads the active-index
byte and prepares the low twelve bits of the metadata word. -/
theorem b70_init (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (a : InitArea m g) (inj : AllInjective m) (ptr : word v 5 = g.addr) (base : word v 6 = g.group)
    (back : memLoad m (g.addr + 16) 64 = g.group) (avail : (word v 2).setWidth 32 = g.avail)
    (free : (word v 0).setWidth 32 - g.avail - 1 = g.freed) :
    ∃ w, (blk 70 Fn.alloc_slot.b70 v m s).blockStep image = .next (blk 71 Fn.alloc_slot.b71 w (maskStore m g) s) ∧
      word w 1 = g.group ∧ (word w 2).setWidth 8 = memLoad m (g.group + 8) 8 ∧
      (word w 0).setWidth 32 = (word v 7).setWidth 32 &&& 31 ∧
      (word w 3).setWidth 32 = (word v 3).setWidth 32 ||| 32 ||| (word v 12).setWidth 32 ∧ InitKeeps v w := by
  let m₁ := memStore m (g.addr + 24) g.avail
  let m₂ := memStore m₁ (g.addr + 28) g.freed
  have w24 := (a.metaRW 24 4 (by decide)).2
  have read24 : Readable m₁ (g.addr + 24) 4 := (a.metaRW 24 4 (by decide)).1.memStore _ _
  have readAvail : memLoad m₁ (g.addr + 24) 32 = g.avail :=
    memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ w24
  have w28 : Writable image.code m₁ (g.addr + 28) 4 := (a.metaRW 28 4 (by decide)).2.memStore _ _
  have group8 : Writable image.code m₂ g.group 8 := (a.groupW.sub (Nat.le_refl _) (by omega)).memStore _ _ |>.memStore _ _
  have k := maskStore_kept m g
  have readBase := k.readable (a.metaRW 16 8 (by decide)).1
  have readIndex := k.readable (a.groupRW 8 1 (by decide)).1
  have saved := maskStore_reads a inj
  have baseValue : memLoad (maskStore m g) (g.addr + 16) 64 = g.group := (saved.1 16 8 (.inl (by decide))).trans back
  change Readable (maskStore m g) (g.addr + 16) 8 at readBase
  change Readable (maskStore m g) (g.group + 8) 1 at readIndex
  have oldByte := saved.2
  dsimp only [m₁, m₂, maskStore] at read24 readAvail w28 group8 readBase baseValue readIndex oldByte
  simp only [word] at ptr base avail free
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b70_eval]
  simp only [ptr, base, avail, show Writable image.code m (g.addr + 24) 4 from w24, read24,
    readAvail, free, w28, group8, readBase, baseValue, readIndex, oldByte, ↓reduceIte]
  refine ⟨?_, ?jump, ?ptr, ?active, ?mask, ?word, ?kept⟩
  case jump => alloc_slot_jump
  case ptr => rfl
  case active => simp [word]
  case mask => simp [word]
  case word => simp [word]
  case kept => alloc_slot_regs


end ProvableZdr.Mallocng.AllocSlot
