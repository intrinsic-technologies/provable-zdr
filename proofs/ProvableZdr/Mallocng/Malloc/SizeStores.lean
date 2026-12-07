import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Llama2c.Img.Evals203
import ProvableZdr.Llama2c.Img.Evals204

/-! The in-band header and reserve stores in the release malloc's enframe tail. -/
namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word KeptBytes)

set_option maxRecDepth 8192

theorem func_malloc : image.func "__libc_malloc_impl" = some (Fn.__libc_malloc_impl.ir place___libc_malloc_impl) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__libc_malloc_impl.fn, place___libc_malloc_impl⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__libc_malloc_impl")) rfl

noncomputable abbrev blk (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__libc_malloc_impl", b, 0, ⟨v, body place___libc_malloc_impl, m⟩, s⟩

macro "malloc_jump" : tactic => `(tactic|
  (simp only [Thread.transfer_jump_local, Thread.enter_of_func func_malloc,
     Fn.__libc_malloc_impl.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]; rfl))

def SizeKeeps (v w : Regs) : Prop := ∀ i (hi : i < Reg.count),
  i ≠ 1 → i ≠ 2 → i ≠ 12 → i ≠ 19 → i ≠ 20 → i ≠ 21 → w[i] = v[i]

def slotHeader (m : KernelData) (p : BitVec 64) (idx : BitVec 8) (off : BitVec 16) : KernelData :=
  memStore (memStore m (p-3) idx) (p-2) off

def extendedReserve (m : KernelData) (end_ : BitVec 64) (r : BitVec 32) : KernelData :=
  memStore (memStore m (end_-4) r) (end_-5) (0 : BitVec 8)

/-- Store the slot index and offset before checking for a nonempty reserve. -/
theorem b66_header (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (p base end_ : BitVec 64) (r : BitVec 32) (idx : BitVec 8) (off : BitVec 16)
    (ptr : word v 0 = p) (stop : word v 6 = end_) (index : (word v 12).setWidth 8 = idx)
    (backR : Readable m (word v 15+16) 8) (back : memLoad m (word v 15+16) 64 = base)
    (offset : ((p-base-16) >>> 4).setWidth 16 = off)
    (reserve : (end_-p).setWidth 32 - (word v 5).setWidth 32 = r)
    (w8 : Writable image.code m (p-3) 1) (w16 : Writable image.code m (p-2) 2) :
    ∃ w, (blk 66 Fn.__libc_malloc_impl.b66 v m s).blockStep image = .next
        (if r = 0 then blk 69 Fn.__libc_malloc_impl.b69 w (slotHeader m p idx off) s
          else blk 67 Fn.__libc_malloc_impl.b67 w (slotHeader m p idx off) s) ∧
      word w 1 = 0 ∧ word w 2 = r.setWidth 64 ∧ word w 12 = word v 12 ∧ SizeKeeps v w := by
  have zero : (((end_-p).setWidth 32 == (word v 5).setWidth 32) = true) ↔ r = 0 := by
    rw [beq_iff_eq, ← reserve]; bv_omega
  have second := w16.memStore (p-3) idx
  unfold word at ptr stop index backR back reserve zero
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b66_eval]
  simp only [ptr,stop,index,backR,back,offset,w8,second,Refine.subSpec_ZF,zero,reserve,↓reduceIte]
  split
  all_goals
    refine ⟨?_, ?jump, ?one, ?two, ?idx, ?keep⟩
    case jump => malloc_jump
    case one => rfl
    case two => rfl
    case idx => rfl
    case keep => alloc_slot_regs

private theorem positiveReserve (n : Nat) (bound : n < 2^31) :
    (BitVec.ofNat 32 n).toInt = n ∧ (BitVec.ofNat 64 n).toInt = n := by
  constructor <;> rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem negReserve (n : Nat) (bound : n < 2^31) :
    (-(BitVec.ofNat 32 n)).signExtend 64 = -(BitVec.ofNat 64 n) := by
  obtain ⟨short,wide⟩ := positiveReserve n bound
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_neg_of_ne_intMin, BitVec.toInt_neg_of_ne_intMin, short, wide]
  all_goals intro h; have v := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at v
  all_goals first | change n % 4294967296 = 2147483648 at v; omega
                  | change n % 18446744073709551616 = 9223372036854775808 at v; omega

/-- On a nonzero reserve the first store terminates the user data. The signed
comparison chooses the four-byte reserve encoding exactly at five bytes. -/
theorem b67_terminate (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (end_ : BitVec 64)
    (n : Nat) (bounded : n < 2^31) (stop : word v 6 = end_) (reserve : (word v 2).setWidth 32 = BitVec.ofNat 32 n)
    (wr : Writable image.code m (end_-BitVec.ofNat 64 n) 1) :
    let z := memStore m (end_-BitVec.ofNat 64 n) (0 : BitVec 8)
    ∃ w, (blk 67 Fn.__libc_malloc_impl.b67 v m s).blockStep image = .next
      (if 5 ≤ n then blk 71 Fn.__libc_malloc_impl.b71 w z s else blk 68 Fn.__libc_malloc_impl.b68 w z s) ∧
      (word w 2).setWidth 32 = BitVec.ofNat 32 n ∧ SizeKeeps v w := by
  have eq : ((BitVec.ofNat 32 n == 4) = true) ↔ n = 4 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change n % 4294967296 = 4 ↔ n = 4
    omega
  have branch : (!( (cmpSpec (BitVec.ofNat 32 n) 4).ZF ||
        (cmpSpec (BitVec.ofNat 32 n) 4).SF != (cmpSpec (BitVec.ofNat 32 n) 4).OF)) = true ↔ 5 ≤ n := by
    rw [cmpSpec_ZF, Refine.cmpSpec_lt, (positiveReserve n bounded).1]
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    change (BitVec.ofNat 32 n == 4) = false ∧ ¬ ((n : Int) < 4) ↔ _
    rw [Bool.eq_false_iff]
    simp only [ne_eq, eq]
    omega
  have addr : end_+(-(BitVec.ofNat 32 n)).signExtend 64 = end_-BitVec.ofNat 64 n := by
    rw [negReserve n bounded, BitVec.sub_eq_add_neg]
  unfold word at reserve stop
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b67_eval]
  simp only [reserve,stop,addr,wr,branch,↓reduceIte]
  split
  all_goals
    refine ⟨?_, ?jump, ?same, ?keep⟩
    case jump => malloc_jump
    case same => exact reserve
    case keep => alloc_slot_regs

theorem b68_short (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (p : BitVec 64)
    (r : BitVec 32) (ptr : word v 0 = p) (reserve : (word v 2).setWidth 32 = r) (rd : Readable m (p-3) 1) :
    ∃ w, (blk 68 Fn.__libc_malloc_impl.b68 v m s).blockStep image = .next (blk 69 Fn.__libc_malloc_impl.b69 w m s) ∧
      (word w 1).setWidth 32 = r <<< 5 ∧ (word w 12).setWidth 8 = memLoad m (p-3) 8 ∧ SizeKeeps v w := by
  unfold word at ptr reserve
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b68_eval]
  simp only [ptr,reserve,rd,↓reduceIte]
  refine ⟨?_, ?jump, ?high, ?byte, ?keep⟩
  case jump => malloc_jump
  case high => change ((r <<< 5).setWidth 64).setWidth 32 = _; simp
  case byte => change ((memLoad m (p-3) 8).setWidth 64).setWidth 8 = _; simp
  case keep => alloc_slot_regs

theorem b69_packed (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (p : BitVec 64) (hdr : BitVec 8)
    (ptr : word v 0 = p) (packed : (((word v 12).setWidth 32 &&& 31) + (word v 1).setWidth 32).setWidth 8 = hdr)
    (wr : Writable image.code m (p-3) 1) :
    ∃ w, (blk 69 Fn.__libc_malloc_impl.b69 v m s).blockStep image =
      .next (blk 70 Fn.__libc_malloc_impl.b70 w (memStore m (p-3) hdr) s) ∧ SizeKeeps v w := by
  unfold word at ptr packed
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b69_eval]
  simp only [ptr, packed, wr, ↓reduceIte]
  refine ⟨?_, ?jump, ?keep⟩
  case jump => malloc_jump
  case keep => alloc_slot_regs

theorem b71_extended (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (p end_ : BitVec 64)
    (r : BitVec 32) (ptr : word v 0 = p) (stop : word v 6 = end_) (reserve : (word v 2).setWidth 32 = r)
    (w4 : Writable image.code m (end_-4) 4) (w1 : Writable image.code m (end_-5) 1) (rd : Readable m (p-3) 1) :
    ∃ w, (blk 71 Fn.__libc_malloc_impl.b71 v m s).blockStep image =
        .next (blk 69 Fn.__libc_malloc_impl.b69 w (extendedReserve m end_ r) s) ∧
      (word w 1).setWidth 8 = 160 ∧ (word w 12).setWidth 8 = memLoad (extendedReserve m end_ r) (p-3) 8 ∧
      SizeKeeps v w := by
  have tail := w1.memStore (end_-4) r
  have byte := (rd.memStore (end_-4) r).memStore (end_-5) (0 : BitVec 8)
  unfold word at ptr stop reserve
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b71_eval]
  simp only [ptr, stop, reserve, w4, tail, byte, ↓reduceIte]
  refine ⟨?_, ?jump, ?code, ?value, ?keep⟩
  case jump => malloc_jump
  case code => change (4294967200 : BitVec 64).setWidth 8 = 160; decide
  case value => change ((memLoad (extendedReserve m end_ r) (p-3) 8).setWidth 64).setWidth 8 = _; simp
  case keep => alloc_slot_regs

end ProvableZdr.Mallocng.Malloc
