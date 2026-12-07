import ProvableZdr.Llama2c.Img.Evals346
import ProvableZdr.Llama2c.Img.Evals347
import ProvableZdr.Llama2c.Basic.Common

/-!
# Function 1 (musl small leaf with `rep movsq`): `memcpy`

`memcpy(dst, src, len)` (`0x40c49a` in `runq`, musl `src/string/x86_64/memcpy.s`, 18 lifted
instructions, 8 blocks):
- `b0` (3): `mov rax, rdi; cmp rdx, 8; jb b3` (else `b1`);
- `b1` (2): `test edi, 7; je b3` (else `b2`);
- `b2` (4): byte alignment loop `movsb; dec rdx; test edi, 7; jne b2` (else `b3`);
- `b3` (2): `mov rcx, rdx; shr rcx, 3; jmp b4`;
- `b4` (1): `rep movsq` (copies 8 bytes per step while `rcx ≠ 0`, else `b5`);
- `b5` (2): `and edx, 7; je b7` (else `b6`);
- `b6` (3): tail byte loop `movsb; dec edx; jne b6` (else `b7`);
- `b7` (1): `ret`.

**Contract (`memcpySpec`)**: from `DF = 0`, `AllInjective m`, `src[0, len)` readable, `dst[0, len)`
writable, `rsp[0, 8)` readable with return address below `userLimit`, and `dst[0, len)` numerically
disjoint from both `src[0, len)` and `rsp[0, 8)`:
- returns within `Memcpy.bound len = 4 * len + 12` instruction steps;
- preserves `Call.Returns` (return tag, `RSP + 8`, callee-saved GPRs, `FS` base, `MXCSR` controls)
  and `DF`, returning `dst` in `RAX`;
- preserves every byte and backing cell outside `dst[0, len)` (`KeptBytes c.mem o.store [(dst, len)]`),
  keeping `backing.nextPage` and all off-space file-system cells for confinement;
- copies every byte of `src[0, len)` to `dst[0, len)`.
-/

namespace ProvableZdr.Llama2c

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

/-- **`memcpy(dst, src, len)`** (RDI, RSI, RDX): house-style footprint, ABI frame, and byte-copy
contract on `runq`. -/
def memcpySpec (code : CodeMap) : FnSpec KernelData where
  Ctx := Call
  pre c args m :=
    c.Holds args m ∧ AllInjective m ∧
    c.args[22].get 1 = 0 ∧
    Readable m (word c.args 6) (word c.args 2).toNat ∧
    Writable code m (word c.args 7) (word c.args 2).toNat ∧
    NumDisjoint (word c.args 6, (word c.args 2).toNat) (word c.args 7, (word c.args 2).toNat) ∧
    c.Returnable ∧
    NumDisjoint (c.rsp, 8) (word c.args 7, (word c.args 2).toNat)
  post c o :=
    c.Returns o ∧
    word o.values 0 = word c.args 7 ∧
    o.values[22] = c.args[22] ∧
    KeptBytes c.mem o.store [(word c.args 7, (word c.args 2).toNat)] ∧
    ∀ i < (word c.args 2).toNat,
      memByte o.store (word c.args 7 + BitVec.ofNat 64 i) =
      memByte c.mem (word c.args 6 + BitVec.ofNat 64 i)

namespace Memcpy

/-- Physical separation required by the string moves. Only the destination
must be internally injective. Source bytes may alias one another. -/
structure RegionPre (code : CodeMap) (c : Call) : Prop where
  inj : Injective c.mem (fun x => (word c.args 7).toNat ≤ x ∧ x < (word c.args 7).toNat + (word c.args 2).toNat)
  df : c.args[22].get 1 = 0
  rd : Readable c.mem (word c.args 6) (word c.args 2).toNat
  wr : Writable code c.mem (word c.args 7) (word c.args 2).toNat
  srcApart : Apart c.mem (word c.args 6) (word c.args 2).toNat (word c.args 7) (word c.args 2).toNat
  ret : c.Returnable
  retApart : Apart c.mem c.rsp 8 (word c.args 7) (word c.args 2).toNat

end Memcpy

/-- The same byte-copy and footprint postcondition with local memory hypotheses. -/
def memcpyRegionSpec (code : CodeMap) : FnSpec KernelData :=
  { memcpySpec code with pre := fun c args m => c.Holds args m ∧ Memcpy.RegionPre code c }

namespace Memcpy

/-- Upper bound on instruction steps of `memcpy` for `len` bytes. -/
def bound (len : Nat) : Nat := 4 * len + 12

private noncomputable abbrev atBlock (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"memcpy", b, 0, ⟨v, body place_memcpy, m⟩, []⟩

/-- Registers preserved across `memcpy`'s blocks once `RAX := dst` is set in `b0`. -/
private def CKeep (a v : Regs) : Prop :=
  Keep a v ∧ v[22] = a[22] ∧ word v 0 = word a 7

/-- Memory invariant across alignment, `rep movsq`, and tail loops: only `dst[0, len)` written and
the first `i` bytes match `src[0, i)`. -/
private structure Copied (m₀ m : KernelData) (dst src : BitVec 64) (len i : Nat) : Prop where
  kept : KeptBytes m₀ m [(dst, len)]
  bytes : ∀ j < i, memByte m (dst + BitVec.ofNat 64 j) = memByte m₀ (src + BitVec.ofNat 64 j)

private theorem Copied.zero (m₀ : KernelData) (dst src : BitVec 64) (len : Nat) :
    Copied m₀ m₀ dst src len 0 :=
  ⟨KeptBytes.refl m₀ [(dst, len)], fun _ h => (Nat.not_lt_zero _ h).elim⟩

private theorem Copied.store {m₀ m : KernelData} {dst src : BitVec 64} {len i n : Nat}
    (hinj : Injective m₀ (fun x => dst.toNat ≤ x ∧ x < dst.toNat + len)) (h : Copied m₀ m dst src len i)
    (hr : Readable m₀ src len) (hw : Writable image.code m₀ dst len)
    (sep : Apart m₀ src len dst len)
    (hpos : 0 < n) (hsmall : n ≤ 16) (hfit : i + n ≤ len) :
    Copied m₀ (memStore m (dst + BitVec.ofNat 64 i) (memLoad m (src + BitVec.ofNat 64 i) (8 * n)))
      dst src len (i + n) := by
  let D := dst + BitVec.ofNat 64 i
  let S := src + BitVec.ofNat 64 i
  have hd : D.toNat = dst.toNat + i := toNat_add_ofNat hw.1 (by omega)
  have hs : S.toNat = src.toNat + i := toNat_add_ofNat hr.1 (by omega)
  have hwD : Writable image.code m D n :=
    h.kept.writable (hw.sub (b := D) (k := n) (by omega) (by omega))
  have hwidth : 8 * n / 8 = n := by omega
  have hsame : memLoad m S (8 * n) = memLoad m₀ S (8 * n) := by
    apply h.kept.load (by rw [hwidth, hs]; have := hr.1; omega)
    intro w hw'
    obtain rfl := List.mem_singleton.mp hw'
    rw [hwidth]
    exact (sep.symm.sub hr.1 (by omega) (by omega)).symm
  let val := memLoad m S (8 * n)
  have hstep := KeptBytes.store m D val
  have hkept' : KeptBytes m₀ (memStore m D val) [(dst, len)] :=
    h.kept.extend (hwidth ▸ hstep) (List.mem_singleton_self _) (by omega) (by omega) hw.1
  refine ⟨hkept', fun j hj => ?_⟩
  by_cases hlt : j < i
  · have hjOff : (dst + BitVec.ofNat 64 j).toNat = dst.toNat + j := toNat_add_ofNat hw.1 (by omega)
    have hlow : (dst + BitVec.ofNat 64 j).toNat + 1 ≤ Memory.userLimit := by
      have := hw.1; omega
    have hap : Apart m (dst + BitVec.ofNat 64 j) 1 D (8 * n / 8) := by
      rw [hwidth]
      apply Apart.of_space' h.kept.space
      apply hinj.apart hlow (by have := hw.1; omega)
      · intro k hk; constructor <;> omega
      · intro k hk; constructor <;> omega
      · exact .inl (by omega)
    exact (memByte_memStore_apart_kernel m val (by omega) hap).trans (h.bytes j hlt)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    have hk : k < 8 * n / 8 := by omega
    have hbyte := memByte_memStore_kernel image.code m D val (by omega) (hwidth.symm ▸ hwD) k hk
    have hfrom : storedByte val k = memByte m₀ (S + BitVec.ofNat 64 k) := by
      rw [show val = memLoad m₀ S (8 * n) from hsame, storedByte_memLoad _ _ _ hk]
    simpa only [val, D, S, BitVec.ofNat_add, BitVec.add_assoc] using hbyte.trans hfrom

/-- Full loop invariant at byte offset `i`. -/
private structure CopyAt (c : Call) (i : Nat) (v : Regs) (m : KernelData) : Prop where
  src : word v 6 = word c.args 6 + BitVec.ofNat 64 i
  dst : word v 7 = word c.args 7 + BitVec.ofNat 64 i
  keep : CKeep c.args v
  copied : Copied c.mem m (word c.args 7) (word c.args 6) (word c.args 2).toNat i

private theorem low3_toNat (x : BitVec 64) : (x.setWidth 32 &&& 7).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and]
  change (x.setWidth 32).toNat &&& (2 ^ 3 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
  omega

/-! ## Block step lemmas -/

private theorem b0_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 0 Fn.memcpy.b0 v m).blockStep image =
        .next (if (word v 2).toNat < 8 then atBlock 3 Fn.memcpy.b3 v' m
               else atBlock 1 Fn.memcpy.b1 v' m) ∧
      CKeep v v' ∧ word v' 2 = word v 2 ∧ word v' 6 = word v 6 ∧ word v' 7 = word v 7 := by
  have hcf : (cmpSpec (Value.get 64 v[2]) 8).CF = decide ((word v 2).toNat < 8) := rfl
  rw [Thread.blockStep_enter func_memcpy, Fn.memcpy.b0_eval]
  by_cases hlt : (word v 2).toNat < 8
  all_goals
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [hcf, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Thread.transfer_jump_local, Thread.enter_of_func func_memcpy, Fn.memcpy.ir]
      rfl
    exact ⟨⟨Keep.refl _, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem b1_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 1 Fn.memcpy.b1 v m).blockStep image =
        .next (if (word v 7).toNat % 8 = 0 then atBlock 3 Fn.memcpy.b3 v' m
               else atBlock 2 Fn.memcpy.b2 v' m) ∧
      Keep v v' ∧ v'[22] = v[22] ∧ word v' 0 = word v 0 ∧
      word v' 2 = word v 2 ∧ word v' 6 = word v 6 ∧ word v' 7 = word v 7 := by
  have hz : ((testFlags ((Value.get 64 v[7]).setWidth 32 &&& 7)).ZF.getD false = true) =
      ((word v 7).toNat % 8 = 0) := by
    change (((Value.get 64 v[7]).setWidth 32 &&& 7 == 0) = true) = ((Value.get 64 v[7]).toNat % 8 = 0)
    rw [beq_iff_eq, ← low3_toNat (Value.get 64 v[7])]
    exact propext ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [Thread.blockStep_enter func_memcpy, Fn.memcpy.b1_eval]
  simp only [hz]
  by_cases hal : (word v 7).toNat % 8 = 0
  all_goals
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [hal, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func func_memcpy,
        Fn.memcpy.ir]
      rfl
    exact ⟨Keep.refl _, rfl, rfl, rfl, rfl, rfl⟩

private theorem b2_step (v : Regs) (m : KernelData) (hdf : v[22].get 1 = 0)
    (hr : Readable m (word v 6) 1) (hw : Writable image.code m (word v 7) 1) :
    let m' := memStore m (word v 7) (memLoad m (word v 6) 8)
    ∃ v', (atBlock 2 Fn.memcpy.b2 v m).blockStep image =
        .next (if (word v 7 + 1).toNat % 8 ≠ 0 then atBlock 2 Fn.memcpy.b2 v' m'
               else atBlock 3 Fn.memcpy.b3 v' m') ∧
      Keep v v' ∧ v'[22] = v[22] ∧ word v' 0 = word v 0 ∧
      word v' 2 = word v 2 - 1 ∧ word v' 6 = word v 6 + 1 ∧ word v' 7 = word v 7 + 1 := by
  dsimp only
  have hz : ((!(testFlags ((Value.get 64 v[7] + 1).setWidth 32 &&& 7)).ZF.getD false) = true) =
      ((word v 7 + 1).toNat % 8 ≠ 0) := by
    change ((!((Value.get 64 v[7] + 1).setWidth 32 &&& 7 == 0)) = true) =
      ((Value.get 64 v[7] + 1).toNat % 8 ≠ 0)
    rw [Bool.not_eq_true', beq_eq_false_iff_ne, ← low3_toNat (Value.get 64 v[7] + 1)]
    exact propext (not_congr ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩)
  have hr' : Readable m (Value.get 64 v[6]) 1 := hr
  have hw' : Writable image.code m (Value.get 64 v[7]) 1 := hw
  rw [Thread.blockStep_enter func_memcpy, Fn.memcpy.b2_eval]
  simp only [hdf, hr', hw', and_self, ↓reduceIte, hz]
  by_cases hmore : (word v 7 + 1).toNat % 8 ≠ 0
  · refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [ite_eq_left hmore, Thread.transfer_jump_local, Thread.enter_of_func func_memcpy,
        Fn.memcpy.ir]
      rfl
    exact ⟨Keep.refl _, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [ite_eq_right hmore, Thread.transfer_jump_local, Thread.enter_of_func func_memcpy,
        Fn.memcpy.ir]
      rfl
    exact ⟨Keep.refl _, rfl, rfl, rfl, rfl, rfl⟩

private theorem b3_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 3 Fn.memcpy.b3 v m).blockStep image = .next (atBlock 4 Fn.memcpy.b4 v' m) ∧
      Keep v v' ∧ v'[22] = v[22] ∧ word v' 0 = word v 0 ∧
      (word v' 1).toNat = (word v 2).toNat / 8 ∧ word v' 2 = word v 2 ∧
      word v' 6 = word v 6 ∧ word v' 7 = word v 7 := by
  rw [Thread.blockStep_enter func_memcpy, Fn.memcpy.b3_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_memcpy, Fn.memcpy.ir]
    rfl
  refine ⟨Keep.refl _, rfl, rfl, ?_, rfl, rfl, rfl⟩
  change ((Value.get 64 v[2]) >>> 3).toNat = (Value.get 64 v[2]).toNat / 8
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem b4_zero (v : Regs) (m : KernelData) (hz : word v 1 = 0) :
    ∃ v', (atBlock 4 Fn.memcpy.b4 v m).blockStep image = .next (atBlock 5 Fn.memcpy.b5 v' m) ∧
      Keep v v' ∧ v'[22] = v[22] ∧ word v' 0 = word v 0 ∧
      word v' 2 = word v 2 ∧ word v' 6 = word v 6 ∧ word v' 7 = word v 7 := by
  have hz' : Value.get 64 v[1] = 0 := hz
  rw [Thread.blockStep_enter func_memcpy, Fn.memcpy.b4_eval]
  simp only [hz', true_or, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_memcpy, Fn.memcpy.ir]
    rfl
  exact ⟨Keep.refl _, rfl, rfl, rfl, rfl, rfl⟩

private theorem b4_step (v : Regs) (m : KernelData) (hnz : word v 1 ≠ 0)
    (hdf : v[22].get 1 = 0) (hr : Readable m (word v 6) 8) (hw : Writable image.code m (word v 7) 8) :
    let m' := memStore m (word v 7) (memLoad m (word v 6) 64)
    ∃ v', (atBlock 4 Fn.memcpy.b4 v m).blockStep image =
        .next (if word v 1 - 1 ≠ 0 then atBlock 4 Fn.memcpy.b4 v' m'
               else atBlock 5 Fn.memcpy.b5 v' m') ∧
      Keep v v' ∧ v'[22] = v[22] ∧ word v' 0 = word v 0 ∧
      word v' 1 = word v 1 - 1 ∧ word v' 2 = word v 2 ∧
      word v' 6 = word v 6 + 8 ∧ word v' 7 = word v 7 + 8 := by
  dsimp only
  have hnz' : Value.get 64 v[1] ≠ 0 := hnz
  have hr' : Readable m (Value.get 64 v[6]) 8 := hr
  have hw' : Writable image.code m (Value.get 64 v[7]) 8 := hw
  rw [Thread.blockStep_enter func_memcpy, Fn.memcpy.b4_eval]
  simp only [hnz', hdf, hr', hw', and_self, or_true, ↓reduceIte, bne_iff_ne]
  by_cases hmore : word v 1 - 1 ≠ 0
  · have hmore' : Value.get 64 v[1] - 1 ≠ 0 := hmore
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [ite_eq_left hmore, ite_eq_left hmore', Thread.transfer_jump_local,
        Thread.enter_of_func func_memcpy, Fn.memcpy.ir]
      rfl
    exact ⟨Keep.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hmore' : ¬ (Value.get 64 v[1] - 1 ≠ 0) := hmore
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [ite_eq_right hmore, ite_eq_right hmore', Thread.transfer_jump_local,
        Thread.enter_of_func func_memcpy, Fn.memcpy.ir]
      rfl
    exact ⟨Keep.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b5_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 5 Fn.memcpy.b5 v m).blockStep image =
        .next (if (word v 2).toNat % 8 = 0 then atBlock 7 Fn.memcpy.b7 v' m
               else atBlock 6 Fn.memcpy.b6 v' m) ∧
      Keep v v' ∧ v'[22] = v[22] ∧ word v' 0 = word v 0 ∧
      (word v' 2).toNat = (word v 2).toNat % 8 ∧ word v' 6 = word v 6 ∧ word v' 7 = word v 7 := by
  have hz : ((andFlags ((Value.get 64 v[2]).setWidth 32 &&& 7)).ZF.getD false = true) =
      ((word v 2).toNat % 8 = 0) := by
    change (((Value.get 64 v[2]).setWidth 32 &&& 7 == 0) = true) = ((Value.get 64 v[2]).toNat % 8 = 0)
    rw [beq_iff_eq, ← low3_toNat (Value.get 64 v[2])]
    exact propext ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [Thread.blockStep_enter func_memcpy, Fn.memcpy.b5_eval]
  simp only [hz]
  by_cases hdone : (word v 2).toNat % 8 = 0
  all_goals
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [hdone, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func func_memcpy,
        Fn.memcpy.ir]
      rfl
    refine ⟨Keep.refl _, rfl, rfl, ?_, rfl, rfl⟩
    change (((Value.get 64 v[2]).setWidth 32 &&& 7).setWidth 64).toNat = (Value.get 64 v[2]).toNat % 8
    rw [BitVec.toNat_setWidth, low3_toNat (Value.get 64 v[2])]
    omega

private theorem b6_step (v : Regs) (m : KernelData) (hdf : v[22].get 1 = 0)
    (hr : Readable m (word v 6) 1) (hw : Writable image.code m (word v 7) 1) :
    let m' := memStore m (word v 7) (memLoad m (word v 6) 8)
    ∃ v', (atBlock 6 Fn.memcpy.b6 v m).blockStep image =
        .next (if (word v 2).setWidth 32 - 1 ≠ 0 then atBlock 6 Fn.memcpy.b6 v' m'
               else atBlock 7 Fn.memcpy.b7 v' m') ∧
      Keep v v' ∧ v'[22] = v[22] ∧ word v' 0 = word v 0 ∧
      word v' 2 = ((word v 2).setWidth 32 - 1).setWidth 64 ∧
      word v' 6 = word v 6 + 1 ∧ word v' 7 = word v 7 + 1 := by
  dsimp only
  have hr' : Readable m (Value.get 64 v[6]) 1 := hr
  have hw' : Writable image.code m (Value.get 64 v[7]) 1 := hw
  rw [Thread.blockStep_enter func_memcpy, Fn.memcpy.b6_eval]
  simp only [hdf, hr', hw', and_self, ↓reduceIte, Bool.not_eq_true', beq_eq_false_iff_ne]
  by_cases hmore : (word v 2).setWidth 32 - 1 ≠ 0
  · have hmore' : (Value.get 64 v[2]).setWidth 32 - 1 ≠ 0 := hmore
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [ite_eq_left hmore, ite_eq_left hmore', Thread.transfer_jump_local,
        Thread.enter_of_func func_memcpy, Fn.memcpy.ir]
      rfl
    exact ⟨Keep.refl _, rfl, rfl, rfl, rfl, rfl⟩
  · have hmore' : ¬ ((Value.get 64 v[2]).setWidth 32 - 1 ≠ 0) := hmore
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [ite_eq_right hmore, ite_eq_right hmore', Thread.transfer_jump_local,
        Thread.enter_of_func func_memcpy, Fn.memcpy.ir]
      rfl
    exact ⟨Keep.refl _, rfl, rfl, rfl, rfl, rfl⟩

private theorem b7_step (v : Regs) (m : KernelData)
    (hr : Readable m (word v 4) 8) (hlt : (memLoad m (word v 4) 64).toNat < Memory.userLimit) :
    ∃ o : CFG.Output Value KernelData Reg.count,
      (atBlock 7 Fn.memcpy.b7 v m).blockStep image = .done o ∧
      o.store = m ∧ o.tag = some ⟨64, memLoad m (word v 4) 64⟩ ∧
      Value.get 64 o.values[4] = Value.get 64 v[4] + 8 ∧
      o.values[0] = v[0] ∧ o.values[22] = v[22] ∧
      o.values[3] = v[3] ∧ o.values[5] = v[5] ∧ o.values[12] = v[12] ∧ o.values[13] = v[13] ∧
      o.values[14] = v[14] ∧ o.values[15] = v[15] ∧ savedControls o.values = savedControls v := by
  unfold word at hr hlt
  rw [Thread.blockStep_enter func_memcpy, Fn.memcpy.b7_eval]
  simp only [hr, hlt, and_self, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Loop inductions -/

private abbrev Pre := RegionPre image.code

private theorem CopyAt.guards {c : Call} (hp : Pre c) {i n : Nat} {v : Regs} {m : KernelData}
    (ha : CopyAt c i v m) (hpos : 0 < n) (hfit : i + n ≤ (word c.args 2).toNat) :
    v[22].get 1 = 0 ∧ Readable m (word v 6) n ∧ Writable image.code m (word v 7) n := by
  have hs := toNat_add_ofNat hp.rd.1 (show i < _ by omega)
  have hd := toNat_add_ofNat hp.wr.1 (show i < _ by omega)
  rw [ha.keep.2.1, ha.src, ha.dst]
  exact ⟨hp.df, ha.copied.kept.readable (hp.rd.sub (by omega) (by omega)),
    ha.copied.kept.writable (hp.wr.sub (by omega) (by omega))⟩

private theorem CopyAt.advance {c : Call} (hp : Pre c) {i n : Nat} {v v' : Regs} {m : KernelData}
    (ha : CopyAt c i v m) (hpos : 0 < n) (hsmall : n ≤ 16) (hfit : i + n ≤ (word c.args 2).toNat)
    (hk : Keep v v') (hdf : v'[22] = v[22]) (h0 : word v' 0 = word v 0)
    (h6 : word v' 6 = word v 6 + BitVec.ofNat 64 n)
    (h7 : word v' 7 = word v 7 + BitVec.ofNat 64 n) :
    CopyAt c (i + n) v' (memStore m (word v 7) (memLoad m (word v 6) (8 * n))) := by
  refine ⟨?_, ?_, ⟨ha.keep.1.trans hk, hdf.trans ha.keep.2.1, h0.trans ha.keep.2.2⟩, ?_⟩
  · rw [h6, ha.src, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [h7, ha.dst, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [ha.src, ha.dst]
    exact ha.copied.store hp.inj hp.rd hp.wr hp.srcApart hpos hsmall hfit

private theorem CopyAt.same {c : Call} {i : Nat} {v v' : Regs} {m : KernelData}
    (ha : CopyAt c i v m) (hk : Keep v v') (hdf : v'[22] = v[22]) (h0 : word v' 0 = word v 0)
    (h6 : word v' 6 = word v 6) (h7 : word v' 7 = word v 7) : CopyAt c i v' m :=
  ⟨h6.trans ha.src, h7.trans ha.dst, ⟨ha.keep.1.trans hk, hdf.trans ha.keep.2.1, h0.trans ha.keep.2.2⟩,
    ha.copied⟩

private theorem finish_b7 {c : Call} (hp : Pre c) {v : Regs} {m : KernelData}
    (ha : CopyAt c (word c.args 2).toNat v m) :
    ∃ o, ExecWithin image 1 (atBlock 7 Fn.memcpy.b7 v m) o ∧ (memcpySpec image.code).post c o := by
  have hrsp : word v 4 = c.rsp := by
    show Value.get 64 v[4] = Value.get 64 c.args[4]
    rw [ha.keep.1.2.1]
  have hretRd : Readable m (word v 4) 8 := by rw [hrsp]; exact ha.copied.kept.readable hp.ret.1
  have hretEq : memLoad m (word v 4) 64 = c.ret := by
    rw [hrsp]
    apply ha.copied.kept.load hp.ret.1.1
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact hp.retApart
  obtain ⟨o, hstep, hstore, htag, ho4, ho0, ho22, ho3, ho5, ho12, ho13, ho14, ho15, ho53⟩ :=
    b7_step v m hretRd (by rw [hretEq]; exact hp.ret.2)
  have hretPost : c.Returns o := by
    obtain ⟨k3, k4, k5, k12, k13, k14, k15, k53⟩ := ha.keep.1
    refine ⟨?_, ?_, ?_⟩
    · rw [htag]; exact congrArg (fun x => some (⟨64, x⟩ : Value)) hretEq
    · rw [word, ho4, k4]; rfl
    · simp only [CalleeSavedKept, word]
      rw [ho3, ho5, ho12, ho13, ho14, ho15, ho53, k3, k5, k12, k13, k14, k15, k53]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨o, ExecWithin.doneAt func_memcpy hstep (by decide), hretPost, ?_, ?_, ?_, ?_⟩
  · show Value.get 64 o.values[0] = word c.args 7
    rw [ho0]; exact ha.keep.2.2
  · rw [ho22, ha.keep.2.1]
  · rw [hstore]; exact ha.copied.kept
  · rw [hstore]; exact ha.copied.bytes

private theorem finish_b6 {c : Call} (hp : Pre c) (n : Nat) (hsmall : n < 8)
    {i : Nat} {v : Regs} {m : KernelData} (ha : CopyAt c i v m)
    (hlen : i + n = (word c.args 2).toNat) (hcnt : (word v 2).toNat = n) (hpos : 0 < n) :
    ∃ o, ExecWithin image (4 * n + 1) (atBlock 6 Fn.memcpy.b6 v m) o ∧
      (memcpySpec image.code).post c o := by
  induction n generalizing i v m with
  | zero => omega
  | succ n ih =>
    obtain ⟨hdf, hrd, hwr⟩ := ha.guards hp (n := 1) (by decide) (by omega)
    obtain ⟨v', hstep, hk, hdf', h0, h2, h6, h7⟩ := b6_step v m hdf hrd hwr
    have ha' := ha.advance hp (n := 1) (by decide) (by decide) (by omega) hk hdf' h0 h6 h7
    have hlow : ((word v 2).setWidth 32).toNat = n + 1 := by
      rw [BitVec.toNat_setWidth, hcnt]; omega
    have hdec : ((word v 2).setWidth 32 - 1).toNat = n := by
      rw [BitVec.toNat_sub, hlow]; change (2 ^ 32 - 1 + (n + 1)) % 2 ^ 32 = n; omega
    have hcnt' : (word v' 2).toNat = n := by rw [h2, BitVec.toNat_setWidth, hdec]; omega
    by_cases hdone : n = 0
    · have hz : (word v 2).setWidth 32 - 1 = 0 := BitVec.eq_of_toNat_eq (hdec.trans hdone)
      rw [ite_eq_right (not_not_intro hz)] at hstep
      obtain ⟨o, hex, hpost⟩ := finish_b7 hp ((show i + 1 = (word c.args 2).toNat by omega) ▸ ha')
      exact ⟨o, (ExecWithin.step func_memcpy (N := 3) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩
    · have hmore : (word v 2).setWidth 32 - 1 ≠ 0 := by
        intro hz; rw [hz] at hdec; exact hdone hdec.symm
      rw [ite_eq_left hmore] at hstep
      obtain ⟨o, hex, hpost⟩ := ih (by omega) ha' (by omega) hcnt' (by omega)
      exact ⟨o, (ExecWithin.step func_memcpy (N := 3) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩

private theorem finish_b5 {c : Call} (hp : Pre c) {i : Nat} {v : Regs} {m : KernelData}
    (ha : CopyAt c i v m) (hlen : i + (word v 2).toNat % 8 = (word c.args 2).toNat) :
    ∃ o, ExecWithin image (4 * ((word c.args 2).toNat - i) + 3) (atBlock 5 Fn.memcpy.b5 v m) o ∧
      (memcpySpec image.code).post c o := by
  obtain ⟨v', hstep, hk, hdf, h0, h2, h6, h7⟩ := b5_step v m
  have ha' := ha.same hk hdf h0 h6 h7
  by_cases hdone : (word v 2).toNat % 8 = 0
  · rw [ite_eq_left hdone] at hstep
    obtain ⟨o, hex, hpost⟩ := finish_b7 hp ((show i = (word c.args 2).toNat by omega) ▸ ha')
    exact ⟨o, (ExecWithin.step func_memcpy (N := 2) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩
  · rw [ite_eq_right hdone] at hstep
    obtain ⟨o, hex, hpost⟩ := finish_b6 hp ((word v 2).toNat % 8) (Nat.mod_lt _ (by decide))
      ha' hlen h2 (by omega)
    exact ⟨o, (ExecWithin.step func_memcpy (N := 2) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩

private theorem finish_b4 {c : Call} (hp : Pre c) (q : Nat) {i : Nat} {v : Regs} {m : KernelData}
    (ha : CopyAt c i v m) (hcnt : (word v 1).toNat = q)
    (hlen : i + 8 * q + (word v 2).toNat % 8 = (word c.args 2).toNat) :
    ∃ o, ExecWithin image (4 * ((word c.args 2).toNat - i) + 4) (atBlock 4 Fn.memcpy.b4 v m) o ∧
      (memcpySpec image.code).post c o := by
  induction q generalizing i v m with
  | zero =>
    obtain ⟨v', hstep, hk, hdf, h0, h2, h6, h7⟩ := b4_zero v m (BitVec.eq_of_toNat_eq hcnt)
    have ha' := ha.same hk hdf h0 h6 h7
    obtain ⟨o, hex, hpost⟩ := finish_b5 hp ha' (by rw [h2]; omega)
    exact ⟨o, (ExecWithin.step func_memcpy (N := 1) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩
  | succ q ih =>
    have hnz : word v 1 ≠ 0 := by intro hz; rw [hz] at hcnt; change 0 = q + 1 at hcnt; omega
    obtain ⟨hdf, hrd, hwr⟩ := ha.guards hp (n := 8) (by decide) (by omega)
    obtain ⟨v', hstep, hk, hdf', h0, h1, h2, h6, h7⟩ := b4_step v m hnz hdf hrd hwr
    have ha' := ha.advance hp (n := 8) (by decide) (by decide) (by omega) hk hdf' h0 h6 h7
    have hdec : (word v 1 - 1).toNat = q := by
      rw [BitVec.toNat_sub_of_le (show (1 : BitVec 64) ≤ word v 1 by
        change 1 ≤ (word v 1).toNat; omega), hcnt]
      change q + 1 - 1 = q; omega
    by_cases hdone : q = 0
    · have hz : word v 1 - 1 = 0 := BitVec.eq_of_toNat_eq (hdec.trans hdone)
      rw [ite_eq_right (not_not_intro hz)] at hstep
      obtain ⟨o, hex, hpost⟩ := finish_b5 hp ha' (by rw [h2]; omega)
      exact ⟨o, (ExecWithin.step func_memcpy (N := 1) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩
    · have hmore : word v 1 - 1 ≠ 0 := by intro hz; rw [hz] at hdec; exact hdone hdec.symm
      rw [ite_eq_left hmore] at hstep
      obtain ⟨o, hex, hpost⟩ := ih ha' (by rw [h1, hdec]) (by rw [h2]; omega)
      exact ⟨o, (ExecWithin.step func_memcpy (N := 1) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩

private theorem finish_b3 {c : Call} (hp : Pre c) {i : Nat} {v : Regs} {m : KernelData}
    (ha : CopyAt c i v m) (hlen : i + (word v 2).toNat = (word c.args 2).toNat) :
    ∃ o, ExecWithin image (4 * ((word c.args 2).toNat - i) + 6) (atBlock 3 Fn.memcpy.b3 v m) o ∧
      (memcpySpec image.code).post c o := by
  obtain ⟨v', hstep, hk, hdf, h0, h1, h2, h6, h7⟩ := b3_step v m
  have ha' := ha.same hk hdf h0 h6 h7
  obtain ⟨o, hex, hpost⟩ := finish_b4 hp ((word v 2).toNat / 8) ha' h1 (by rw [h2]; omega)
  exact ⟨o, (ExecWithin.step func_memcpy (N := 2) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩

private theorem finish_b2 {c : Call} (hp : Pre c) (n : Nat) {i : Nat} {v : Regs} {m : KernelData}
    (ha : CopyAt c i v m) (hcnt : (word v 2).toNat = n)
    (hlen : i + n = (word c.args 2).toNat) (hmis : (word v 7).toNat % 8 ≠ 0)
    (henough : 8 - (word v 7).toNat % 8 ≤ n) :
    ∃ o, ExecWithin image (4 * ((word c.args 2).toNat - i) + 6) (atBlock 2 Fn.memcpy.b2 v m) o ∧
      (memcpySpec image.code).post c o := by
  induction n generalizing i v m with
  | zero => omega
  | succ n ih =>
    obtain ⟨hdf, hrd, hwr⟩ := ha.guards hp (n := 1) (by decide) (by omega)
    obtain ⟨v', hstep, hk, hdf', h0, h2, h6, h7⟩ := b2_step v m hdf hrd hwr
    have ha' := ha.advance hp (n := 1) (by decide) (by decide) (by omega) hk hdf' h0 h6 h7
    have hcnt' : (word v' 2).toNat = n := by
      rw [h2, BitVec.toNat_sub_of_le (show (1 : BitVec 64) ≤ word v 2 by
        change 1 ≤ (word v 2).toNat; omega), hcnt]
      change n + 1 - 1 = n; omega
    have haddr : (word v 7 + 1).toNat = (word v 7).toNat + 1 := by
      have hlow := hwr.1; unfold Memory.userLimit at hlow
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    by_cases hmore : (word v 7 + 1).toNat % 8 ≠ 0
    · rw [ite_eq_left hmore] at hstep
      obtain ⟨o, hex, hpost⟩ := ih ha' hcnt' (by omega) (by rw [h7]; exact hmore)
        (by rw [h7, haddr]; rw [haddr] at hmore; omega)
      exact ⟨o, (ExecWithin.step func_memcpy (N := 4) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩
    · rw [ite_eq_right hmore] at hstep
      obtain ⟨o, hex, hpost⟩ := finish_b3 hp ha' (by rw [hcnt']; omega)
      exact ⟨o, (ExecWithin.step func_memcpy (N := 4) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩

private theorem finish_b1 {c : Call} (hp : Pre c) {v : Regs} {m : KernelData}
    (ha : CopyAt c 0 v m) (hcnt : (word v 2).toNat = (word c.args 2).toNat)
    (hlarge : 8 ≤ (word c.args 2).toNat) :
    ∃ o, ExecWithin image (4 * (word c.args 2).toNat + 8) (atBlock 1 Fn.memcpy.b1 v m) o ∧
      (memcpySpec image.code).post c o := by
  obtain ⟨v', hstep, hk, hdf, h0, h2, h6, h7⟩ := b1_step v m
  have ha' := ha.same hk hdf h0 h6 h7
  by_cases hal : (word v 7).toNat % 8 = 0
  · rw [ite_eq_left hal] at hstep
    obtain ⟨o, hex, hpost⟩ := finish_b3 hp ha' (by rw [h2, hcnt]; omega)
    exact ⟨o, (ExecWithin.step func_memcpy (N := 2) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩
  · rw [ite_eq_right hal] at hstep
    obtain ⟨o, hex, hpost⟩ := finish_b2 hp (word c.args 2).toNat ha' (by rw [h2, hcnt])
      (by omega) (by rw [h7]; exact hal) (by omega)
    exact ⟨o, (ExecWithin.step func_memcpy (N := 2) (by decide) (by decide) hstep hex).mono (by omega), hpost⟩

end Memcpy

/-- Counted execution with physical separation from the live source and return slot. -/
theorem memcpy_region_within :
    SatisfiesWithin image "memcpy" (memcpyRegionSpec image.code)
      (fun c => Memcpy.bound (word c.args 2).toNat) := by
  rintro c args m ⟨⟨rfl, rfl⟩, hp⟩
  obtain ⟨v1, hstep0, hck1, h2, h6, h7⟩ := Memcpy.b0_step c.args c.mem
  have ha1 : Memcpy.CopyAt c 0 v1 c.mem :=
    ⟨by rw [h6]; simp, by rw [h7]; simp, hck1, Memcpy.Copied.zero ..⟩
  have hent : Thread.enterFn image "memcpy" c.args c.mem [] =
      some (Memcpy.atBlock 0 Fn.memcpy.b0 c.args c.mem) := by
    simp [Thread.enterFn_of_func func_memcpy, Fn.memcpy.ir]; rfl
  by_cases hsmall : (word c.args 2).toNat < 8
  · rw [ite_eq_left hsmall] at hstep0
    obtain ⟨o, hex, hpost⟩ := Memcpy.finish_b3 hp ha1 (by rw [h2]; omega)
    exact ⟨_, o, hent,
      (ExecWithin.step func_memcpy (N := 3) (by decide) (by decide) hstep0 hex).mono
        (by dsimp only; unfold Memcpy.bound; omega), hpost⟩
  · rw [ite_eq_right hsmall] at hstep0
    obtain ⟨o, hex, hpost⟩ := Memcpy.finish_b1 hp ha1 (by rw [h2]) (by omega)
    exact ⟨_, o, hent,
      (ExecWithin.step func_memcpy (N := 3) (by decide) (by decide) hstep0 hex).mono
        (by dsimp only; unfold Memcpy.bound; omega), hpost⟩

/-- **`memcpy` satisfies its counted footprint and byte-copy contract within `4 * len + 12` steps.** -/
theorem memcpy_within :
    SatisfiesWithin image "memcpy" (memcpySpec image.code)
      (fun c => Memcpy.bound (word c.args 2).toNat) := by
  rintro c args m ⟨⟨rfl,rfl⟩, hinj, hdf, hrd, hwr, hdisj, hret, hretDisj⟩
  apply memcpy_region_within c c.args c.mem
  exact ⟨⟨rfl,rfl⟩, fun x y _ _ => hinj x y trivial trivial, hdf, hrd, hwr,
    hinj.apart hrd.1 hwr.1 hdisj, hret, hinj.apart hret.1.1 hwr.1 hretDisj⟩

/-- Uncounted corollary (`Satisfies`). -/
theorem memcpy_satisfies : Satisfies image "memcpy" (memcpySpec image.code) :=
  memcpy_within.satisfies

#print axioms memcpy_within

end ProvableZdr.Llama2c
