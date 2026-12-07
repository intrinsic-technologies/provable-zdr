import ProvableZdr.Llama2c.ChatLoop.ChatPersistent
import ProvableZdr.Llama2c.ChatLoop.ForwardFault
import ProvableZdr.Llama2c.ChatLoop.Loop.Select
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeState
import ProvableZdr.Llama2c.MapWeights.Layout
import ProvableZdr.Llama2c.RunState.Layout
import ProvableZdr.Llama2c.Compute.Quantize.Frozen
import ProvableZdr.Llama2c.Compute.Matmul.Frozen
import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.Reciprocal
import ProvableZdr.Llama2c.Compute.Forward.FFN.Reciprocal
import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Machine
import ProvableZdr.Llama2c.Compute.Forward.SwiGLU.Product
import X86Proofs.Program.ReadWrite.LE
import X86Proofs.Program.Entry

/-! Shared compute-level geometry, `.rodata` constant witnesses, and heap/stack/checkpoint
    separation lemmas for the `hq` null-quantization-buffer fault branch at chat forward sites
    (`ForwardSite.HqFaultInput`).

    `HqFault.TransformerCompute` mirrors `Composition.Concrete.TransformerCompute`
    and `ChatLoop.ChatTransformerCompute` field-for-field in a disjoint namespace. -/

namespace ProvableZdr.Llama2c.ChatLoop.HqFault

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Prelude.Bytes
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Compute Compute.Forward
open Compute.Forward.Projection (Outside)
open Main.Cleanup (transformerField modelBase)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-! ### Transformer compute layout matching `TransformerCompute` -/

/-- Exact field-for-field mirror of `Composition.Concrete.TransformerCompute`: `GS = 64` at
    `0x417324`, `ProvableZdr.Llama2c.MapWeights.Object` with exact-size heap allocations, the 7 parsed config
    words at `base + 80`, and `ProvableZdr.Llama2c.RunState.Installed` + `Checked` with exact-size heap
    allocations. -/
structure TransformerCompute (H : HeapState) (m : KernelData) (base : BitVec 64) : Prop where
  gs : Readable m 0x417324 4 ∧ memLoad m 0x417324 32 = 64
  weights : ∃ ptr : ProvableZdr.Llama2c.MapWeights.Allocation → BitVec 64,
    (∀ a, ptr a ≠ 0 ∧ (ptr a, a.bytes) ∈ H.allocs) ∧
    ProvableZdr.Llama2c.MapWeights.Object m (base + 80 + 32) (modelBase m base)
      (ptr .embedding) (fun f => ptr (.descriptor f))
  config : Readable m (base + 80) 28 ∧
    ∀ off value, (off, value) ∈ ([(0, 4096), (4, 11008), (8, 32), (12, 32),
      (16, 32), (20, 32000), (24, 4096)] : List (Nat × Nat)) →
      memLoad m ((base + 80) + BitVec.ofNat 64 off) 32 = BitVec.ofNat 32 value
  state : ∃ ptr : ProvableZdr.Llama2c.RunState.Pointers,
    ProvableZdr.Llama2c.RunState.Installed m (base + 80 + 136) ptr ∧
    ProvableZdr.Llama2c.RunState.Checked ptr ∧
    (∀ f : ProvableZdr.Llama2c.RunState.Field, ptr f = 0 ∨ (ptr f, f.bytes) ∈ H.allocs)

/-! ### Basic `NumDisjoint`, `Within`, and `Calls.Outside` combinators -/

theorem numDisjoint_symm_cg {a b : Range} (h : NumDisjoint a b) : NumDisjoint b a :=
  h.symm

theorem numDisjoint_within_left_cg {a a' b : Range} (w : Within a a') (h : NumDisjoint a' b) :
    NumDisjoint a b :=
  NumDisjoint.within w ⟨Nat.le_refl _, Nat.le_refl _⟩ h

theorem numDisjoint_within_right_cg {a b b' : Range} (w : Within b b') (h : NumDisjoint a b') :
    NumDisjoint a b :=
  NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ w h

theorem outside_nil_cg {r : Range} : Outside r [] := by
  intro w hw; cases hw

theorem outside_cons_cg {r w : Range} {W : List Range}
    (h1 : w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint r w) (h2 : Outside r W) :
    Outside r (w :: W) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz'
  · exact h1
  · exact h2 z hz'

theorem outside_append_cg {r : Range} {W₁ W₂ : List Range}
    (h1 : Outside r W₁) (h2 : Outside r W₂) : Outside r (W₁ ++ W₂) := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact h1 z h
  · exact h2 z h

theorem outside_within_left_cg {a b : Range} {W : List Range} (w : Within a b) (h : Outside b W) :
    Outside a W := by
  intro z hz
  obtain ⟨lim, disj⟩ := h z hz
  exact ⟨lim, numDisjoint_within_left_cg w disj⟩

/-! ### `.rodata` constant witnesses from `RodataAtLaunch` -/

private theorem chunked_bytewise_cg (d : Prelude.Bytes.Chunked) (p n : Nat) :
    d.toListFrom p n = bytesLE n (d.readLEBytewise p n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first : d.toListFrom p (n + 1) = d.getD p :: d.toListFrom (p + 1) n := by
      simp [Prelude.Bytes.Chunked.toListFrom, List.range'_succ]
    rw [first, Prelude.Bytes.Chunked.readLEBytewise, bytesLE]
    have bound := (d.getD p).toNat_lt
    congr 1
    · apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']; omega
    · rw [show ((d.getD p).toNat + 256 * d.readLEBytewise (p + 1) n) / 256 =
        d.readLEBytewise (p + 1) n by omega, ih]

private theorem chunked_wordBytes_cg (d : Prelude.Bytes.Chunked) {p n : Nat} (fit : p + n ≤ d.size) :
    d.toListFrom p n = bytesLE n (d.readLE p n) := by
  simp only [Prelude.Bytes.Chunked.readLE]
  split
  · rename_i within
    have span : min n (d.chunkSize - (d.base + p) % d.chunkSize) = n := Nat.min_eq_left (by omega)
    rw [chunked_toListFrom_eq_read d (by omega) fit]
    simp only [chunkedRead, span, Nat.sub_self, bytesLE, List.append_nil]
  · exact chunked_bytewise_cg ..

private theorem bytesLE_length_cg (n x : Nat) : (bytesLE n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [bytesLE, ih]

private theorem bytesLE_getElem_cg {n x i : Nat} (hi : i < n) :
    (bytesLE n x)[i]'(by rw [bytesLE_length_cg]; exact hi) = UInt8.ofNat (x / 256 ^ i) := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [bytesLE]
    | succ i =>
      have h := ih (x := x / 256) (i := i) (by omega)
      simpa only [bytesLE, List.getElem_cons_succ, Nat.pow_succ, Nat.div_div_eq_div_mul,
        Nat.mul_comm 256] using h

private theorem chunked_byteBound_cg (d : Prelude.Bytes.Chunked) (p n : Nat) :
    d.readLEBytewise p n < 2 ^ (8 * n) := by
  induction n generalizing p with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have e := (d.getD p).toNat_lt
    have lim := ih (p + 1)
    rw [Prelude.Bytes.Chunked.readLEBytewise, show 8 * (n + 1) = 8 * n + 8 by omega,
      Nat.pow_add, show 2 ^ 8 = 256 by decide]
    omega

private theorem chunked_readBound_cg (d : Prelude.Bytes.Chunked) (p n : Nat) :
    d.readLE p n < 2 ^ (8 * n) := by
  simp only [Prelude.Bytes.Chunked.readLE]
  split
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact chunked_byteBound_cg ..

private theorem chunked_readLE_one_cg (d : Prelude.Bytes.Chunked) {p : Nat} (fit : p + 1 ≤ d.size) :
    UInt8.ofNat (d.readLE p 1) = d.getD p := by
  have h := chunked_wordBytes_cg d fit
  have h0 := congrArg (fun bs : List UInt8 => bs[0]?) h
  have hlen : (d.toListFrom p 1).length = 1 := chunked_toListFrom_length d p 1
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [bytesLE_length_cg]; decide)] at h0
  simp only [Prelude.Bytes.Chunked.toListFrom, List.range'_succ, List.range'_zero, List.map_cons,
    List.getElem_cons_zero, bytesLE, Option.some.injEq] at h0
  exact h0.symm

private theorem elfBytes_size_cg : ProvableZdr.Llama2c.elfBytes.size = 107096 := rfl

theorem powfCoefficients_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Rope.Powf.Coefficients m := by
  intro addr bytes lo hi
  refine ⟨ro.access addr bytes lo (by omega), ?_⟩
  have fit : (addr.toNat - 0x400000) + bytes ≤ ProvableZdr.Llama2c.elfBytes.size := by
    rw [elfBytes_size_cg]; omega
  have val := chunked_readBound_cg ProvableZdr.Llama2c.elfBytes (addr.toNat - 0x400000) bytes
  have encoded := chunked_wordBytes_cg ProvableZdr.Llama2c.elfBytes fit
  apply storedByte_injective (Nat.mul_mod_right 8 bytes)
  intro i hi'
  have hiB : i < bytes := by omega
  rw [storedByte_memLoad m addr i hi']
  have addrI : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i :=
    toNat_add_ofNat (by unfold Memory.userLimit; omega) hiB
  have hByte : memByte m (addr + BitVec.ofNat 64 i) = romByte (addr.toNat + i) := by
    rw [ro.byte _ (by rw [addrI]; omega) (by rw [addrI]; omega), addrI]
  have hRom : romByte (addr.toNat + i) = ProvableZdr.Llama2c.elfBytes.getD (addr.toNat - 0x400000 + i) := by
    unfold romByte
    have eqSub : addr.toNat + i - 0x400000 = addr.toNat - 0x400000 + i := by omega
    rw [eqSub]
    exact chunked_readLE_one_cg ProvableZdr.Llama2c.elfBytes (by rw [elfBytes_size_cg]; omega)
  have slice : (ProvableZdr.Llama2c.elfBytes.toListFrom (addr.toNat - 0x400000) bytes)[i]'(by
      simpa only [chunked_toListFrom_length] using hiB) =
      ProvableZdr.Llama2c.elfBytes.getD (addr.toNat - 0x400000 + i) := by
    simp [Prelude.Bytes.Chunked.toListFrom]
  have elem := congrArg (fun bs : List UInt8 => bs[i]?) encoded
  rw [List.getElem?_eq_getElem (by rw [chunked_toListFrom_length]; exact hiB), slice,
    List.getElem?_eq_getElem (by rw [bytesLE_length_cg]; exact hiB), bytesLE_getElem_cg hiB] at elem
  rw [hByte, hRom, Option.some.inj elem]
  unfold Rope.Powf.rom storedByte
  have hDiv : 8 * bytes / 8 = bytes := by omega
  rw [hDiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt val, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

private theorem roAddr_in_bounds {m : KernelData} (ro : RodataAtLaunch m)
    (a : BitVec 64) (n : Nat) (h : 0x413000 ≤ a.toNat ∧ a.toNat + n ≤ 0x415de8) :
    Readable m a n :=
  ro.access a n h.1 h.2

theorem quantizeConstants_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Quantize.Constants Img.place_quantize m :=
  ⟨roAddr_in_bounds ro _ 16 (by decide +kernel), by decide +kernel,
   roAddr_in_bounds ro _ 4 (by decide +kernel)⟩

theorem roundfReads_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Musl.Libm.Roundf.Reads (Musl.Libm.placement Img.place_quantize.sym "roundf") m :=
  ⟨roAddr_in_bounds ro _ 4 (by decide +kernel),
   roAddr_in_bounds ro _ 4 (by decide +kernel),
   roAddr_in_bounds ro _ 4 (by decide +kernel),
   roAddr_in_bounds ro _ 16 (by decide +kernel), by decide +kernel,
   roAddr_in_bounds ro _ 4 (by decide +kernel),
   roAddr_in_bounds ro _ 4 (by decide +kernel),
   roAddr_in_bounds ro _ 16 (by decide +kernel), by decide +kernel⟩

theorem expfReads_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Musl.Libm.Expf.Reads Img.place_expf m := by
  refine ⟨⟨roAddr_in_bounds ro _ 16 (by decide +kernel), by decide +kernel,
    roAddr_in_bounds ro _ 4 (by decide +kernel),
    roAddr_in_bounds ro _ 4 (by decide +kernel)⟩,
    roAddr_in_bounds ro _ 4 (by decide +kernel),
    roAddr_in_bounds ro _ 4 (by decide +kernel),
    roAddr_in_bounds ro _ 8 (by decide +kernel),
    roAddr_in_bounds ro _ 8 (by decide +kernel),
    roAddr_in_bounds ro _ 8 (by decide +kernel),
    roAddr_in_bounds ro _ 8 (by decide +kernel),
    roAddr_in_bounds ro _ 8 (by decide +kernel),
    roAddr_in_bounds ro _ 8 (by decide +kernel), ?_⟩
  intro i hi
  let base : BitVec 64 := Img.place_expf.pc Img.Fn.expf.code 10 + (7 : BitVec 64) +
    (Img.place_expf.rel32 Img.Fn.expf.code 2).signExtend 64
  change Readable m (base + (i <<< 3)) 8
  have hBaseLo : 0x413000 ≤ base.toNat := by decide +kernel
  have hBaseHi : base.toNat + 256 ≤ 0x415de8 := by decide +kernel
  have hSh : (i <<< 3).toNat = 8 * i.toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hAdd : (base + (i <<< 3)).toNat = base.toNat + 8 * i.toNat := by
    rw [BitVec.toNat_add, hSh, Nat.mod_eq_of_lt (by omega)]
  exact ro.access _ 8 (by rw [hAdd]; omega) (by rw [hAdd]; omega)

theorem attNormConsts_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Readable m AttentionNorm.epsilon 4 ∧ Readable m AttentionNorm.one 4 :=
  ⟨roAddr_in_bounds ro _ 4 (by decide +kernel), roAddr_in_bounds ro _ 4 (by decide +kernel)⟩

theorem ffnNormConsts_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Readable m FFN.epsilon 4 ∧ Readable m FFN.one 4 :=
  ⟨roAddr_in_bounds ro _ 4 (by decide +kernel), roAddr_in_bounds ro _ 4 (by decide +kernel)⟩

theorem headsCoeff_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Readable m (Img.place_forward.pc Img.Fn.forward.code 548 + 7 +
      (Img.place_forward.rel32 Img.Fn.forward.code 14).signExtend 64) 8 :=
  roAddr_in_bounds ro _ 8 (by decide +kernel)

theorem swigluConsts_of_rodata {m : KernelData} (ro : RodataAtLaunch m) :
    Readable m (SwiGLU.signAddress Img.place_forward) 16 ∧
    HMod.hMod (SwiGLU.signAddress Img.place_forward).toNat (16 : Nat) = 0 ∧
    Readable m (SwiGLU.oneAddress Img.place_forward) 4 :=
  ⟨roAddr_in_bounds ro _ 16 (by decide +kernel), by decide +kernel,
   roAddr_in_bounds ro _ 4 (by decide +kernel)⟩

theorem quantizeContBelow_cg :
    (Img.place_quantize.pc Img.Fn.quantize.code 53).toNat < Memory.userLimit := by
  unfold Memory.userLimit; decide +kernel

theorem expfRetBelow_cg :
    (Img.place_forward.pc Img.Fn.forward.code 512).toNat < Memory.userLimit := by
  unfold Memory.userLimit; decide +kernel

theorem swigluRetBelow_cg :
    (Img.place_forward.pc Img.Fn.forward.code 896).toNat < Memory.userLimit := by
  unfold Memory.userLimit; decide +kernel

theorem quantizeGS_eq_cg : Quantize.groupSize Img.place_quantize = 0x417324 := rfl
theorem matmulGS_eq_cg : Matmul.groupSize Img.place_matmul = 0x417324 := rfl

/-! ### Mapping `MapWeights.Allocation` and `RunState.Field` into `transformerField` indices `0..25` -/

/-- Exact index in `0..9` of each `ProvableZdr.Llama2c.MapWeights.Allocation` under `transformerField`. -/
def weightAllocIdx : ProvableZdr.Llama2c.MapWeights.Allocation → Nat
  | .descriptor .tokens => 0
  | .embedding => 1
  | .descriptor .query => 2
  | .descriptor .key => 3
  | .descriptor .value => 4
  | .descriptor .attentionOut => 5
  | .descriptor .gate => 6
  | .descriptor .down => 7
  | .descriptor .up => 8
  | .descriptor .classifier => 9

theorem weightAllocIdx_lt (a : ProvableZdr.Llama2c.MapWeights.Allocation) : weightAllocIdx a < 10 := by
  cases a with
  | embedding => decide
  | descriptor f => cases f <;> decide

theorem weightAllocIdx_inj {a b : ProvableZdr.Llama2c.MapWeights.Allocation}
    (h : weightAllocIdx a = weightAllocIdx b) : a = b := by
  cases a with
  | embedding =>
    cases b with
    | embedding => rfl
    | descriptor f => cases f <;> simp [weightAllocIdx] at h
  | descriptor f =>
    cases b with
    | embedding => cases f <;> simp [weightAllocIdx] at h
    | descriptor g => cases f <;> cases g <;> simp [weightAllocIdx] at h <;> rfl

/-- Exact index in `10..25` of each `ProvableZdr.Llama2c.RunState.Field` under `transformerField`. -/
def stateFieldIdx (f : ProvableZdr.Llama2c.RunState.Field) : Nat := 10 + f.ctorIdx

theorem stateFieldIdx_lt (f : ProvableZdr.Llama2c.RunState.Field) : stateFieldIdx f < 26 := by
  cases f <;> decide

theorem stateFieldIdx_ge (f : ProvableZdr.Llama2c.RunState.Field) : 10 ≤ stateFieldIdx f := by
  cases f <;> decide

theorem stateFieldIdx_inj {f g : ProvableZdr.Llama2c.RunState.Field}
    (h : stateFieldIdx f = stateFieldIdx g) : f = g := by
  cases f <;> cases g <;> first | rfl | exact absurd h (by decide)

private theorem weightAlloc_eq_transformerField {m tr file emb desc}
    (obj : ProvableZdr.Llama2c.MapWeights.Object m (tr + 32) file emb desc)
    (a : ProvableZdr.Llama2c.MapWeights.Allocation) :
    (match a with | .embedding => emb | .descriptor f => desc f) =
      transformerField m tr (weightAllocIdx a) := by
  cases a with
  | embedding =>
    have h := obj.tokens
    have addr : tr + 32 + 8 = tr + BitVec.ofNat 64 40 := by bv_omega
    rw [← h, addr]; rfl
  | descriptor f =>
    have h := obj.table f
    have hOff : (32 : BitVec 64) + BitVec.ofNat 64 (ProvableZdr.Llama2c.MapWeights.member f) =
        BitVec.ofNat 64 (let i := weightAllocIdx (.descriptor f)
          if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)) := by
      cases f <;> decide
    unfold transformerField
    dsimp only
    rw [← h, BitVec.add_assoc, hOff]

private theorem stateField_eq_transformerField {m tr ptr}
    (inst : ProvableZdr.Llama2c.RunState.Installed m (tr + 136) ptr) (f : ProvableZdr.Llama2c.RunState.Field) :
    ptr f = transformerField m tr (stateFieldIdx f) := by
  have h := inst.slot f
  have hOff : (136 : BitVec 64) + BitVec.ofNat 64 f.offset =
      BitVec.ofNat 64 (let i := stateFieldIdx f
        if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)) := by
    cases f <;> decide
  unfold transformerField
  rw [← h, BitVec.add_assoc, hOff]

/-! ### Unpacked zone-level geometry at a chat forward site -/

/-- Space- and byte-level geometry at a chat forward state (`k`, `call.mem`, `Entry.run` post-state,
    or `FFN.Incoming.reference`). Separates the 4 address zones:
    1. Stack window (`[top - 32712, top + 56)`), containing `forward`'s active frame `[sp - 256, sp + 376)`
       and `Transformer` `[tr, tr + 264)`;
    2. Static `.rodata` `[0x413000, 0x415de8)` and global `GS` `(0x417324, 4)`;
    3. Checkpoint mapping `(file, 7160352768)`;
    4. All 26 live heap buffers (`wptr` and non-null `sptr`), pairwise disjoint. -/
structure ChatZoneGeom (m : KernelData) (top : BitVec 64) (file : BitVec 64)
    (wptr : ProvableZdr.Llama2c.MapWeights.Allocation → BitVec 64) (sptr : ProvableZdr.Llama2c.RunState.Pointers) : Prop where
  window : Llama2c.Calls.Window m top 32712 56
  stackBase : 0x419000 ≤ top.toNat - 32712
  rodata : RodataAtLaunch m
  gs : Readable m 0x417324 4 ∧ memLoad m 0x417324 32 = 64
  config : Readable m (top - 888) 28 ∧
    ∀ off value, (off, value) ∈ ([(0, 4096), (4, 11008), (8, 32), (12, 32),
      (16, 32), (20, 32000), (24, 4096)] : List (Nat × Nat)) →
      memLoad m ((top - 888) + BitVec.ofNat 64 off) 32 = BitVec.ofNat 32 value
  wObj : ProvableZdr.Llama2c.MapWeights.Object m ((top - 888) + 32) file
    (wptr .embedding) (fun f => wptr (.descriptor f))
  sInst : ProvableZdr.Llama2c.RunState.Installed m ((top - 888) + 136) sptr
  sChecked : ProvableZdr.Llama2c.RunState.Checked sptr
  fileRead : Readable m file Spec.Llama2c.ckptLen
  fileDisjWin : NumDisjoint (file, Spec.Llama2c.ckptLen) (windowRange top 32712 56)
  fileDisjRo : NumDisjoint (file, Spec.Llama2c.ckptLen) (0x413000, 0x2de8)
  fileDisjGs : NumDisjoint (file, Spec.Llama2c.ckptLen) (0x417324, 4)
  wRW : ∀ a, Readable m (wptr a) a.bytes ∧ Writable Img.image.code m (wptr a) a.bytes ∧
    (wptr a).toNat + a.bytes ≤ Memory.userLimit
  sRW : ∀ f, sptr f ≠ 0 → Readable m (sptr f) f.bytes ∧ Writable Img.image.code m (sptr f) f.bytes ∧
    (sptr f).toNat + f.bytes ≤ Memory.userLimit
  wDisjWin : ∀ a, NumDisjoint (wptr a, a.bytes) (windowRange top 32712 56)
  wDisjRo : ∀ a, NumDisjoint (wptr a, a.bytes) (0x413000, 0x2de8)
  wDisjGs : ∀ a, NumDisjoint (wptr a, a.bytes) (0x417324, 4)
  wDisjFile : ∀ a, NumDisjoint (wptr a, a.bytes) (file, Spec.Llama2c.ckptLen)
  sDisjWin : ∀ f, sptr f ≠ 0 → NumDisjoint (sptr f, f.bytes) (windowRange top 32712 56)
  sDisjRo : ∀ f, sptr f ≠ 0 → NumDisjoint (sptr f, f.bytes) (0x413000, 0x2de8)
  sDisjGs : ∀ f, sptr f ≠ 0 → NumDisjoint (sptr f, f.bytes) (0x417324, 4)
  sDisjFile : ∀ f, sptr f ≠ 0 → NumDisjoint (sptr f, f.bytes) (file, Spec.Llama2c.ckptLen)
  sDisjS : ∀ f g, f ≠ g → sptr f ≠ 0 → sptr g ≠ 0 →
    NumDisjoint (sptr f, f.bytes) (sptr g, g.bytes)
  sDisjW : ∀ f a, sptr f ≠ 0 → NumDisjoint (sptr f, f.bytes) (wptr a, a.bytes)
  wDisjW : ∀ a b, a ≠ b → NumDisjoint (wptr a, a.bytes) (wptr b, b.bytes)

private theorem heapAlloc_facts {l entry m H}
    (lay : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (mainBase entry + 968) 32712 56)
    (mh : MainHeapState l entry m H) {a : BitVec 64} {n : Nat} (ha : (a, n) ∈ H.allocs) :
    (Readable m a n ∧ Writable Img.image.code m a n ∧ a.toNat + n ≤ Memory.userLimit) ∧
    NumDisjoint (a, n) (windowRange (mainBase entry + 968) 32712 56) ∧
    NumDisjoint (a, n) (0x413000, 0x2de8) ∧
    NumDisjoint (a, n) (0x417324, 4) ∧
    NumDisjoint (a, n) (modelBase m (mainBase entry), Spec.Llama2c.ckptLen) := by
  obtain ⟨r, hr, ⟨o, hkind⟩, hlo, hhi⟩ := mh.inv.1.allocsGroup (a, n) ha
  have hRW := mh.inv.2.1.rw r hr (by simp [hkind, RegionKind.isRW])
  have hSub : Within (a, n) r.range := ⟨hlo, hhi⟩
  have hCode : (heapEnv l).code = Img.image.code := by
    unfold heapEnv; rfl
  have hRd : Readable m a n := hRW.1.sub hlo hhi
  have hWr : Writable Img.image.code m a n := hCode ▸ hRW.2.sub hlo hhi
  have hLim : a.toNat + n ≤ Memory.userLimit := hRd.1
  have hWin : NumDisjoint (a, n) (windowRange (mainBase entry + 968) 32712 56) := by
    obtain ⟨fx, hfx, fxLo, fxHi⟩ := lay.stackForeign
    exact NumDisjoint.within hSub ⟨fxLo, fxHi⟩ (mh.inv.1.regionsForeign r hr fx hfx)
  have hRoMem : ((0x413000 : BitVec 64), 0x2de8) ∈ (heapEnv l).foreign := by
    unfold heapEnv; simp
  have hDataMem : ((0x416fa0 : BitVec 64), 0x1220) ∈ (heapEnv l).foreign := by
    unfold heapEnv; simp
  have hRo : NumDisjoint (a, n) (0x413000, 0x2de8) :=
    numDisjoint_within_left_cg hSub (mh.inv.1.regionsForeign r hr _ hRoMem)
  have hGs : NumDisjoint (a, n) (0x417324, 4) :=
    NumDisjoint.within hSub (by unfold Within; decide) (mh.inv.1.regionsForeign r hr _ hDataMem)
  have hFile : NumDisjoint (a, n) (modelBase m (mainBase entry), Spec.Llama2c.ckptLen) := by
    have hSubFile : Within (modelBase m (mainBase entry), Spec.Llama2c.ckptLen)
        (memLoad m (mainBase entry + 80 + 272) 64, 7160352768) :=
      ⟨Nat.le_refl _, by dsimp only; unfold modelBase; change _ + 7160348928 ≤ _ + 7160352768; omega⟩
    exact numDisjoint_within_right_cg hSubFile
      (numDisjoint_within_left_cg hSub (mh.mapping.2.2.2.2.1 r hr).symm)
  exact ⟨⟨hRd, hWr, hLim⟩, hWin, hRo, hGs, hFile⟩

private theorem pairwise_symm_forall {α : Type} {R : α → α → Prop} {l : List α}
    (symm : ∀ a b, R a b → R b a) (pw : l.Pairwise R) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    obtain ⟨hd, htl⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact (hne rfl).elim
      · exact hd y hy'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact symm y x (hd x hx')
      · exact ih htl hx' hy'

private theorem allocs_disj_of_ne {E H m a b n k} (inv : HeapInv E m H)
    (ha : (a, n) ∈ H.allocs) (hb : (b, k) ∈ H.allocs) (hne : a ≠ b) :
    NumDisjoint (a, n) (b, k) := by
  have pw := Mallocng.Calloc.allocs_disjoint inv
  have hnePair : (a, n) ≠ (b, k) := fun h => hne (congrArg Prod.fst h)
  exact pairwise_symm_forall (fun _ _ h => h.symm) pw ha hb hnePair

private theorem transformerField_ne_of_idx {l entry m H i j}
    (mh : MainHeapState l entry m H) (hi : i < 26) (hj : j < 26) (hne : i ≠ j)
    (nzi : transformerField m (mainBase entry + 80) i ≠ 0)
    (nzj : transformerField m (mainBase entry + 80) j ≠ 0) :
    transformerField m (mainBase entry + 80) i ≠ transformerField m (mainBase entry + 80) j := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (mh.distinct j hj i hlt nzj).symm
  · exact mh.distinct i hi j hgt nzi

/-- Construct `ChatZoneGeom` directly from `ChatPersistent`, `MainHeapState`, and
    `HqFault.TransformerCompute`. -/
theorem ChatZoneGeom.ofPersistent {l entry m H}
    (p : ChatPersistent l entry m) (mh : MainHeapState l entry m H)
    (comp : TransformerCompute H m (mainBase entry)) :
    ∃ wptr sptr,
      ChatZoneGeom m (mainBase entry + 968) (modelBase m (mainBase entry)) wptr sptr := by
  obtain ⟨wptr, hwAlloc, hwObj⟩ := comp.weights
  obtain ⟨sptr, hsInst, hsChecked, hsAlloc⟩ := comp.state
  have hTrEq : mainBase entry + 80 = (mainBase entry + 968) - 888 := by bv_omega
  have hRoMem : ((0x413000 : BitVec 64), 0x2de8) ∈ (heapEnv l).foreign := by
    unfold heapEnv; simp
  have hDataMem : ((0x416fa0 : BitVec 64), 0x1220) ∈ (heapEnv l).foreign := by
    unfold heapEnv; simp
  have hSubFile : Within (modelBase m (mainBase entry), Spec.Llama2c.ckptLen)
      (memLoad m (mainBase entry + 80 + 272) 64, 7160352768) :=
    ⟨Nat.le_refl _, by dsimp only; unfold modelBase; change _ + 7160348928 ≤ _ + 7160352768; omega⟩
  have hMapFor (r : Range) (hr : r ∈ (heapEnv l).foreign) :
      NumDisjoint (modelBase m (mainBase entry), Spec.Llama2c.ckptLen) r :=
    numDisjoint_within_left_cg hSubFile (mh.mapping.2.2.2.1 r hr)
  have hFileRd : Readable m (modelBase m (mainBase entry)) Spec.Llama2c.ckptLen :=
    mh.mapping.2.2.2.2.2.sub (Nat.le_refl _) (by unfold modelBase; change _ + 7160348928 ≤ _ + 7160352768; omega)
  have hFileWin : NumDisjoint (modelBase m (mainBase entry), Spec.Llama2c.ckptLen)
      (windowRange (mainBase entry + 968) 32712 56) := by
    obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
    exact numDisjoint_within_right_cg ⟨fxLo, fxHi⟩ (hMapFor fx hfx)
  have hFileRo : NumDisjoint (modelBase m (mainBase entry), Spec.Llama2c.ckptLen)
      (0x413000, 0x2de8) :=
    hMapFor _ hRoMem
  have hFileGs : NumDisjoint (modelBase m (mainBase entry), Spec.Llama2c.ckptLen)
      (0x417324, 4) :=
    numDisjoint_within_right_cg (by unfold Within; decide) (hMapFor _ hDataMem)
  have hWfield (a : ProvableZdr.Llama2c.MapWeights.Allocation) :
      wptr a = transformerField m (mainBase entry + 80) (weightAllocIdx a) := by
    have h := weightAlloc_eq_transformerField hwObj a
    cases a <;> exact h
  have hSfield (f : ProvableZdr.Llama2c.RunState.Field) :
      sptr f = transformerField m (mainBase entry + 80) (stateFieldIdx f) :=
    stateField_eq_transformerField hsInst f
  have hSmem (f : ProvableZdr.Llama2c.RunState.Field) (hnz : sptr f ≠ 0) : (sptr f, f.bytes) ∈ H.allocs := by
    rcases hsAlloc f with hz | hm
    · exact (hnz hz).elim
    · exact hm
  refine ⟨wptr, sptr, p.window, p.layout.stackBase, p.rodata, comp.gs,
    hTrEq ▸ comp.config, hTrEq ▸ hwObj, hTrEq ▸ hsInst, hsChecked,
    hFileRd, hFileWin, hFileRo, hFileGs,
    fun a => (heapAlloc_facts p.layout mh (hwAlloc a).2).1,
    fun f hnz => (heapAlloc_facts p.layout mh (hSmem f hnz)).1,
    fun a => (heapAlloc_facts p.layout mh (hwAlloc a).2).2.1,
    fun a => (heapAlloc_facts p.layout mh (hwAlloc a).2).2.2.1,
    fun a => (heapAlloc_facts p.layout mh (hwAlloc a).2).2.2.2.1,
    fun a => (heapAlloc_facts p.layout mh (hwAlloc a).2).2.2.2.2,
    fun f hnz => (heapAlloc_facts p.layout mh (hSmem f hnz)).2.1,
    fun f hnz => (heapAlloc_facts p.layout mh (hSmem f hnz)).2.2.1,
    fun f hnz => (heapAlloc_facts p.layout mh (hSmem f hnz)).2.2.2.1,
    fun f hnz => (heapAlloc_facts p.layout mh (hSmem f hnz)).2.2.2.2,
    ?_, ?_, ?_⟩
  · intro f g hfg hnf hng
    apply allocs_disj_of_ne mh.inv (hSmem f hnf) (hSmem g hng)
    rw [hSfield f, hSfield g]
    exact transformerField_ne_of_idx mh (stateFieldIdx_lt f) (stateFieldIdx_lt g)
      (fun h => hfg (stateFieldIdx_inj h)) (hSfield f ▸ hnf) (hSfield g ▸ hng)
  · intro f a hnf
    apply allocs_disj_of_ne mh.inv (hSmem f hnf) (hwAlloc a).2
    rw [hSfield f, hWfield a]
    exact transformerField_ne_of_idx mh (stateFieldIdx_lt f)
      (Nat.lt_trans (weightAllocIdx_lt a) (by decide))
      (by have := stateFieldIdx_ge f; have := weightAllocIdx_lt a; omega)
      (hSfield f ▸ hnf) (hWfield a ▸ (hwAlloc a).1)
  · intro a b hab
    apply allocs_disj_of_ne mh.inv (hwAlloc a).2 (hwAlloc b).2
    rw [hWfield a, hWfield b]
    exact transformerField_ne_of_idx mh
      (Nat.lt_trans (weightAllocIdx_lt a) (by decide))
      (Nat.lt_trans (weightAllocIdx_lt b) (by decide))
      (fun h => hab (weightAllocIdx_inj h))
      (hWfield a ▸ (hwAlloc a).1) (hWfield b ▸ (hwAlloc b).1)

namespace ChatZoneGeom

variable {m : KernelData} {top file : BitVec 64}
  {wptr : ProvableZdr.Llama2c.MapWeights.Allocation → BitVec 64} {sptr : ProvableZdr.Llama2c.RunState.Pointers}

/-- `forward`'s active stack pointer (`Entry.sp`) relative to `top = mainBase + 968`. -/
def sp (top : BitVec 64) : BitVec 64 := top - 3720

/-- `Transformer` pointer (`mainBase + 80`) relative to `top = mainBase + 968`. -/
def tr (top : BitVec 64) : BitVec 64 := top - 888

theorem tr_eq_mainBase (entry : KernelState) : tr (mainBase entry + 968) = mainBase entry + 80 := by
  unfold tr; bv_omega

theorem sp_eq_entrySp {entry : KernelState} {s : Compute.Greedy.Site} {regs : Regs} {k : KernelData}
    (hSp : word regs 4 = Alloc.sp (chatCaller entry)) :
    Entry.sp (ForwardSite.call s regs k) = sp (mainBase entry + 968) := by
  unfold Entry.sp sp
  rw [ForwardSite.stack, hSp, chatCaller_sp_eq]
  bv_omega

theorem injective (g : ChatZoneGeom m top file wptr sptr) : AllInjective m :=
  g.rodata.inj

theorem top_low (g : ChatZoneGeom m top file wptr sptr) : 32712 ≤ top.toNat :=
  g.window.low

theorem top_high (g : ChatZoneGeom m top file wptr sptr) : top.toNat + 56 ≤ Memory.userLimit :=
  g.window.high

theorem sp_toNat (g : ChatZoneGeom m top file wptr sptr) :
    (sp top).toNat = top.toNat - 3720 :=
  g.window.at_ (k := 3720) (by decide)

theorem tr_toNat (g : ChatZoneGeom m top file wptr sptr) :
    (tr top).toNat = top.toNat - 888 :=
  g.window.at_ (k := 888) (by decide)

theorem sp_sub_toNat (g : ChatZoneGeom m top file wptr sptr) {d : Nat} (hd : d ≤ 28992) :
    (sp top - BitVec.ofNat 64 d).toNat = (sp top).toNat - d := by
  have hLow := g.sp_toNat; have hT := g.top_low
  exact rsp_sub_toNat (by omega)

theorem sp_add_toNat (g : ChatZoneGeom m top file wptr sptr) {off : Nat} (hoff : off ≤ 3720) :
    (sp top + BitVec.ofNat 64 off).toNat = (sp top).toNat + off := by
  have hLow := g.sp_toNat; have hT := g.top_low
  have hEq : sp top + BitVec.ofNat 64 off = top - BitVec.ofNat 64 (3720 - off) := by
    unfold sp
    have h1 : (3720 : BitVec 64) = BitVec.ofNat 64 (3720 - off) + BitVec.ofNat 64 off := by
      rw [← BitVec.ofNat_add, show 3720 - off + off = 3720 by omega]; rfl
    rw [h1]; bv_omega
  rw [hEq, g.window.at_ (by omega), hLow]; omega

theorem window_sub_range (g : ChatZoneGeom m top file wptr sptr) {a : BitVec 64} {n : Nat}
    (hLo : top.toNat - 32712 ≤ a.toNat) (hHi : a.toNat + n ≤ top.toNat + 56) :
    Within (a, n) (windowRange top 32712 56) := by
  unfold Within windowRange
  rw [g.window.base]
  dsimp only
  have hT := g.top_low
  exact ⟨hLo, by omega⟩

theorem stackSub_within_window (g : ChatZoneGeom m top file wptr sptr) {d n : Nat}
    (hd : d ≤ 28992) (hn : n ≤ d + 3720 + 56) :
    Within (sp top - BitVec.ofNat 64 d, n) (windowRange top 32712 56) := by
  have hS := g.sp_toNat; have hSub := g.sp_sub_toNat hd; have hT := g.top_low
  exact g.window_sub_range (by omega) (by omega)

theorem stackAdd_within_window (g : ChatZoneGeom m top file wptr sptr) {off n : Nat}
    (hoff : off ≤ 3720) (hn : off + n ≤ 3720 + 56) :
    Within (sp top + BitVec.ofNat 64 off, n) (windowRange top 32712 56) := by
  have hS := g.sp_toNat; have hAdd := g.sp_add_toNat hoff; have hT := g.top_low
  exact g.window_sub_range (by omega) (by omega)

theorem model_within_window (g : ChatZoneGeom m top file wptr sptr) :
    Within (tr top, 264) (windowRange top 32712 56) := by
  have hM := g.tr_toNat; have hT := g.top_low
  exact g.window_sub_range (by omega) (by omega)

theorem stackSub_read (g : ChatZoneGeom m top file wptr sptr) {d n : Nat}
    (hd : d ≤ 28992) (hn : n ≤ d + 3720 + 56) :
    Readable m (sp top - BitVec.ofNat 64 d) n := by
  have hEq : sp top - BitVec.ofNat 64 d = top - BitVec.ofNat 64 (3720 + d) := by
    unfold sp; rw [BitVec.ofNat_add]; bv_omega
  rw [hEq]
  exact g.window.readAt (k := 3720 + d) (n := n) (by omega) (by omega)

theorem stackSub_write (g : ChatZoneGeom m top file wptr sptr) {d n : Nat}
    (hd : d ≤ 28992) (hn : n ≤ d + 3720) :
    Writable Img.image.code m (sp top - BitVec.ofNat 64 d) n := by
  have hEq : sp top - BitVec.ofNat 64 d = top - BitVec.ofNat 64 (3720 + d) := by
    unfold sp; rw [BitVec.ofNat_add]; bv_omega
  rw [hEq]
  exact g.window.writeAt (k := 3720 + d) (n := n) (by omega) (by omega)

theorem stackAdd_read (g : ChatZoneGeom m top file wptr sptr) {off n : Nat}
    (hoff : off ≤ 3720) (hn : off + n ≤ 3720 + 56) :
    Readable m (sp top + BitVec.ofNat 64 off) n := by
  have hEq : sp top + BitVec.ofNat 64 off = top - BitVec.ofNat 64 (3720 - off) := by
    unfold sp
    have h1 : (3720 : BitVec 64) = BitVec.ofNat 64 (3720 - off) + BitVec.ofNat 64 off := by
      rw [← BitVec.ofNat_add, show 3720 - off + off = 3720 by omega]; rfl
    rw [h1]; bv_omega
  rw [hEq]
  exact g.window.readAt (k := 3720 - off) (n := n) (by omega) (by omega)

theorem stackAdd_write (g : ChatZoneGeom m top file wptr sptr) {off n : Nat}
    (hoff : off ≤ 3720) (hn : off + n ≤ 3720) :
    Writable Img.image.code m (sp top + BitVec.ofNat 64 off) n := by
  have hEq : sp top + BitVec.ofNat 64 off = top - BitVec.ofNat 64 (3720 - off) := by
    unfold sp
    have h1 : (3720 : BitVec 64) = BitVec.ofNat 64 (3720 - off) + BitVec.ofNat 64 off := by
      rw [← BitVec.ofNat_add, show 3720 - off + off = 3720 by omega]; rfl
    rw [h1]; bv_omega
  rw [hEq]
  exact g.window.writeAt (k := 3720 - off) (n := n) (by omega) (by omega)

theorem stack_region (g : ChatZoneGeom m top file wptr sptr) {n : Nat} (hn : n ≤ 3720) :
    Musl.Fmt.Region m (sp top) n :=
  ⟨by simpa using g.stackAdd_read (off := 0) (n := n) (by omega) (by omega),
   by
     have h : Writable Img.code m (sp top + BitVec.ofNat 64 0) n :=
       g.stackAdd_write (off := 0) (n := n) (by omega) (by omega)
     simpa using h,
   fun x y _ _ => g.injective x y trivial trivial⟩

theorem model_read (g : ChatZoneGeom m top file wptr sptr) : Readable m (tr top) 264 :=
  g.window.readAt (k := 888) (n := 264) (by decide) (by decide)

theorem window_disj_rodata (g : ChatZoneGeom m top file wptr sptr) :
    NumDisjoint (0x413000, 0x2de8) (windowRange top 32712 56) := by
  unfold NumDisjoint windowRange
  rw [g.window.base]
  left
  have hSB := g.stackBase
  change 0x413000 + 0x2de8 ≤ top.toNat - 32712
  omega

theorem window_disj_gs (g : ChatZoneGeom m top file wptr sptr) :
    NumDisjoint (0x417324, 4) (windowRange top 32712 56) := by
  unfold NumDisjoint windowRange
  rw [g.window.base]
  left
  have hSB := g.stackBase
  change 0x417324 + 4 ≤ top.toNat - 32712
  omega

theorem window_userLimit (g : ChatZoneGeom m top file wptr sptr) {r : Range}
    (hw : Within r (windowRange top 32712 56)) : r.1.toNat + r.2 ≤ Memory.userLimit := by
  unfold Within windowRange at hw
  rw [g.window.base] at hw
  have hLo := g.top_low
  have hHi := g.top_high
  omega

/-- Transport `ChatZoneGeom` across any `KeptBytes m n W` whose write ranges avoid
    `Transformer` (`tr, 264`), `.rodata` (`0x413000, 0x2de8`), `GS` (`0x417324, 4`),
    and all 9 weight descriptor tables (`wptr (.descriptor f), 16 * f.layers`). -/
theorem afterKept (g : ChatZoneGeom m top file wptr sptr) {n : KernelData} {W : List Range}
    (fr : KeptBytes m n W)
    (hTr : Outside (tr top, 264) W)
    (hRo : Outside (0x413000, 0x2de8) W)
    (hGs : Outside (0x417324, 4) W)
    (hDesc : ∀ f : Weight, Outside (wptr (.descriptor f), 16 * f.layers) W) :
    ChatZoneGeom n top file wptr sptr := by
  have inj := g.injective
  have hWin' : Llama2c.Calls.Window n top 32712 56 :=
    ⟨g.window.low, g.window.high, fr.readable g.window.read, fr.writable g.window.write,
     g.window.injective.of_space fr.space⟩
  have hRo' : RodataAtLaunch n := by
    refine ⟨fun a len lo hi => fr.readable (g.rodata.access a len lo hi), ?_, inj.of_space fr.space⟩
    intro a lo hi
    have hEq := fr.bytes a (by unfold Memory.userLimit; omega) (fun w hw => by
      obtain ⟨lim, disj⟩ := hRo w hw
      exact inj.apart (by unfold Memory.userLimit; omega) lim
        (numDisjoint_within_left_cg (by unfold Within; change 0x413000 ≤ a.toNat ∧ a.toNat + 1 ≤ 0x413000 + 0x2de8; omega) disj))
    exact hEq.trans (g.rodata.byte a lo hi)
  have hGs' : Readable n 0x417324 4 ∧ memLoad n 0x417324 32 = 64 :=
    ⟨fr.readable g.gs.1, (fr.load_disj (a := 0x417324) (n := 32) inj g.gs.1.1 hGs).trans g.gs.2⟩
  have hTrLoad (off bits : Nat) (fit : Fits off (bits / 8) 264) :
      memLoad n (tr top + BitVec.ofNat 64 off) bits = memLoad m (tr top + BitVec.ofNat 64 off) bits :=
    hTr.field fr inj g.model_read fit
  have hCfg' : Readable n (tr top) 28 ∧
      ∀ off value, (off, value) ∈ ([(0, 4096), (4, 11008), (8, 32), (12, 32),
        (16, 32), (20, 32000), (24, 4096)] : List (Nat × Nat)) →
        memLoad n (tr top + BitVec.ofNat 64 off) 32 = BitVec.ofNat 32 value := by
    refine ⟨fr.readable g.config.1, fun off val hmem => ?_⟩
    have hFit : off + 4 ≤ 28 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h | h | h <;> omega
    exact (hTrLoad off 32 ⟨by decide, by omega⟩).trans (g.config.2 off val hmem)
  have hWLoad (off : Nat) (hoff : off + 8 ≤ 104) :
      memLoad n ((tr top + 32) + BitVec.ofNat 64 off) 64 =
        memLoad m ((tr top + 32) + BitVec.ofNat 64 off) 64 := by
    have addr : (tr top + 32) + BitVec.ofNat 64 off = tr top + BitVec.ofNat 64 (32 + off) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [addr]; exact hTrLoad (32 + off) 64 ⟨by decide, by omega⟩
  have hWObj' : ProvableZdr.Llama2c.MapWeights.Object n (tr top + 32) file
      (wptr .embedding) (fun f => wptr (.descriptor f)) := by
    refine ⟨fr.readable g.wObj.read,
      (hWLoad 8 (by decide)).trans g.wObj.tokens,
      (hWLoad 16 (by decide)).trans g.wObj.rmsAtt,
      (hWLoad 24 (by decide)).trans g.wObj.rmsFfn,
      (hWLoad 88 (by decide)).trans g.wObj.rmsFinal,
      fun f => (hWLoad (ProvableZdr.Llama2c.MapWeights.member f) (by cases f <;> decide)).trans (g.wObj.table f),
      fun f => ?_⟩
    have hDescRd : Readable m (wptr (.descriptor f)) (16 * f.layers) := (g.wRW (.descriptor f)).1
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hEq := (hDesc f).field fr inj hDescRd (off := 16 * i) (bits := 64)
        ⟨by decide, by omega⟩
      exact hEq.trans ((g.wObj.entries f).quant i hi)
    · have hEq := (hDesc f).field fr inj hDescRd (off := 16 * i + 8) (bits := 64)
        ⟨by decide, by omega⟩
      have addr : ProvableZdr.Llama2c.MapWeights.slot (wptr (.descriptor f)) i + 8 =
          wptr (.descriptor f) + BitVec.ofNat 64 (16 * i + 8) := by
        unfold ProvableZdr.Llama2c.MapWeights.slot; rw [BitVec.ofNat_add]; bv_omega
      rw [addr]; exact hEq.trans (addr ▸ (g.wObj.entries f).scale i hi)
  have hSInst' : ProvableZdr.Llama2c.RunState.Installed n (tr top + 136) sptr := by
    refine ⟨fr.readable g.sInst.readable, fun f => ?_⟩
    have addr : (tr top + 136) + BitVec.ofNat 64 f.offset =
        tr top + BitVec.ofNat 64 (136 + f.offset) := by
      rw [BitVec.ofNat_add]; bv_omega
    have hFit : 136 + f.offset + 8 ≤ 264 := by cases f <;> decide
    rw [addr]; exact (hTrLoad (136 + f.offset) 64 ⟨by decide, hFit⟩).trans (addr ▸ g.sInst.slot f)
  exact ⟨hWin', g.stackBase, hRo', hGs', hCfg', hWObj', hSInst', g.sChecked,
    fr.readable g.fileRead, g.fileDisjWin, g.fileDisjRo, g.fileDisjGs,
    fun a => ⟨fr.readable (g.wRW a).1, fr.writable (g.wRW a).2.1, (g.wRW a).2.2⟩,
    fun f hnz => ⟨fr.readable (g.sRW f hnz).1, fr.writable (g.sRW f hnz).2.1, (g.sRW f hnz).2.2⟩,
    g.wDisjWin, g.wDisjRo, g.wDisjGs, g.wDisjFile,
    g.sDisjWin, g.sDisjRo, g.sDisjGs, g.sDisjFile, g.sDisjS, g.sDisjW, g.wDisjW⟩

/-! ### Config, weight, and RunState load equations -/

theorem load_dim (g : ChatZoneGeom m top file wptr sptr) : memLoad m (tr top) 32 = 4096 := by
  unfold tr; simpa using g.config.2 0 4096 (by decide)

theorem load_hidden (g : ChatZoneGeom m top file wptr sptr) : memLoad m (tr top + 4) 32 = 11008 :=
  g.config.2 4 11008 (by decide)

theorem load_layers (g : ChatZoneGeom m top file wptr sptr) : memLoad m (tr top + 8) 32 = 32 :=
  g.config.2 8 32 (by decide)

theorem load_heads (g : ChatZoneGeom m top file wptr sptr) : memLoad m (tr top + 12) 32 = 32 :=
  g.config.2 12 32 (by decide)

theorem load_kvHeads (g : ChatZoneGeom m top file wptr sptr) : memLoad m (tr top + 16) 32 = 32 :=
  g.config.2 16 32 (by decide)

theorem load_seqLen (g : ChatZoneGeom m top file wptr sptr) : memLoad m (tr top + 24) 32 = 4096 :=
  g.config.2 24 4096 (by decide)

theorem load_tokens (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 40) 64 = wptr .embedding := by
  have h : memLoad m (tr top + 32 + 8) 64 = wptr .embedding := g.wObj.tokens
  have addr : tr top + 32 + 8 = tr top + 40 := by bv_omega
  rwa [addr] at h

theorem load_rmsAtt (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 48) 64 = file + 256 := by
  have h : memLoad m (tr top + 32 + 16) 64 = file + 256 := g.wObj.rmsAtt
  have addr : tr top + 32 + 16 = tr top + 48 := by bv_omega
  rwa [addr] at h

theorem load_rmsFfn (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 56) 64 = file + 524544 := by
  have h : memLoad m (tr top + 32 + 24) 64 = file + 524544 := g.wObj.rmsFfn
  have addr : tr top + 32 + 24 = tr top + 56 := by bv_omega
  rwa [addr] at h

theorem load_weightTable (g : ChatZoneGeom m top file wptr sptr) (f : Weight) :
    memLoad m (tr top + BitVec.ofNat 64 (32 + ProvableZdr.Llama2c.MapWeights.member f)) 64 =
      wptr (.descriptor f) := by
  have h : memLoad m ((tr top + 32) + BitVec.ofNat 64 (ProvableZdr.Llama2c.MapWeights.member f)) 64 =
      wptr (.descriptor f) := g.wObj.table f
  have addr : (tr top + 32) + BitVec.ofNat 64 (ProvableZdr.Llama2c.MapWeights.member f) =
      tr top + BitVec.ofNat 64 (32 + ProvableZdr.Llama2c.MapWeights.member f) := by
    rw [BitVec.ofNat_add]; bv_omega
  rwa [addr] at h

theorem load_state (g : ChatZoneGeom m top file wptr sptr) (f : ProvableZdr.Llama2c.RunState.Field) :
    memLoad m (tr top + BitVec.ofNat 64 (136 + f.offset)) 64 = sptr f := by
  have h : memLoad m ((tr top + 136) + BitVec.ofNat 64 f.offset) 64 = sptr f := g.sInst.slot f
  have addr : (tr top + 136) + BitVec.ofNat 64 f.offset =
      tr top + BitVec.ofNat 64 (136 + f.offset) := by
    rw [BitVec.ofNat_add]; bv_omega
  rwa [addr] at h

theorem load_wQuery (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 64) 64 = wptr (.descriptor .query) := by
  have h := g.load_weightTable .query
  rwa [show 32 + ProvableZdr.Llama2c.MapWeights.member .query = 64 by decide] at h

theorem load_wKey (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 72) 64 = wptr (.descriptor .key) := by
  have h := g.load_weightTable .key
  rwa [show 32 + ProvableZdr.Llama2c.MapWeights.member .key = 72 by decide] at h

theorem load_wValue (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 80) 64 = wptr (.descriptor .value) := by
  have h := g.load_weightTable .value
  rwa [show 32 + ProvableZdr.Llama2c.MapWeights.member .value = 80 by decide] at h

theorem load_wAttOut (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 88) 64 = wptr (.descriptor .attentionOut) := by
  have h := g.load_weightTable .attentionOut
  rwa [show 32 + ProvableZdr.Llama2c.MapWeights.member .attentionOut = 88 by decide] at h

theorem load_wGate (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 96) 64 = wptr (.descriptor .gate) := by
  have h := g.load_weightTable .gate
  rwa [show 32 + ProvableZdr.Llama2c.MapWeights.member .gate = 96 by decide] at h

theorem load_wDown (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 104) 64 = wptr (.descriptor .down) := by
  have h := g.load_weightTable .down
  rwa [show 32 + ProvableZdr.Llama2c.MapWeights.member .down = 104 by decide] at h

theorem load_wUp (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 112) 64 = wptr (.descriptor .up) := by
  have h := g.load_weightTable .up
  rwa [show 32 + ProvableZdr.Llama2c.MapWeights.member .up = 112 by decide] at h

theorem load_x (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 136) 64 = sptr .x := by
  have h := g.load_state .x
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.x.offset = 136 by decide] at h

theorem load_xb (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 144) 64 = sptr .xb := by
  have h := g.load_state .xb
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.xb.offset = 144 by decide] at h

theorem load_xb2 (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 152) 64 = sptr .xb2 := by
  have h := g.load_state .xb2
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.xb2.offset = 152 by decide] at h

theorem load_hb (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 160) 64 = sptr .hb := by
  have h := g.load_state .hb
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.hb.offset = 160 by decide] at h

theorem load_hb2 (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 168) 64 = sptr .hb2 := by
  have h := g.load_state .hb2
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.hb2.offset = 168 by decide] at h

theorem load_xq (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 176) 64 = sptr .xq := by
  have h := g.load_state .xq
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.xq.offset = 176 by decide] at h

theorem load_xs (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 184) 64 = sptr .xs := by
  have h := g.load_state .xs
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.xs.offset = 184 by decide] at h

theorem load_hq (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 192) 64 = sptr .hq := by
  have h := g.load_state .hq
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.hq.offset = 192 by decide] at h

theorem load_hs (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 200) 64 = sptr .hs := by
  have h := g.load_state .hs
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.hs.offset = 200 by decide] at h

theorem load_q (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 208) 64 = sptr .q := by
  have h := g.load_state .q
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.q.offset = 208 by decide] at h

theorem load_k (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 216) 64 = sptr .k := by
  have h := g.load_state .k
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.k.offset = 216 by decide] at h

theorem load_v (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 224) 64 = sptr .v := by
  have h := g.load_state .v
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.v.offset = 224 by decide] at h

theorem load_att (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 232) 64 = sptr .att := by
  have h := g.load_state .att
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.att.offset = 232 by decide] at h

theorem load_logits (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 240) 64 = sptr .logits := by
  have h := g.load_state .logits
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.logits.offset = 240 by decide] at h

theorem load_keyCache (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 248) 64 = sptr .keyCache := by
  have h := g.load_state .keyCache
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.keyCache.offset = 248 by decide] at h

theorem load_valueCache (g : ChatZoneGeom m top file wptr sptr) :
    memLoad m (tr top + 256) 64 = sptr .valueCache := by
  have h := g.load_state .valueCache
  rwa [show 136 + ProvableZdr.Llama2c.RunState.Field.valueCache.offset = 256 by decide] at h

theorem checked_ne_zero (g : ChatZoneGeom m top file wptr sptr) (f : ProvableZdr.Llama2c.RunState.Field)
    (h : f.checked = true) : sptr f ≠ 0 :=
  g.sChecked f h

theorem load_weightQuant (g : ChatZoneGeom m top file wptr sptr) (f : Weight) {layer : Nat}
    (hl : layer < f.layers) :
    memLoad m (wptr (.descriptor f) + BitVec.ofNat 64 (16 * layer)) 64 =
      file + BitVec.ofNat 64 (f.tensor layer) :=
  (g.wObj.entries f).quant layer hl

theorem load_weightScale (g : ChatZoneGeom m top file wptr sptr) (f : Weight) {layer : Nat}
    (hl : layer < f.layers) :
    memLoad m (wptr (.descriptor f) + BitVec.ofNat 64 (16 * layer) + 8) 64 =
      file + BitVec.ofNat 64 (f.tensor layer + f.values) := by
  have h := (g.wObj.entries f).scale layer hl
  have addr : file + BitVec.ofNat 64 (f.tensor layer) + BitVec.ofNat 64 f.values =
      file + BitVec.ofNat 64 (f.tensor layer + f.values) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  exact h.trans addr

/-- Build `Projection.MemoryPre` for any layer-0 quantized matmul (`q, k, v, wo, w1, w3`)
    whose input is `xq` (`sptr .xq`, `sptr .xs`), descriptor is `tr + 176`, weight descriptor
    is `wptr (.descriptor f)` at layer 0, and output is a non-null checked buffer `sptr outF`. -/
theorem projectionMemoryPre (g : ChatZoneGeom m top file wptr sptr)
    (f : Weight) (outF : ProvableZdr.Llama2c.RunState.Field)
    (hCols : f.cols = 4096) (hRows : 4 * f.rows = outF.bytes)
    (hOutNe : sptr outF ≠ 0) (hXqNe : sptr .xq ≠ 0) (hXsNe : sptr .xs ≠ 0)
    (hLayer : 0 < f.layers) :
    Projection.MemoryPre Img.image.code Img.place_matmul m
      ⟨f, 0, file, sptr .xq, sptr .xs, tr top + 176, wptr (.descriptor f) + 0, sptr outF, sp top⟩ := by
  have hSpNat := g.sp_toNat; have hT := g.top_low; have hTrNat := g.tr_toNat
  have hBotEq : (Projection.Matrix.bottom
      ⟨f, 0, file, sptr .xq, sptr .xs, tr top + 176, wptr (.descriptor f) + 0, sptr outF, sp top⟩) =
      sp top - 128 := by
    unfold Projection.Matrix.bottom; bv_omega
  have hDescNat : (tr top + 176).toNat = (tr top).toNat + 176 :=
    toNat_add_ofNat g.model_read.1 (by decide)
  have hDescWin : Within (tr top + 176, 16) (windowRange top 32712 56) :=
    g.window_sub_range (by omega) (by omega)
  have hBotWin : Within (sp top - 128, 128) (windowRange top 32712 56) :=
    g.stackSub_within_window (by decide) (by decide)
  have hBotNat : (sp top - 128).toNat = (sp top).toNat - 128 :=
    g.sp_sub_toNat (by decide)
  have hWtFit : Within (wptr (.descriptor f) + 0, 16)
      (wptr (.descriptor f), (ProvableZdr.Llama2c.MapWeights.Allocation.descriptor f).bytes) := by
    rw [show wptr (.descriptor f) + 0 = wptr (.descriptor f) by bv_omega]
    unfold Within
    dsimp only [ProvableZdr.Llama2c.MapWeights.Allocation.bytes]
    exact ⟨Nat.le_refl _, by omega⟩
  have hXqRW := g.sRW .xq hXqNe
  have hXsRW := g.sRW .xs hXsNe
  have hOutRW := g.sRW outF hOutNe
  have hWtRW := g.wRW (.descriptor f)
  have hXsBytes : ProvableZdr.Llama2c.RunState.Field.xs.bytes = 16384 := rfl
  refine ⟨hLayer, by dsimp only; omega,
    hBotEq ▸ g.stackSub_read (d := 128) (n := 128) (by decide) (by decide),
    hBotEq ▸ g.stackSub_write (d := 128) (n := 128) (by decide) (by decide),
    g.fileRead,
    by rw [hCols]; exact hXqRW.1,
    by rw [hCols]; exact hXsRW.1.sub (Nat.le_refl _) (by dsimp only; rw [hXsBytes]; omega),
    by rw [hRows]; exact hOutRW.2.1,
    (⟨by decide, by decide⟩ : Fits 176 16 264).read g.model_read,
    by simpa using hWtRW.1.sub (Nat.le_refl _) (by dsimp only [ProvableZdr.Llama2c.MapWeights.Allocation.bytes]; omega),
    g.load_xq,
    by
      dsimp only
      have addr : tr top + 176 + 8 = tr top + 184 := by bv_omega
      rw [addr]; exact g.load_xs,
    by simpa [Projection.Matrix.buffers, Matmul.Buffers.weightQ] using g.load_weightQuant f hLayer,
    by simpa [Projection.Matrix.buffers, Matmul.Buffers.weightS] using g.load_weightScale f hLayer,
    by rw [matmulGS_eq_cg]; exact g.gs.1,
    by rw [matmulGS_eq_cg]; exact g.gs.2,
    by rw [hBotEq, matmulGS_eq_cg]; exact numDisjoint_within_right_cg hBotWin g.window_disj_gs,
    by rw [hBotEq, hRows]; exact (numDisjoint_within_right_cg hBotWin (g.sDisjWin outF hOutNe)).symm,
    by rw [hBotEq]; unfold NumDisjoint; right; dsimp only; omega,
    by
      rw [hBotEq]
      exact numDisjoint_within_left_cg hWtFit
        (numDisjoint_within_right_cg hBotWin (g.wDisjWin (.descriptor f))),
    by rw [hRows]; exact (numDisjoint_within_right_cg hDescWin (g.sDisjWin outF hOutNe)).symm,
    by rw [hRows]; exact (numDisjoint_within_right_cg hWtFit (g.sDisjW outF (.descriptor f) hOutNe)).symm,
    g.injective⟩

/-- Build full `Quantization.Space` for `xq` (`n = 4096`, `input = xb`, `desc = tr + 176`)
    when `xq ≠ 0 ∧ xs ≠ 0`. -/
theorem quantizeSpaceXq (g : ChatZoneGeom m top file wptr sptr)
    (hXqNe : sptr .xq ≠ 0) (hXsNe : sptr .xs ≠ 0) :
    Quantization.Space Img.image.code Img.place_quantize m
      ⟨sp top, sptr .xb, tr top + 176, sptr .xq, sptr .xs, 4096⟩ := by
  have hSpNat := g.sp_toNat; have hT := g.top_low; have hTrNat := g.tr_toNat
  have hXbNe := g.checked_ne_zero .xb rfl
  have hXbRW := g.sRW .xb hXbNe
  have hXqRW := g.sRW .xq hXqNe
  have hXsRW := g.sRW .xs hXsNe
  have hDescNat : (tr top + 176).toNat = (tr top).toNat + 176 :=
    toNat_add_ofNat g.model_read.1 (by decide)
  have hDescWin : Within (tr top + 176, 16) (windowRange top 32712 56) :=
    g.window_sub_range (by omega) (by omega)
  have hBot92Win : Within (sp top - 92, 92) (windowRange top 32712 56) :=
    g.stackSub_within_window (by decide) (by decide)
  have hBot84Win : Within (sp top - 92, 84) (windowRange top 32712 56) :=
    g.stackSub_within_window (by decide) (by decide)
  have hBufSpEq : sp top - 8 - 72 = sp top - 80 := by bv_omega
  have hBufSub12Eq : sp top - 8 - 72 - 12 = sp top - 92 := by bv_omega
  have hBufAdd8Eq : sp top - 8 - 72 + 8 = sp top - 72 := by bv_omega
  have hBotEq : Quantization.Layout.bottom
      ⟨sp top, sptr .xb, tr top + 176, sptr .xq, sptr .xs, 4096⟩ = sp top - 92 := by
    unfold Quantization.Layout.bottom; bv_omega
  have hSpSub80 : (sp top - 80).toNat = (sp top).toNat - 80 := g.sp_sub_toNat (by decide)
  have hSpSub92 : (sp top - 92).toNat = (sp top).toNat - 92 := g.sp_sub_toNat (by decide)
  have hSpSub72 : (sp top - 72).toNat = (sp top).toNat - 72 := g.sp_sub_toNat (by decide)
  have hMid28Win : Within (sp top - 92, 28) (windowRange top 32712 56) :=
    g.stackSub_within_window (by decide) (by decide)
  have hMid12Win : Within (sp top - 92, 12) (windowRange top 32712 56) :=
    g.stackSub_within_window (by decide) (by decide)
  have hSlot8Win : Within (sp top - 72, 4) (windowRange top 32712 56) :=
    g.stackSub_within_window (by decide) (by decide)
  have hXsBytes : ProvableZdr.Llama2c.RunState.Field.xs.bytes = 16384 := rfl
  have hXsSub : Within (sptr .xs, 4 * (4096 / 64)) (sptr .xs, ProvableZdr.Llama2c.RunState.Field.xs.bytes) :=
    ⟨Nat.le_refl _, by dsimp only; rw [hXsBytes]; omega⟩
  have hDescEq : ∀ w ∈ (Quantization.Layout.buffers
      ⟨sp top, sptr .xb, tr top + 176, sptr .xq, sptr .xs, 4096⟩).writes,
      NumDisjoint (tr top + 176, 16) w := by
    intro w hw
    simp only [Quantization.Layout.buffers, Quantize.Buffers.writes, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [hBufSub12Eq]; unfold NumDisjoint; right; dsimp only; omega
    · rw [hBufAdd8Eq]; unfold NumDisjoint; right; dsimp only; omega
    · exact (numDisjoint_within_right_cg hDescWin (g.sDisjWin .xq hXqNe)).symm
    · exact (numDisjoint_within_left_cg hXsSub (numDisjoint_within_right_cg hDescWin (g.sDisjWin .xs hXsNe))).symm
  have hGsEq : ∀ w ∈ (Quantization.Layout.buffers
      ⟨sp top, sptr .xb, tr top + 176, sptr .xq, sptr .xs, 4096⟩).writes,
      NumDisjoint (Quantize.groupSize Img.place_quantize, 4) w := by
    intro w hw
    rw [quantizeGS_eq_cg]
    simp only [Quantization.Layout.buffers, Quantize.Buffers.writes, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [hBufSub12Eq]; exact numDisjoint_within_right_cg hMid12Win g.window_disj_gs
    · rw [hBufAdd8Eq]; exact numDisjoint_within_right_cg hSlot8Win g.window_disj_gs
    · exact (g.sDisjGs .xq hXqNe).symm
    · exact (numDisjoint_within_left_cg hXsSub (g.sDisjGs .xs hXsNe)).symm
  refine ⟨⟨Or.inl rfl, by change 12 ≤ (sp top - 8 - 72).toNat; rw [hBufSpEq, hSpSub80]; omega,
    by change Readable m (sp top - 8 - 72 - 12) 28; rw [hBufSub12Eq]
       exact g.stackSub_read (d := 92) (n := 28) (by decide) (by decide),
    by change Writable Img.image.code m (sp top - 8 - 72 - 12) 28; rw [hBufSub12Eq]
       exact g.stackSub_write (d := 92) (n := 28) (by decide) (by decide),
    hXbRW.1, hXqRW.2.1,
    hXsRW.2.1.sub (Nat.le_refl _) (by dsimp only [Quantization.Layout.buffers]; rw [hXsBytes]; omega),
    (⟨by decide, by decide⟩ : Fits 176 16 264).read g.model_read,
    g.load_xq,
    by
      dsimp only [Quantization.Layout.buffers]
      have addr : tr top + 176 + 8 = tr top + 184 := by bv_omega
      rw [addr]; exact g.load_xs,
    by rw [quantizeGS_eq_cg]; exact g.gs.1,
    by rw [quantizeGS_eq_cg]; exact g.gs.2,
    hDescEq, hGsEq,
    by change NumDisjoint (sp top - 8 - 72 - 12, 28) (sptr .xq, 4096)
       rw [hBufSub12Eq]; exact (numDisjoint_within_right_cg hMid28Win (g.sDisjWin .xq hXqNe)).symm,
    by change NumDisjoint (sp top - 8 - 72 - 12, 28) (sptr .xs, 4 * (4096 / 64))
       rw [hBufSub12Eq]
       exact (numDisjoint_within_left_cg hXsSub (numDisjoint_within_right_cg hMid28Win (g.sDisjWin .xs hXsNe))).symm,
    g.injective, roundfReads_of_rodata g.rodata, quantizeContBelow_cg⟩,
    quantizeConstants_of_rodata g.rodata, by dsimp only; omega,
    hBotEq ▸ g.stackSub_read (d := 92) (n := 92) (by decide) (by decide),
    hBotEq ▸ g.stackSub_write (d := 92) (n := 92) (by decide) (by decide),
    by rw [hBotEq]; unfold NumDisjoint; right; dsimp only; omega,
    by rw [hBotEq, quantizeGS_eq_cg]; exact numDisjoint_within_right_cg hBot84Win g.window_disj_gs,
    by rw [hBotEq]; exact (numDisjoint_within_right_cg hBot92Win (g.sDisjWin .xq hXqNe)).symm,
    by rw [hBotEq]; exact (numDisjoint_within_left_cg hXsSub (numDisjoint_within_right_cg hBot92Win (g.sDisjWin .xs hXsNe))).symm⟩

/-- Build `Quantization.FaultSpace` for `hq` (`n = 11008`, `input = hb`, `desc = tr + 192`),
    without requiring `sptr .hq ≠ 0` or `sptr .hs ≠ 0`! -/
theorem quantizeFaultSpaceHq (g : ChatZoneGeom m top file wptr sptr) :
    Quantization.FaultSpace Img.image.code Img.place_quantize m
      ⟨sp top, sptr .hb, tr top + 192, sptr .hq, sptr .hs, 11008⟩ := by
  have hSpNat := g.sp_toNat; have hT := g.top_low; have hTrNat := g.tr_toNat
  have hHbNe := g.checked_ne_zero .hb rfl
  have hHbRW := g.sRW .hb hHbNe
  have hDescNat : (tr top + 192).toNat = (tr top).toNat + 192 :=
    toNat_add_ofNat g.model_read.1 (by decide)
  have hDescWin : Within (tr top + 192, 16) (windowRange top 32712 56) :=
    g.window_sub_range (by omega) (by omega)
  have hBot92Win : Within (sp top - 92, 92) (windowRange top 32712 56) :=
    g.stackSub_within_window (by decide) (by decide)
  have hBot84Win : Within (sp top - 92, 84) (windowRange top 32712 56) :=
    g.stackSub_within_window (by decide) (by decide)
  have hBufSpEq : sp top - 8 - 72 = sp top - 80 := by bv_omega
  have hBufSub12Eq : sp top - 8 - 72 - 12 = sp top - 92 := by bv_omega
  have hBotEq : Quantization.Layout.bottom
      ⟨sp top, sptr .hb, tr top + 192, sptr .hq, sptr .hs, 11008⟩ = sp top - 92 := by
    unfold Quantization.Layout.bottom; bv_omega
  have hSpSub80 : (sp top - 80).toNat = (sp top).toNat - 80 := g.sp_sub_toNat (by decide)
  have hSpSub92 : (sp top - 92).toNat = (sp top).toNat - 92 := g.sp_sub_toNat (by decide)
  have hMid28Win : Within (sp top - 92, 28) (windowRange top 32712 56) :=
    g.stackSub_within_window (by decide) (by decide)
  have hHsBytes : ProvableZdr.Llama2c.RunState.Field.hs.bytes = 44032 := rfl
  have hHsSub : Within (sptr .hs, 4) (sptr .hs, ProvableZdr.Llama2c.RunState.Field.hs.bytes) :=
    ⟨Nat.le_refl _, by dsimp only; rw [hHsBytes]; omega⟩
  refine ⟨⟨Or.inr rfl, by change 12 ≤ (sp top - 8 - 72).toNat; rw [hBufSpEq, hSpSub80]; omega,
    by change Readable m (sp top - 8 - 72 - 12) 28; rw [hBufSub12Eq]
       exact g.stackSub_read (d := 92) (n := 28) (by decide) (by decide),
    by change Writable Img.image.code m (sp top - 8 - 72 - 12) 28; rw [hBufSub12Eq]
       exact g.stackSub_write (d := 92) (n := 28) (by decide) (by decide),
    hHbRW.1,
    fun hne => (g.sRW .hs hne).2.1.sub (Nat.le_refl _) (by dsimp only [Quantization.Layout.buffers]; rw [hHsBytes]; omega),
    (⟨by decide, by decide⟩ : Fits 192 16 264).read g.model_read,
    g.load_hq,
    by
      dsimp only [Quantization.Layout.buffers]
      have addr : tr top + 192 + 8 = tr top + 200 := by bv_omega
      rw [addr]; exact g.load_hs,
    by rw [quantizeGS_eq_cg]; exact g.gs.1,
    by rw [quantizeGS_eq_cg]; exact g.gs.2,
    fun hne => (numDisjoint_within_left_cg hHsSub (numDisjoint_within_right_cg hDescWin (g.sDisjWin .hs hne))).symm,
    fun hne => by
      change NumDisjoint (sp top - 8 - 72 - 12, 28) (sptr .hs, 4)
      rw [hBufSub12Eq]
      exact (numDisjoint_within_left_cg hHsSub (numDisjoint_within_right_cg hMid28Win (g.sDisjWin .hs hne))).symm,
    g.injective,
    fun _ => roundfReads_of_rodata g.rodata,
    quantizeContBelow_cg⟩,
    quantizeConstants_of_rodata g.rodata, by dsimp only; omega,
    hBotEq ▸ g.stackSub_read (d := 92) (n := 92) (by decide) (by decide),
    hBotEq ▸ g.stackSub_write (d := 92) (n := 92) (by decide) (by decide),
    by rw [hBotEq]; unfold NumDisjoint; right; dsimp only; omega,
    by rw [hBotEq, quantizeGS_eq_cg]; exact numDisjoint_within_right_cg hBot84Win g.window_disj_gs,
    fun hne => by rw [hBotEq]; exact (numDisjoint_within_left_cg hHsSub (numDisjoint_within_right_cg hBot92Win (g.sDisjWin .hs hne))).symm⟩

end ChatZoneGeom

end ProvableZdr.Llama2c.ChatLoop.HqFault
