import ProvableZdr.Llama2c.Img.Evals467
import ProvableZdr.Llama2c.Img.Evals468
import ProvableZdr.Llama2c.Img.Evals469
import ProvableZdr.Llama2c.Musl.Fn.CycleContent

/-!
# Function 2 (musl routine with nested loops and calls): `cycle`

`cycle(size_t width, unsigned char *ar[], int n)` (`0x4102b4` in `runq`, musl `src/stdlib/qsort.c`,
42 lifted instructions, 11 blocks, 304-byte stack frame including a 256-byte local buffer `tmp[256]`,
5 callee-saved pushes, nested outer/inner loops, and two `call memcpy` sites inside the loops):
- `b0` (2): `cmp edx, 1; je b10` (early return when `n = 1`);
- `b10` (1): `ret`;
- `b1` (12): push `r14, r13, r12, rbp, rbx`; `sub rsp, 0x100`; `r14 := ar`; `r13 := width`;
  `r12 := ar + 8*n`; `ar[n] := rsp` (`tmp`); `jmp b6`;
- `b6` (2): `test r13, r13; je b9` (outer loop: while `rem ≠ 0`);
- `b7` (8): `l := min(rem, 256)`; `call memcpy(ar[n], ar[0], l)` -> `b8`;
- `b8` (1): `jmp b4`;
- `b4` (2): `cmp rbx, r12; jne b2` (inner loop: `i < n`);
- `b2` (4): `call memcpy(ar[i], ar[i+1], l)` -> `b3`;
- `b3` (2): `ar[i] += l; rbx += 8; jmp b4`;
- `b5` (1): `rem -= l; jmp b6`;
- `b9` (7): `add rsp, 0x100`; pop `rbx, rbp, r12, r13, r14`; `ret`.

**Contract (`cycleSpec`)**: parameterized over any counted `memcpy` contract (`cycle_within_of`),
then instantiated with `memcpy_within` (`cycle_within`). From `AllInjective m`, `DF = 0`,
`1 ≤ n < 2^31`, readable/writable 304-byte stack frame + 8-byte return slot, readable/writable
pointer array `ar[0..n]` holding `n` pairwise-disjoint element buffers `(ptrs k, width)`, all
mutually disjoint:
- returns within `Cycle.bound B256 width n` steps;
- preserves `Call.Returns` (return tag, `RSP + 8`, all 6 callee-saved GPRs, `FS`, `MXCSR` controls)
  and `DF`;
- writes ONLY within `(rsp - 304, 304)`, `(ar, 8 * (n + 1))`, and the `n` element buffers
  `(ptrs k, width)` (`KeptBytes`), preserving `backing.nextPage` and all off-space cells.
-/

namespace ProvableZdr.Llama2c

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

namespace Cycle

/-- Upper bound on instruction steps of `cycle`, given a bound `B256` on `memcpy` for `len ≤ 256`. -/
def bound (B256 width n : Nat) : Nat :=
  ((width + 255) / 256) * ((n + 1) * B256 + 9 * n + 15) + 23

private noncomputable abbrev atBlock (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"cycle", b, 0, ⟨v, body place_cycle, m⟩, []⟩

/-! ## Concrete return addresses and arithmetic helpers -/

private theorem pc18 : place_cycle.pc Fn.cycle.code 18 = 0x4102ea := by decide +kernel
private theorem pc33 : place_cycle.pc Fn.cycle.code 33 = 0x41031c := by decide +kernel

private theorem signExtend_pos {x : BitVec 32} (h : x.toNat < 2 ^ 31) :
    BitVec.signExtend 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : x.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.toNat_signExtend, BitVec.toNat_ofNat]
  simp [hmsb, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega)]

private theorem shl3_toNat {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem cmovbe_256 (x : BitVec 64) :
    (if ((cmpSpec x 256).CF || (cmpSpec x 256).ZF) = true then x else 256) =
      BitVec.ofNat 64 (min x.toNat 256) := by
  have hcf : (cmpSpec x 256).CF = decide (x.toNat < 256) := rfl
  have hzf : (cmpSpec x 256).ZF = (x == 256) := cmpSpec_ZF x 256
  rw [hcf, hzf]
  by_cases hle : x.toNat ≤ 256
  · have hcond : (decide (x.toNat < 256) || (x == 256)) = true := by
      by_cases hlt : x.toNat < 256
      · simp [hlt]
      · have hx : x = 256 := BitVec.eq_of_toNat_eq (by change x.toNat = 256; omega)
        simp [hx]
    rw [ite_eq_left hcond]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hcond : (decide (x.toNat < 256) || (x == 256)) = false := by
      have hne : (x == 256) = false :=
        beq_eq_false_iff_ne.mpr fun heq => by rw [heq] at hle; simp at hle
      simp only [show ¬ (x.toNat < 256) by omega, decide_false, hne, Bool.or_false]
    rw [ite_eq_right (by rw [hcond]; decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change 256 = min x.toNat 256
    omega

private theorem test64_self_zf (x : BitVec 64) :
    ((testFlags (x &&& x)).ZF.getD false = true) ↔ x = 0 := by
  simp [BitVec.and_self, testFlags, beq_iff_eq]

private theorem sub_rsp_add (rsp : BitVec 64) :
    rsp - 296 - 8 = rsp - 304 ∧
    rsp - 296 + 256 = rsp - 40 ∧
    rsp - 296 + 264 = rsp - 32 ∧
    rsp - 296 + 272 = rsp - 24 ∧
    rsp - 296 + 280 = rsp - 16 ∧
    rsp - 296 + 288 = rsp - 8 ∧
    rsp - 296 + 296 = rsp ∧
    rsp - 296 + 304 = rsp + 8 := by
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega,
    by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

/-! ## Unpacked preconditions and invariants -/

private structure Pre (c : CycleCtx) : Prop where
  inj : AllInjective c.call.mem
  df : c.call.args[22].get 1 = 0
  nPos : 1 ≤ c.n
  nSmall : c.n < 2 ^ 31
  rspRoom : 304 ≤ c.call.rsp.toNat
  stackR : Readable c.call.mem (c.call.rsp - 304) 312
  stackW : Writable image.code c.call.mem (c.call.rsp - 304) 304
  retLt : c.call.ret.toNat < Memory.userLimit
  arR : Readable c.call.mem c.ar (8 * (c.n + 1))
  arW : Writable image.code c.call.mem c.ar (8 * (c.n + 1))
  stackArDisj : NumDisjoint (c.call.rsp - 304, 312) (c.ar, 8 * (c.n + 1))
  elems : ∀ k < c.n,
    memLoad c.call.mem (c.ar + BitVec.ofNat 64 (8 * k)) 64 = c.ptrs k ∧
    Readable c.call.mem (c.ptrs k) c.width ∧ Writable image.code c.call.mem (c.ptrs k) c.width ∧
    NumDisjoint (c.call.rsp - 304, 312) (c.ptrs k, c.width) ∧
    NumDisjoint (c.ar, 8 * (c.n + 1)) (c.ptrs k, c.width)
  elemDisj : ∀ j < c.n, ∀ k < c.n, j ≠ k →
    NumDisjoint (c.ptrs j, c.width) (c.ptrs k, c.width)

private theorem Pre.rspSubs {c : CycleCtx} (hp : Pre c) :
    (c.call.rsp - 304).toNat = c.call.rsp.toNat - 304 ∧
    (c.call.rsp - 296).toNat = c.call.rsp.toNat - 296 ∧
    (c.call.rsp - 40).toNat = c.call.rsp.toNat - 40 ∧
    (c.call.rsp - 32).toNat = c.call.rsp.toNat - 32 ∧
    (c.call.rsp - 24).toNat = c.call.rsp.toNat - 24 ∧
    (c.call.rsp - 16).toNat = c.call.rsp.toNat - 16 ∧
    (c.call.rsp - 8).toNat = c.call.rsp.toNat - 8 := by
  have := hp.rspRoom
  exact ⟨rsp_sub_toNat (k := 304) (by omega), rsp_sub_toNat (k := 296) (by omega),
    rsp_sub_toNat (k := 40) (by omega), rsp_sub_toNat (k := 32) (by omega),
    rsp_sub_toNat (k := 24) (by omega), rsp_sub_toNat (k := 16) (by omega),
    rsp_sub_toNat (k := 8) (by omega)⟩

private theorem Pre.regions {c : CycleCtx} (hp : Pre c) : Regions c := by
  have := hp.rspRoom
  obtain ⟨first,tmp,_⟩ := hp.rspSubs
  exact ⟨hp.stackR.1,by omega,hp.arR.1,hp.stackArDisj,fun k hk => (hp.elems k hk).2.1.1,
    fun k hk => (hp.elems k hk).2.2.2.1,fun k hk => (hp.elems k hk).2.2.2.2,hp.elemDisj⟩

private theorem Pre.stackLimit {c : CycleCtx} (hp : Pre c) :
    c.call.rsp.toNat + 8 ≤ Memory.userLimit := by
  have hlim := hp.stackR.1
  have h304 := hp.rspSubs.1
  have hr := hp.rspRoom
  omega

private theorem Pre.elemRangeMem {c : CycleCtx} {k : Nat} (hk : k < c.n) :
    (c.ptrs k, c.width) ∈ cycleWrites c :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

/-- The five saved registers in `[rsp - 40, rsp)` and the return address at `rsp`. -/
private structure Slots (c : CycleCtx) (m : KernelData) : Prop where
  rbx : memLoad m (c.call.rsp - 40) 64 = word c.call.args 3
  rbp : memLoad m (c.call.rsp - 32) 64 = word c.call.args 5
  r12 : memLoad m (c.call.rsp - 24) 64 = word c.call.args 12
  r13 : memLoad m (c.call.rsp - 16) 64 = word c.call.args 13
  r14 : memLoad m (c.call.rsp - 8) 64 = word c.call.args 14
  ret : memLoad m c.call.rsp 64 = c.call.ret

/-- A memory write outside `[rsp - 40, rsp + 8)` preserves all saved stack slots. -/
private theorem Slots.of_kept {c : CycleCtx} (hp : Pre c) {m₁ m₂ : KernelData} {W : List Range}
    (hs : Memory.space m₁ = Memory.space c.call.mem) (hk : KeptBytes m₁ m₂ W)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧
      NumDisjoint (c.call.rsp - 40, 48) w)
    (hslots : Slots c m₁) : Slots c m₂ := by
  have hlim := hp.stackLimit
  have hr := hp.rspRoom
  obtain ⟨-, -, h40, h32, h24, h16, h8⟩ := hp.rspSubs
  have loadEq : ∀ (a : BitVec 64), c.call.rsp.toNat - 40 ≤ a.toNat → a.toNat + 8 ≤ c.call.rsp.toNat + 8 →
      memLoad m₂ a 64 = memLoad m₁ a 64 := fun a ha1 ha2 =>
    hk.load_disj (hp.inj.of_space hs) (by omega) fun w hw =>
      ⟨(hW w hw).1, by
        have hd := (hW w hw).2; dsimp only [NumDisjoint] at hd ⊢; omega⟩
  exact ⟨(loadEq _ (by omega) (by omega)).trans hslots.rbx,
    (loadEq _ (by omega) (by omega)).trans hslots.rbp,
    (loadEq _ (by omega) (by omega)).trans hslots.r12,
    (loadEq _ (by omega) (by omega)).trans hslots.r13,
    (loadEq _ (by omega) (by omega)).trans hslots.r14,
    (loadEq _ (by omega) (by omega)).trans hslots.ret⟩

/-- Pointer-array invariant: during chunk `[done, done + l)` at inner index `i ≤ n`,
`ar[0..i-1]` are already advanced to `ptrs k + done + l`, `ar[i..n-1]` hold `ptrs k + done`,
and `ar[n]` holds `tmp = rsp - 296`. -/
private structure PtrsAt (c : CycleCtx) (m : KernelData) (done l i : Nat) : Prop where
  advanced : ∀ k < i, k < c.n →
    memLoad m (c.ar + BitVec.ofNat 64 (8 * k)) 64 = c.ptrs k + BitVec.ofNat 64 (done + l)
  pending : ∀ k, i ≤ k → k < c.n →
    memLoad m (c.ar + BitVec.ofNat 64 (8 * k)) 64 = c.ptrs k + BitVec.ofNat 64 done
  tmpSlot : memLoad m (c.ar + BitVec.ofNat 64 (8 * c.n)) 64 = c.call.rsp - 296

/-- A write disjoint from `(ar, 8 * (n + 1))` preserves `PtrsAt`. -/
private theorem PtrsAt.of_kept {c : CycleCtx} (hp : Pre c) {m₁ m₂ : KernelData} {W : List Range}
    {done l i : Nat} (hs : Memory.space m₁ = Memory.space c.call.mem) (hk : KeptBytes m₁ m₂ W)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧
      NumDisjoint (c.ar, 8 * (c.n + 1)) w)
    (hptrs : PtrsAt c m₁ done l i) : PtrsAt c m₂ done l i := by
  have har := hp.arR.1
  have loadEq : ∀ k ≤ c.n, memLoad m₂ (c.ar + BitVec.ofNat 64 (8 * k)) 64 =
      memLoad m₁ (c.ar + BitVec.ofNat 64 (8 * k)) 64 := fun k hk_le => by
    have haddr : (c.ar + BitVec.ofNat 64 (8 * k)).toNat = c.ar.toNat + 8 * k :=
      toNat_add_ofNat har (by omega)
    exact hk.load_disj (hp.inj.of_space hs) (by omega) fun w hw =>
      ⟨(hW w hw).1, by
        have hd := (hW w hw).2; dsimp only [NumDisjoint] at hd ⊢; omega⟩
  exact ⟨fun k hki hkn => (loadEq k (by omega)).trans (hptrs.advanced k hki hkn),
    fun k hik hkn => (loadEq k (by omega)).trans (hptrs.pending k hik hkn),
    (loadEq c.n (Nat.le_refl _)).trans hptrs.tmpSlot⟩

/-- Registers kept across the body of `cycle` (after `b1` sets up the frame). -/
private structure FrameRegs (c : CycleCtx) (rem : Nat) (v : Regs) : Prop where
  rsp : word v 4 = c.call.rsp - 296
  r12 : word v 12 = c.ar + BitVec.ofNat 64 (8 * c.n)
  r13 : word v 13 = BitVec.ofNat 64 rem
  r14 : word v 14 = c.ar
  r15 : word v 15 = word c.call.args 15
  controls : savedControls v = savedControls c.call.args
  df : v[22] = c.call.args[22]

private theorem FrameRegs.of_ret {c : CycleCtx} {rem : Nat} {v v' : Regs}
    (hf : FrameRegs c rem v) (hrsp : word v' 4 = word v 4)
    (hcs : CalleeSavedKept v v') (hdf : v'[22] = v[22]) : FrameRegs c rem v' :=
  ⟨hrsp.trans hf.rsp, hcs.2.2.1.trans hf.r12, hcs.2.2.2.1.trans hf.r13,
    hcs.2.2.2.2.1.trans hf.r14, hcs.2.2.2.2.2.1.trans hf.r15,
    hcs.2.2.2.2.2.2.trans hf.controls, hdf.trans hf.df⟩

/-! ## Block step lemmas -/

private theorem b0_step (v : Regs) (m : KernelData) :
    ∃ v', (atBlock 0 Fn.cycle.b0 v m).blockStep image =
        .next (if ((word v 2).setWidth 32 == 1) = true then atBlock 10 Fn.cycle.b10 v' m
               else atBlock 1 Fn.cycle.b1 v' m) ∧
      Keep v v' ∧ v'[22] = v[22] ∧ word v' 2 = word v 2 ∧ word v' 6 = word v 6 ∧
      word v' 7 = word v 7 := by
  rw [Thread.blockStep_enter func_cycle, Fn.cycle.b0_eval]
  simp only [cmpSpec_ZF]
  by_cases h1 : ((word v 2).setWidth 32 == 1) = true
  · have h1' : ((Value.get 64 v[2]).setWidth 32 == 1) = true := h1
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [ite_eq_left h1, ite_eq_left h1', Thread.transfer_jump_local,
        Thread.enter_of_func func_cycle, Fn.cycle.ir, Table.reduceGet?, Option.map_some,
        Thread.Outcome.ofOption_some]
      rfl
    exact ⟨Keep.refl _, rfl, rfl, rfl, rfl⟩
  · have h1' : ¬ (((Value.get 64 v[2]).setWidth 32 == 1) = true) := h1
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [ite_eq_right h1, ite_eq_right h1', Thread.transfer_jump_local,
        Thread.enter_of_func func_cycle, Fn.cycle.ir, Table.reduceGet?, Option.map_some,
        Thread.Outcome.ofOption_some]
      rfl
    exact ⟨Keep.refl _, rfl, rfl, rfl, rfl⟩

private theorem b10_step (c : CycleCtx) (hp : Pre c) (v : Regs) (hk : Keep c.call.args v)
    (hdf : v[22] = c.call.args[22]) :
    ∃ o, (atBlock 10 Fn.cycle.b10 v c.call.mem).blockStep image = .done o ∧
      c.call.Returns o ∧ o.values[22] = c.call.args[22] ∧ o.store = c.call.mem := by
  have hlim := hp.stackLimit
  have hr304 := hp.rspSubs.1
  have hr := hp.rspRoom
  have h4 : Value.get 64 v[4] = c.call.rsp := congrArg (Value.get 64) hk.2.1
  have hretRd : Readable c.call.mem (Value.get 64 v[4]) 8 := by
    rw [h4]; exact hp.stackR.sub (by omega) (by omega)
  have hretLt : (memLoad c.call.mem (Value.get 64 v[4]) 64).toNat < Memory.userLimit := by
    rw [h4]; exact hp.retLt
  rw [Thread.blockStep_enter func_cycle, Fn.cycle.b10_eval]
  simp only [hretRd, hretLt, and_self, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨(leaf_returns hk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1, hdf, rfl⟩

private theorem b1_step {c : CycleCtx} (hp : Pre c) (v : Regs)
    (hk : Keep c.call.args v) (hdf : v[22] = c.call.args[22])
    (h2 : word v 2 = word c.call.args 2) (h6 : word v 6 = word c.call.args 6)
    (h7 : word v 7 = word c.call.args 7) :
    ∃ v' m', (atBlock 1 Fn.cycle.b1 v c.call.mem).blockStep image =
        .next (atBlock 6 Fn.cycle.b6 v' m') ∧
      FrameRegs c c.width v' ∧ KeptBytes c.call.mem m' (cycleWrites c) ∧
      Slots c m' ∧ PtrsAt c m' 0 0 0 ∧ Records c m' 0 := by
  have hr := hp.rspRoom
  have hlim := hp.stackLimit
  obtain ⟨h304, -, h40, h32, h24, h16, h8⟩ := hp.rspSubs
  have h4 : Value.get 64 v[4] = c.call.rsp := congrArg (Value.get 64) hk.2.1
  have hse : BitVec.signExtend 64 ((Value.get 64 v[2]).setWidth 32) = BitVec.ofNat 64 c.n := by
    change BitVec.signExtend 64 ((word v 2).setWidth 32) = _
    rw [h2]; exact signExtend_pos hp.nSmall
  have harN : Value.get 64 v[6] + BitVec.signExtend 64 ((Value.get 64 v[2]).setWidth 32) <<< 3 =
      c.ar + BitVec.ofNat 64 (8 * c.n) := by
    rw [hse, shl3_toNat hp.nSmall]; exact congrArg (· + _) h6
  have harN_toNat : (c.ar + BitVec.ofNat 64 (8 * c.n)).toNat = c.ar.toNat + 8 * c.n :=
    toNat_add_ofNat hp.arR.1 (by omega)
  have hw8 : Writable image.code c.call.mem (c.call.rsp - 8) 8 := hp.stackW.sub (by omega) (by omega)
  have hw16 : Writable image.code c.call.mem (c.call.rsp - 16) 8 := hp.stackW.sub (by omega) (by omega)
  have hw24 : Writable image.code c.call.mem (c.call.rsp - 24) 8 := hp.stackW.sub (by omega) (by omega)
  have hw32 : Writable image.code c.call.mem (c.call.rsp - 32) 8 := hp.stackW.sub (by omega) (by omega)
  have hw40 : Writable image.code c.call.mem (c.call.rsp - 40) 8 := hp.stackW.sub (by omega) (by omega)
  have hwarN : Writable image.code c.call.mem (c.ar + BitVec.ofNat 64 (8 * c.n)) 8 :=
    hp.arW.sub (by omega) (by omega)
  rw [Thread.blockStep_enter func_cycle, Fn.cycle.b1_eval]
  simp only [h4, harN, writable_memStore_iff, hw8, hw16, hw24, hw32, hw40, hwarN, ↓reduceIte]
  refine ⟨?_, ?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_cycle, Fn.cycle.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  -- Establish FrameRegs, KeptBytes, Slots, and PtrsAt across the 6 stores
  let m1 := memStore c.call.mem (c.call.rsp - 8) (Value.get 64 v[14])
  let m2 := memStore m1 (c.call.rsp - 16) (Value.get 64 v[13])
  let m3 := memStore m2 (c.call.rsp - 24) (Value.get 64 v[12])
  let m4 := memStore m3 (c.call.rsp - 32) (Value.get 64 v[5])
  let m5 := memStore m4 (c.call.rsp - 40) (Value.get 64 v[3])
  let m6 := memStore m5 (c.ar + BitVec.ofNat 64 (8 * c.n)) (c.call.rsp - 296)
  have hs1 : Memory.space m1 = Memory.space c.call.mem := space_memStore ..
  have hs2 : Memory.space m2 = Memory.space c.call.mem := (space_memStore ..).trans hs1
  have hs3 : Memory.space m3 = Memory.space c.call.mem := (space_memStore ..).trans hs2
  have hs4 : Memory.space m4 = Memory.space c.call.mem := (space_memStore ..).trans hs3
  have hs5 : Memory.space m5 = Memory.space c.call.mem := (space_memStore ..).trans hs4
  let entryWrites : List Range := [(c.call.rsp-304,304),(c.ar,8*(c.n+1))]
  have hmemStk : (c.call.rsp - 304, 304) ∈ entryWrites := List.mem_cons_self ..
  have hmemAr : (c.ar, 8 * (c.n + 1)) ∈ entryWrites := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have frame : KeptBytes c.call.mem m6 entryWrites := by
    have k1 := (KeptBytes.refl c.call.mem entryWrites).extend
      (KeptBytes.store c.call.mem (c.call.rsp - 8) (Value.get 64 v[14]))
      hmemStk (by omega) (by omega) hp.stackW.1
    have k2 := k1.extend (KeptBytes.store m1 (c.call.rsp - 16) (Value.get 64 v[13]))
      hmemStk (by omega) (by omega) hp.stackW.1
    have k3 := k2.extend (KeptBytes.store m2 (c.call.rsp - 24) (Value.get 64 v[12]))
      hmemStk (by omega) (by omega) hp.stackW.1
    have k4 := k3.extend (KeptBytes.store m3 (c.call.rsp - 32) (Value.get 64 v[5]))
      hmemStk (by omega) (by omega) hp.stackW.1
    have k5 := k4.extend (KeptBytes.store m4 (c.call.rsp - 40) (Value.get 64 v[3]))
      hmemStk (by omega) (by omega) hp.stackW.1
    exact k5.extend (KeptBytes.store m5 (c.ar + BitVec.ofNat 64 (8 * c.n)) (c.call.rsp - 296))
      hmemAr (by omega) (by omega) hp.arW.1
  have hkept := (KeptBytes.refl c.call.mem (cycleWrites c)).absorb frame (by
    intro w hw
    simp only [entryWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_,.head _,Nat.le_refl _,Nat.le_refl _,hp.stackW.1⟩
    · exact ⟨_,.tail _ (.head _),Nat.le_refl _,Nat.le_refl _,hp.arR.1⟩)
  have hdisjSA := hp.stackArDisj
  have harLim := hp.arR.1
  have hstackDisj : ∀ (a : BitVec 64), c.call.rsp.toNat - 40 ≤ a.toNat → a.toNat + 8 ≤ c.call.rsp.toNat + 8 →
      NumDisjoint (a, 8) (c.ar + BitVec.ofNat 64 (8 * c.n), 8) := fun a ha1 ha2 => by
    dsimp only [NumDisjoint] at hdisjSA ⊢; omega
  have hslots : Slots c m6 := by
    have l6 (a : BitVec 64) (ha1 : c.call.rsp.toNat - 40 ≤ a.toNat) (ha2 : a.toNat + 8 ≤ c.call.rsp.toNat + 8) :
        memLoad m6 a 64 = memLoad m5 a 64 :=
      load_store_apart hp.inj hs5 (by omega) (by omega) (hstackDisj a ha1 ha2)
    have hrbx : memLoad m5 (c.call.rsp - 40) 64 = word c.call.args 3 := by
      rw [memLoad_memStore_kernel image.code m4 _ (by decide) (by decide) _
        (by rw [writable_memStore_iff, writable_memStore_iff, writable_memStore_iff, writable_memStore_iff]; exact hw40)]
      exact congrArg (Value.get 64) hk.1
    have hrbp : memLoad m5 (c.call.rsp - 32) 64 = word c.call.args 5 := by
      rw [load_store_apart hp.inj hs4 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        memLoad_memStore_kernel image.code m3 _ (by decide) (by decide) _
        (by rw [writable_memStore_iff, writable_memStore_iff, writable_memStore_iff]; exact hw32)]
      exact congrArg (Value.get 64) hk.2.2.1
    have hr12 : memLoad m5 (c.call.rsp - 24) 64 = word c.call.args 12 := by
      rw [load_store_apart hp.inj hs4 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        load_store_apart hp.inj hs3 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        memLoad_memStore_kernel image.code m2 _ (by decide) (by decide) _
        (by rw [writable_memStore_iff, writable_memStore_iff]; exact hw24)]
      exact congrArg (Value.get 64) hk.2.2.2.1
    have hr13 : memLoad m5 (c.call.rsp - 16) 64 = word c.call.args 13 := by
      rw [load_store_apart hp.inj hs4 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        load_store_apart hp.inj hs3 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        load_store_apart hp.inj hs2 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        memLoad_memStore_kernel image.code m1 _ (by decide) (by decide) _
        (by rw [writable_memStore_iff]; exact hw16)]
      exact congrArg (Value.get 64) hk.2.2.2.2.1
    have hr14 : memLoad m5 (c.call.rsp - 8) 64 = word c.call.args 14 := by
      rw [load_store_apart hp.inj hs4 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        load_store_apart hp.inj hs3 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        load_store_apart hp.inj hs2 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        load_store_apart hp.inj hs1 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        memLoad_memStore_kernel image.code c.call.mem _ (by decide) (by decide) _ hw8]
      exact congrArg (Value.get 64) hk.2.2.2.2.2.1
    have hret : memLoad m5 c.call.rsp 64 = c.call.ret := by
      rw [load_store_apart hp.inj hs4 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        load_store_apart hp.inj hs3 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        load_store_apart hp.inj hs2 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        load_store_apart hp.inj hs1 (by omega) (by omega) (Or.inr (by dsimp only; omega)),
        load_store_apart hp.inj rfl (by omega) (by omega) (Or.inr (by dsimp only; omega))]
      rfl
    exact ⟨(l6 _ (by omega) (by omega)).trans hrbx,
      (l6 _ (by omega) (by omega)).trans hrbp,
      (l6 _ (by omega) (by omega)).trans hr12,
      (l6 _ (by omega) (by omega)).trans hr13,
      (l6 _ (by omega) (by omega)).trans hr14,
      (l6 _ (by omega) (by omega)).trans hret⟩
  have hptrs : PtrsAt c m6 0 0 0 := by
    refine ⟨fun k hk0 _ => (Nat.not_lt_zero _ hk0).elim, fun k _ hkn => ?_, ?_⟩
    · have hkAddr : (c.ar + BitVec.ofNat 64 (8 * k)).toNat = c.ar.toNat + 8 * k :=
        toNat_add_ofNat harLim (by omega)
      have hne : NumDisjoint (c.ar + BitVec.ofNat 64 (8 * k), 8)
          (c.ar + BitVec.ofNat 64 (8 * c.n), 8) := Or.inl (by dsimp only; omega)
      have hdisjK : ∀ (s : BitVec 64), c.call.rsp.toNat - 40 ≤ s.toNat → s.toNat + 8 ≤ c.call.rsp.toNat →
          NumDisjoint (c.ar + BitVec.ofNat 64 (8 * k), 8) (s, 8) := fun s hs1 hs2 => by
        dsimp only [NumDisjoint] at hdisjSA ⊢; omega
      rw [load_store_apart hp.inj hs5 (by omega) (by omega) hne,
        load_store_apart hp.inj hs4 (by omega) (by omega) (hdisjK _ (by omega) (by omega)),
        load_store_apart hp.inj hs3 (by omega) (by omega) (hdisjK _ (by omega) (by omega)),
        load_store_apart hp.inj hs2 (by omega) (by omega) (hdisjK _ (by omega) (by omega)),
        load_store_apart hp.inj hs1 (by omega) (by omega) (hdisjK _ (by omega) (by omega)),
        load_store_apart hp.inj rfl (by omega) (by omega) (hdisjK _ (by omega) (by omega)),
        (hp.elems k hkn).1]
      simp
    · exact memLoad_memStore_kernel image.code m5 _ (by decide) (by decide) _
        (by rw [writable_memStore_iff, writable_memStore_iff, writable_memStore_iff,
          writable_memStore_iff, writable_memStore_iff]; exact hwarN)
  refine ⟨⟨rfl, rfl, ?_, h6, ?_, ?_, hdf⟩, hkept, hslots, hptrs, records_entry hp.regions hp.inj frame⟩
  · change Value.get 64 v[7] = BitVec.ofNat 64 (word c.call.args 7).toNat
    rw [show Value.get 64 v[7] = word c.call.args 7 from h7]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word c.call.args 7).isLt]
  · exact congrArg (Value.get 64) hk.2.2.2.2.2.2.1
  · exact hk.2.2.2.2.2.2.2

private theorem b6_step {c : CycleCtx} {rem : Nat} (v : Regs) (m : KernelData)
    (hf : FrameRegs c rem v) (hremLt : rem < 2 ^ 64) :
    ∃ v', (atBlock 6 Fn.cycle.b6 v m).blockStep image =
        .next (if rem = 0 then atBlock 9 Fn.cycle.b9 v' m else atBlock 7 Fn.cycle.b7 v' m) ∧
      FrameRegs c rem v' := by
  have hz : ((testFlags (Value.get 64 v[13] &&& Value.get 64 v[13])).ZF.getD false = true) ↔ rem = 0 := by
    rw [test64_self_zf, show Value.get 64 v[13] = BitVec.ofNat 64 rem from hf.r13]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at this; exact this
    · intro h; subst h; rfl
  rw [Thread.blockStep_enter func_cycle, Fn.cycle.b6_eval]
  simp only [propext hz]
  by_cases hz0 : rem = 0
  all_goals
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [hz0, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func func_cycle,
        Fn.cycle.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨hf.rsp, hf.r12, hf.r13, hf.r14, hf.r15, hf.controls, hf.df⟩

private theorem b8_step {c : CycleCtx} {rem : Nat} (v : Regs) (m : KernelData)
    (hf : FrameRegs c rem v) :
    ∃ v', (atBlock 8 Fn.cycle.b8 v m).blockStep image = .next (atBlock 4 Fn.cycle.b4 v' m) ∧
      FrameRegs c rem v' ∧ word v' 3 = word v 3 ∧ word v' 5 = word v 5 := by
  rw [Thread.blockStep_enter func_cycle, Fn.cycle.b8_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_cycle, Fn.cycle.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨⟨hf.rsp, hf.r12, hf.r13, hf.r14, hf.r15, hf.controls, hf.df⟩, rfl, rfl⟩

private theorem b4_step {c : CycleCtx} (hp : Pre c) {rem i : Nat} (v : Regs) (m : KernelData)
    (hf : FrameRegs c rem v) (hbx : word v 3 = c.ar + BitVec.ofNat 64 (8 * i)) (hi : i ≤ c.n) :
    ∃ v', (atBlock 4 Fn.cycle.b4 v m).blockStep image =
        .next (if i ≠ c.n then atBlock 2 Fn.cycle.b2 v' m else atBlock 5 Fn.cycle.b5 v' m) ∧
      FrameRegs c rem v' ∧ word v' 3 = word v 3 ∧ word v' 5 = word v 5 := by
  have har := hp.arR.1
  have hneq : ((!(cmpSpec (Value.get 64 v[3]) (Value.get 64 v[12])).ZF) = true) ↔ i ≠ c.n := by
    rw [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne,
      show Value.get 64 v[3] = c.ar + BitVec.ofNat 64 (8 * i) from hbx,
      show Value.get 64 v[12] = c.ar + BitVec.ofNat 64 (8 * c.n) from hf.r12]
    constructor
    · intro hne heq; subst heq; exact hne rfl
    · intro hne heq
      have h1 := toNat_add_ofNat har (show 8 * i < 8 * (c.n + 1) by omega)
      have h2 := toNat_add_ofNat har (show 8 * c.n < 8 * (c.n + 1) by omega)
      have := congrArg BitVec.toNat heq
      omega
  rw [Thread.blockStep_enter func_cycle, Fn.cycle.b4_eval]
  simp only [propext hneq]
  by_cases hne : i ≠ c.n
  · refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [ite_eq_left hne, Thread.transfer_jump_local, Thread.enter_of_func func_cycle,
        Fn.cycle.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨hf.rsp, hf.r12, hf.r13, hf.r14, hf.r15, hf.controls, hf.df⟩, rfl, rfl⟩
  · refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [ite_eq_right hne, Thread.transfer_jump_local, Thread.enter_of_func func_cycle,
        Fn.cycle.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact ⟨⟨hf.rsp, hf.r12, hf.r13, hf.r14, hf.r15, hf.controls, hf.df⟩, rfl, rfl⟩

private theorem b3_step {c : CycleCtx} (hp : Pre c) {rem done l i : Nat} (v : Regs) (m : KernelData)
    (hf : FrameRegs c rem v) (hbx : word v 3 = c.ar + BitVec.ofNat 64 (8 * i))
    (hbp : word v 5 = BitVec.ofNat 64 l) (hi : i < c.n)
    (hkept : KeptBytes c.call.mem m (cycleWrites c)) (hslots : Slots c m)
    (hptrs : PtrsAt c m done l i) :
    ∃ v' m', (atBlock 3 Fn.cycle.b3 v m).blockStep image =
        .next (atBlock 4 Fn.cycle.b4 v' m') ∧
      FrameRegs c rem v' ∧ word v' 3 = c.ar + BitVec.ofNat 64 (8 * (i + 1)) ∧
      word v' 5 = BitVec.ofNat 64 l ∧
      KeptBytes c.call.mem m' (cycleWrites c) ∧ Slots c m' ∧ PtrsAt c m' done l (i + 1) ∧
      KeptBytes m m' [(c.ar+BitVec.ofNat 64 (8*i),8)] := by
  have har := hp.arR.1
  have haddr : (c.ar + BitVec.ofNat 64 (8 * i)).toNat = c.ar.toNat + 8 * i :=
    toNat_add_ofNat har (by omega)
  have h3eq : Value.get 64 v[3] = c.ar + BitVec.ofNat 64 (8 * i) := hbx
  have h5eq : Value.get 64 v[5] = BitVec.ofNat 64 l := hbp
  have hwi : Writable image.code m (c.ar + BitVec.ofNat 64 (8 * i)) 8 :=
    hkept.writable (hp.arW.sub (by omega) (by omega))
  have hvalEq : memLoad m (c.ar + BitVec.ofNat 64 (8 * i)) 64 + BitVec.ofNat 64 l =
      c.ptrs i + BitVec.ofNat 64 (done + l) := by
    rw [hptrs.pending i (Nat.le_refl _) hi, BitVec.ofNat_add, BitVec.add_assoc]
  rw [Thread.blockStep_enter func_cycle, Fn.cycle.b3_eval]
  simp only [h3eq, h5eq, hwi, hvalEq, ↓reduceIte]
  refine ⟨?_, ?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_cycle, Fn.cycle.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  let val : BitVec 64 := c.ptrs i + BitVec.ofNat 64 (done + l)
  let m' := memStore m (c.ar + BitVec.ofNat 64 (8 * i)) val
  have hstore : KeptBytes m m' [(c.ar + BitVec.ofNat 64 (8 * i), 8)] :=
    KeptBytes.store m (c.ar + BitVec.ofNat 64 (8 * i)) val
  have hmemAr : (c.ar, 8 * (c.n + 1)) ∈ cycleWrites c := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hkept' : KeptBytes c.call.mem m' (cycleWrites c) :=
    hkept.extend hstore hmemAr (by omega) (by omega) hp.arW.1
  have hdisjSA := hp.stackArDisj
  obtain ⟨h304, -, h40, -, -, -, -⟩ := hp.rspSubs
  have hr := hp.rspRoom
  have hslots' : Slots c m' := hslots.of_kept hp hkept.space hstore fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; dsimp only [NumDisjoint] at hdisjSA ⊢
    exact ⟨by omega, by omega⟩
  have hptrs' : PtrsAt c m' done l (i + 1) := by
    refine ⟨fun k hki hkn => ?_, fun k hik hkn => ?_, ?_⟩
    · by_cases hkeq : k = i
      · subst hkeq
        exact memLoad_memStore_kernel image.code m (c.ar + BitVec.ofNat 64 (8 * k))
          (by decide) (by decide) val hwi
      · have hkAddr : (c.ar + BitVec.ofNat 64 (8 * k)).toNat = c.ar.toNat + 8 * k :=
          toNat_add_ofNat har (by omega)
        have hdisj : NumDisjoint (c.ar + BitVec.ofNat 64 (8 * k), 8) (c.ar + BitVec.ofNat 64 (8 * i), 8) :=
          Or.inl (by dsimp only; omega)
        exact (load_store_apart hp.inj hkept.space (by omega) (by omega) hdisj).trans
          (hptrs.advanced k (by omega) hkn)
    · have hkAddr : (c.ar + BitVec.ofNat 64 (8 * k)).toNat = c.ar.toNat + 8 * k :=
        toNat_add_ofNat har (by omega)
      have hdisj : NumDisjoint (c.ar + BitVec.ofNat 64 (8 * k), 8) (c.ar + BitVec.ofNat 64 (8 * i), 8) :=
        Or.inr (by dsimp only; omega)
      exact (load_store_apart hp.inj hkept.space (by omega) (by omega) hdisj).trans
        (hptrs.pending k (by omega) hkn)
    · have hkAddr : (c.ar + BitVec.ofNat 64 (8 * c.n)).toNat = c.ar.toNat + 8 * c.n :=
        toNat_add_ofNat har (by omega)
      have hdisj : NumDisjoint (c.ar + BitVec.ofNat 64 (8 * c.n), 8) (c.ar + BitVec.ofNat 64 (8 * i), 8) :=
        Or.inr (by dsimp only; omega)
      exact (load_store_apart hp.inj hkept.space (by omega) (by omega) hdisj).trans hptrs.tmpSlot
  have hbx' : c.ar + BitVec.ofNat 64 (8 * i) + 8 = c.ar + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; bv_omega
  exact ⟨⟨hf.rsp, hf.r12, hf.r13, hf.r14, hf.r15, hf.controls, hf.df⟩, hbx', hbp,
    hkept', hslots', hptrs', hstore⟩

private theorem b5_step {c : CycleCtx} {rem l : Nat} (v : Regs) (m : KernelData)
    (hf : FrameRegs c rem v) (hbp : word v 5 = BitVec.ofNat 64 l)
    (hle : l ≤ rem) (hremLt : rem < 2 ^ 64) :
    ∃ v', (atBlock 5 Fn.cycle.b5 v m).blockStep image = .next (atBlock 6 Fn.cycle.b6 v' m) ∧
      FrameRegs c (rem - l) v' := by
  rw [Thread.blockStep_enter func_cycle, Fn.cycle.b5_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func_cycle, Fn.cycle.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  refine ⟨hf.rsp, hf.r12, ?_, hf.r14, hf.r15, hf.controls, hf.df⟩
  change Value.get 64 v[13] - Value.get 64 v[5] = BitVec.ofNat 64 (rem - l)
  rw [show Value.get 64 v[13] = BitVec.ofNat 64 rem from hf.r13,
    show Value.get 64 v[5] = BitVec.ofNat 64 l from hbp]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    change (BitVec.ofNat 64 l).toNat ≤ (BitVec.ofNat 64 rem).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hremLt]; omega),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hremLt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem b9_step {c : CycleCtx} (hp : Pre c) {rem : Nat} (v : Regs) (m : KernelData)
    (hf : FrameRegs c rem v) (hkept : KeptBytes c.call.mem m (cycleWrites c)) (hslots : Slots c m) :
    ∃ o, (atBlock 9 Fn.cycle.b9 v m).blockStep image = .done o ∧
      c.call.Returns o ∧ o.values[22] = c.call.args[22] ∧ o.store = m := by
  have hr := hp.rspRoom
  have hlim := hp.stackLimit
  obtain ⟨h304, -, h40, h32, h24, h16, h8⟩ := hp.rspSubs
  obtain ⟨-, a256, a264, a272, a280, a288, a296, a304⟩ := sub_rsp_add c.call.rsp
  have h4 : Value.get 64 v[4] = c.call.rsp - 296 := hf.rsp
  have rd40 : Readable m (c.call.rsp - 40) 8 := hkept.readable (hp.stackR.sub (by omega) (by omega))
  have rd32 : Readable m (c.call.rsp - 32) 8 := hkept.readable (hp.stackR.sub (by omega) (by omega))
  have rd24 : Readable m (c.call.rsp - 24) 8 := hkept.readable (hp.stackR.sub (by omega) (by omega))
  have rd16 : Readable m (c.call.rsp - 16) 8 := hkept.readable (hp.stackR.sub (by omega) (by omega))
  have rd8 : Readable m (c.call.rsp - 8) 8 := hkept.readable (hp.stackR.sub (by omega) (by omega))
  have rd0 : Readable m c.call.rsp 8 := hkept.readable (hp.stackR.sub (by omega) (by omega))
  rw [Thread.blockStep_enter func_cycle, Fn.cycle.b9_eval]
  simp only [h4, a256, a264, a272, a280, a288, a296, a304, rd40, rd32, rd24, rd16, rd8, rd0,
    hslots.rbx, hslots.rbp, hslots.r12, hslots.r13, hslots.r14, hslots.ret, hp.retLt, and_self,
    ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf.r15, hf.controls⟩, hf.df, rfl⟩

/-! ## The two `call memcpy` blocks (`b7` and `b2`), composed through `StepsLe.call` -/

private theorem b7_call {Bm : Call → Nat} {B256 : Nat}
    (hmc : SatisfiesWithin image "memcpy" (memcpySpec image.code) Bm)
    (hB : ∀ cm, (word cm.args 2).toNat ≤ 256 → Bm cm ≤ B256)
    {c : CycleCtx} (hp : Pre c) {done rem : Nat}
    (hsum : done + rem = c.width) (hpos : 0 < rem)
    (v : Regs) (m : KernelData) (hf : FrameRegs c rem v)
    (hkept : KeptBytes c.call.mem m (cycleWrites c)) (hslots : Slots c m)
    (hptrs : PtrsAt c m done 0 0) :
    let l := min rem 256
    ∃ v' m', StepsLe image (8 + (B256 + 1)) (atBlock 7 Fn.cycle.b7 v m)
        (atBlock 8 Fn.cycle.b8 v' m') ∧
      FrameRegs c rem v' ∧ word v' 3 = c.ar ∧ word v' 5 = BitVec.ofNat 64 l ∧
      KeptBytes c.call.mem m' (cycleWrites c) ∧ Slots c m' ∧ PtrsAt c m' done l 0 ∧
      CopyEffect c m m' (c.call.rsp-296) (c.ptrs 0+BitVec.ofNat 64 done) l := by
  dsimp only
  let l := min rem 256
  have hr := hp.rspRoom
  have hlim := hp.stackLimit
  obtain ⟨h304, h296, h40, -, -, -, -⟩ := hp.rspSubs
  have har := hp.arR.1
  have hremLt : rem < 2 ^ 64 := by have := (word c.call.args 7).isLt; change c.width < 2 ^ 64 at this; omega
  have hsub := (sub_rsp_add c.call.rsp).1
  have h4 : Value.get 64 v[4] = c.call.rsp - 296 := hf.rsp
  have h12 : Value.get 64 v[12] = c.ar + BitVec.ofNat 64 (8 * c.n) := hf.r12
  have h13 : Value.get 64 v[13] = BitVec.ofNat 64 rem := hf.r13
  have h14 : Value.get 64 v[14] = c.ar := hf.r14
  have harN_toNat : (c.ar + BitVec.ofNat 64 (8 * c.n)).toNat = c.ar.toNat + 8 * c.n :=
    toNat_add_ofNat har (by omega)
  have hrd0 : Readable m c.ar 8 := hkept.readable (hp.arR.sub (by omega) (by omega))
  have hrdN : Readable m (c.ar + BitVec.ofNat 64 (8 * c.n)) 8 :=
    hkept.readable (hp.arR.sub (by omega) (by omega))
  have hwCall : Writable image.code m (c.call.rsp - 304) 8 :=
    hkept.writable (hp.stackW.sub (by omega) (by omega))
  have hcmov : (if ((cmpSpec (BitVec.ofNat 64 rem) 256).CF || (cmpSpec (BitVec.ofNat 64 rem) 256).ZF) = true
      then BitVec.ofNat 64 rem else 256) = BitVec.ofNat 64 l := by
    rw [cmovbe_256, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt]
  have hload0 : memLoad m c.ar 64 = c.ptrs 0 + BitVec.ofNat 64 done := by
    have := hptrs.pending 0 (Nat.le_refl _) hp.nPos
    simpa using this
  have hloadN : memLoad m (c.ar + BitVec.ofNat 64 (8 * c.n)) 64 = c.call.rsp - 296 := hptrs.tmpSlot
  -- Evaluate b7 to `.call "memcpy"`
  let m1 := memStore m (c.call.rsp - 304) (0x41031c : BitVec 64)
  have hstep7 : ∃ A : Regs,
      (atBlock 7 Fn.cycle.b7 v m).blockStep image =
        .ofOption (Thread.enterFn image "memcpy" A m1 [.call "cycle" 8 (some ⟨64, 0x41031c⟩)]) ∧
      word A 2 = BitVec.ofNat 64 l ∧ word A 3 = c.ar ∧ word A 4 = c.call.rsp - 304 ∧
      word A 5 = BitVec.ofNat 64 l ∧ word A 6 = c.ptrs 0 + BitVec.ofNat 64 done ∧
      word A 7 = c.call.rsp - 296 ∧ word A 12 = c.ar + BitVec.ofNat 64 (8 * c.n) ∧
      word A 13 = BitVec.ofNat 64 rem ∧ word A 14 = c.ar ∧ word A 15 = word c.call.args 15 ∧
      savedControls A = savedControls c.call.args ∧ A[22] = c.call.args[22] := by
    rw [Thread.blockStep_enter func_cycle, Fn.cycle.b7_eval]
    simp only [h4, h12, h13, h14, hsub, pc33, hrd0, hrdN, hwCall, hcmov, hload0, hloadN, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hf.r12, hf.r13, hf.r14, hf.r15, hf.controls, hf.df⟩
  obtain ⟨A, hcall, hA2, hA3, hA4, hA5, hA6, hA7, hA12, hA13, hA14, hA15, hActl, hAdf⟩ := hstep7
  -- Discharge `memcpySpec.pre` for `cm := ⟨A, m1⟩`
  have hpush : KeptBytes m m1 [(c.call.rsp - 304, 8)] := KeptBytes.store m (c.call.rsp - 304) (0x41031c : BitVec 64)
  have hmemStk : (c.call.rsp - 304, 304) ∈ cycleWrites c := List.mem_cons_self ..
  have hkept1 : KeptBytes c.call.mem m1 (cycleWrites c) :=
    hkept.extend hpush hmemStk (by omega) (by omega) hp.stackW.1
  have hret1 : memLoad m1 (c.call.rsp - 304) 64 = 0x41031c :=
    memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ hwCall
  have hl_toNat : (word A 2).toNat = l := by
    rw [hA2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨-, hr0, -, hdS0, -⟩ := hp.elems 0 hp.nPos
  have hsrcOff : (c.ptrs 0 + BitVec.ofNat 64 done).toNat = (c.ptrs 0).toNat + done :=
    toNat_add_ofNat hr0.1 (by omega)
  have hpre : (memcpySpec image.code).pre ⟨A, m1⟩ A m1 := by
    refine ⟨⟨rfl, rfl⟩, hp.inj.of_space hkept1.space, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hAdf]; exact hp.df
    · rw [hA6, hl_toNat]; exact hkept1.readable (hr0.sub (by omega) (by omega))
    · rw [hA7, hl_toNat]; exact hkept1.writable (hp.stackW.sub (by omega) (by omega))
    · rw [hA6, hA7, hl_toNat]; dsimp only [NumDisjoint] at hdS0 ⊢; omega
    · refine ⟨?_, ?_⟩
      · change Readable m1 (word A 4) 8; rw [hA4]; exact hkept1.readable (hp.stackR.sub (by omega) (by omega))
      · change (memLoad m1 (word A 4) 64).toNat < Memory.userLimit
        rw [hA4, hret1]; unfold Memory.userLimit; decide
    · change NumDisjoint (word A 4, 8) (word A 7, (word A 2).toNat)
      rw [hA4, hA7, hl_toNat]; exact Or.inl (by dsimp only; omega)
  obtain ⟨o, ⟨hretO, -, hdfO, hkeptO, byteCopy⟩, hcont⟩ := StepsLe.call hmc func_cycle hcall hpre
  have hacc : Frame.accepts (some ⟨64, 0x41031c⟩) o.tag = true := by
    rw [hretO.1]; change Frame.accepts (some ⟨64, 0x41031c⟩) (some ⟨64, memLoad m1 (word A 4) 64⟩) = true
    rw [hA4, hret1]; simp
  have hent8 : Thread.enter image "cycle" 8 o.values o.store [] =
      some (atBlock 8 Fn.cycle.b8 o.values o.store) := by
    simp [Thread.enter_of_func func_cycle, Fn.cycle.ir]
  have hsteps := hcont _ hacc hent8
  have hBm : Bm ⟨A, m1⟩ ≤ B256 := hB ⟨A, m1⟩ (by rw [hl_toNat]; omega)
  have hkeptO' : KeptBytes m1 o.store [(c.call.rsp - 296, l)] := by
    simpa only [hA7, hl_toNat] using hkeptO
  have hkept2 : KeptBytes c.call.mem o.store (cycleWrites c) :=
    hkept1.extend hkeptO' hmemStk (by omega) (by omega) hp.stackW.1
  have hdisjSA := hp.stackArDisj
  have hslots1 : Slots c m1 := hslots.of_kept hp hkept.space hpush fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; dsimp only
    exact ⟨by omega, Or.inr (by dsimp only; omega)⟩
  have hslots2 : Slots c o.store := hslots1.of_kept hp hkept1.space hkeptO' fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; dsimp only
    exact ⟨by omega, Or.inr (by dsimp only; omega)⟩
  have hptrs1 : PtrsAt c m1 done 0 0 := hptrs.of_kept hp hkept.space hpush fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; dsimp only [NumDisjoint] at hdisjSA ⊢
    exact ⟨by omega, by omega⟩
  have hptrs2 : PtrsAt c o.store done l 0 := by
    have h0 := hptrs1.of_kept hp hkept1.space hkeptO' fun w hw => by
      rw [List.mem_singleton] at hw; subst hw; dsimp only [NumDisjoint] at hdisjSA ⊢
      exact ⟨by omega, by omega⟩
    exact ⟨fun k hk0 _ => (Nat.not_lt_zero _ hk0).elim, h0.pending, h0.tmpSlot⟩
  have hcsO := hretO.2.2
  have hrspO : word o.values 4 = c.call.rsp - 296 := by
    rw [hretO.2.1]; change word A 4 + 8 = _; rw [hA4]; bv_omega
  refine ⟨o.values, o.store, hsteps.mono (by
    change max 1 ((Fn.cycle.ir place_cycle).counts 7).length + (Bm ⟨A, m1⟩ + 1) ≤ _
    have hc7 : max 1 ((Fn.cycle.ir place_cycle).counts 7).length = 8 := by decide
    omega),
    ⟨hrspO, hcsO.2.2.1.trans hA12, hcsO.2.2.2.1.trans hA13, hcsO.2.2.2.2.1.trans hA14,
      hcsO.2.2.2.2.2.1.trans hA15, hcsO.2.2.2.2.2.2.trans hActl, hdfO.trans hAdf⟩,
    hcsO.1.trans hA3, hcsO.2.1.trans hA5, hkept2, hslots2, hptrs2, ⟨m1,hpush,hkeptO',by simpa only [hA7,hA6,hl_toNat] using byteCopy⟩⟩

private theorem b2_call {Bm : Call → Nat} {B256 : Nat}
    (hmc : SatisfiesWithin image "memcpy" (memcpySpec image.code) Bm)
    (hB : ∀ cm, (word cm.args 2).toNat ≤ 256 → Bm cm ≤ B256)
    {c : CycleCtx} (hp : Pre c) {done rem l i : Nat}
    (hsum : done + rem = c.width) (hl1 : 1 ≤ l) (hl2 : l ≤ min rem 256) (hi : i < c.n)
    (v : Regs) (m : KernelData) (hf : FrameRegs c rem v)
    (hbx : word v 3 = c.ar + BitVec.ofNat 64 (8 * i)) (hbp : word v 5 = BitVec.ofNat 64 l)
    (hkept : KeptBytes c.call.mem m (cycleWrites c)) (hslots : Slots c m)
    (hptrs : PtrsAt c m done l i) :
    ∃ v' m', StepsLe image (4 + (B256 + 1)) (atBlock 2 Fn.cycle.b2 v m)
        (atBlock 3 Fn.cycle.b3 v' m') ∧
      FrameRegs c rem v' ∧ word v' 3 = c.ar + BitVec.ofNat 64 (8 * i) ∧
      word v' 5 = BitVec.ofNat 64 l ∧
      KeptBytes c.call.mem m' (cycleWrites c) ∧ Slots c m' ∧ PtrsAt c m' done l i ∧
      CopyEffect c m m' (c.ptrs i+BitVec.ofNat 64 done) (memLoad m (c.ar+BitVec.ofNat 64 (8*(i+1))) 64) l := by
  have hr := hp.rspRoom
  have hlim := hp.stackLimit
  obtain ⟨h304, h296, h40, -, -, -, -⟩ := hp.rspSubs
  have har := hp.arR.1
  have hsub := (sub_rsp_add c.call.rsp).1
  have h4 : Value.get 64 v[4] = c.call.rsp - 296 := hf.rsp
  have h3 : Value.get 64 v[3] = c.ar + BitVec.ofNat 64 (8 * i) := hbx
  have h3p8 : c.ar + BitVec.ofNat 64 (8 * i) + 8 = c.ar + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; bv_omega
  have hiAddr : (c.ar + BitVec.ofNat 64 (8 * i)).toNat = c.ar.toNat + 8 * i :=
    toNat_add_ofNat har (by omega)
  have hi1Addr : (c.ar + BitVec.ofNat 64 (8 * (i + 1))).toNat = c.ar.toNat + 8 * (i + 1) :=
    toNat_add_ofNat har (by omega)
  have hrdi : Readable m (c.ar + BitVec.ofNat 64 (8 * i)) 8 :=
    hkept.readable (hp.arR.sub (by omega) (by omega))
  have hrdi1 : Readable m (c.ar + BitVec.ofNat 64 (8 * (i + 1))) 8 :=
    hkept.readable (hp.arR.sub (by omega) (by omega))
  have hwCall : Writable image.code m (c.call.rsp - 304) 8 :=
    hkept.writable (hp.stackW.sub (by omega) (by omega))
  have hdstLoad : memLoad m (c.ar + BitVec.ofNat 64 (8 * i)) 64 = c.ptrs i + BitVec.ofNat 64 done :=
    hptrs.pending i (Nat.le_refl _) hi
  let srcPtr := memLoad m (c.ar + BitVec.ofNat 64 (8 * (i + 1))) 64
  let m1 := memStore m (c.call.rsp - 304) (0x4102ea : BitVec 64)
  have hstep2 : ∃ A : Regs,
      (atBlock 2 Fn.cycle.b2 v m).blockStep image =
        .ofOption (Thread.enterFn image "memcpy" A m1 [.call "cycle" 3 (some ⟨64, 0x4102ea⟩)]) ∧
      word A 2 = BitVec.ofNat 64 l ∧ word A 3 = c.ar + BitVec.ofNat 64 (8 * i) ∧
      word A 4 = c.call.rsp - 304 ∧ word A 5 = BitVec.ofNat 64 l ∧
      word A 6 = srcPtr ∧ word A 7 = c.ptrs i + BitVec.ofNat 64 done ∧
      word A 12 = c.ar + BitVec.ofNat 64 (8 * c.n) ∧ word A 13 = BitVec.ofNat 64 rem ∧
      word A 14 = c.ar ∧ word A 15 = word c.call.args 15 ∧
      savedControls A = savedControls c.call.args ∧ A[22] = c.call.args[22] := by
    rw [Thread.blockStep_enter func_cycle, Fn.cycle.b2_eval]
    simp only [h4, h3, h3p8, hsub, pc18, hrdi, hrdi1, hwCall, hdstLoad, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rfl
    exact ⟨hbp, hbx, rfl, hbp, rfl, rfl, hf.r12, hf.r13, hf.r14, hf.r15, hf.controls, hf.df⟩
  obtain ⟨A, hcall, hA2, hA3, hA4, hA5, hA6, hA7, hA12, hA13, hA14, hA15, hActl, hAdf⟩ := hstep2
  have hpush : KeptBytes m m1 [(c.call.rsp - 304, 8)] := KeptBytes.store m (c.call.rsp - 304) (0x4102ea : BitVec 64)
  have hmemStk : (c.call.rsp - 304, 304) ∈ cycleWrites c := List.mem_cons_self ..
  have hkept1 : KeptBytes c.call.mem m1 (cycleWrites c) :=
    hkept.extend hpush hmemStk (by omega) (by omega) hp.stackW.1
  have hret1 : memLoad m1 (c.call.rsp - 304) 64 = 0x4102ea :=
    memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ hwCall
  have hl_toNat : (word A 2).toNat = l := by
    rw [hA2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨-, -, hwi, hdSi, hdAi⟩ := hp.elems i hi
  have hdstOff : (c.ptrs i + BitVec.ofNat 64 done).toNat = (c.ptrs i).toNat + done :=
    toNat_add_ofNat hwi.1 (by omega)
  -- `srcPtr` is either `c.ptrs (i + 1) + done` (when `i + 1 < n`) or `tmp = rsp - 296` (when `i + 1 = n`)
  have hsrcOk : Readable m1 srcPtr l ∧
      NumDisjoint (srcPtr, l) (c.ptrs i + BitVec.ofNat 64 done, l) := by
    by_cases hlast : i + 1 = c.n
    · have hsrcEq : srcPtr = c.call.rsp - 296 := by
        change memLoad m (c.ar + BitVec.ofNat 64 (8 * (i + 1))) 64 = _
        rw [hlast]; exact hptrs.tmpSlot
      rw [hsrcEq]
      refine ⟨hkept1.readable (hp.stackR.sub (by omega) (by omega)), ?_⟩
      dsimp only [NumDisjoint] at hdSi ⊢; omega
    · have hi1 : i + 1 < c.n := by omega
      have hsrcEq : srcPtr = c.ptrs (i + 1) + BitVec.ofNat 64 done :=
        hptrs.pending (i + 1) (by omega) hi1
      obtain ⟨-, hri1, -, -, -⟩ := hp.elems (i + 1) hi1
      have hsrcOff : (c.ptrs (i + 1) + BitVec.ofNat 64 done).toNat = (c.ptrs (i + 1)).toNat + done :=
        toNat_add_ofNat hri1.1 (by omega)
      have hdisj := hp.elemDisj (i + 1) hi1 i hi (by omega)
      rw [hsrcEq]
      refine ⟨hkept1.readable (hri1.sub (by omega) (by omega)), ?_⟩
      dsimp only [NumDisjoint] at hdisj ⊢; omega
  have hpre : (memcpySpec image.code).pre ⟨A, m1⟩ A m1 := by
    refine ⟨⟨rfl, rfl⟩, hp.inj.of_space hkept1.space, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hAdf]; exact hp.df
    · rw [hA6, hl_toNat]; exact hsrcOk.1
    · rw [hA7, hl_toNat]; exact hkept1.writable (hwi.sub (by omega) (by omega))
    · rw [hA6, hA7, hl_toNat]; exact hsrcOk.2
    · refine ⟨?_, ?_⟩
      · change Readable m1 (word A 4) 8; rw [hA4]; exact hkept1.readable (hp.stackR.sub (by omega) (by omega))
      · change (memLoad m1 (word A 4) 64).toNat < Memory.userLimit
        rw [hA4, hret1]; unfold Memory.userLimit; decide
    · change NumDisjoint (word A 4, 8) (word A 7, (word A 2).toNat)
      rw [hA4, hA7, hl_toNat]; dsimp only [NumDisjoint] at hdSi ⊢; omega
  obtain ⟨o, ⟨hretO, -, hdfO, hkeptO, byteCopy⟩, hcont⟩ := StepsLe.call hmc func_cycle hcall hpre
  have hacc : Frame.accepts (some ⟨64, 0x4102ea⟩) o.tag = true := by
    rw [hretO.1]; change Frame.accepts (some ⟨64, 0x4102ea⟩) (some ⟨64, memLoad m1 (word A 4) 64⟩) = true
    rw [hA4, hret1]; simp
  have hent3 : Thread.enter image "cycle" 3 o.values o.store [] =
      some (atBlock 3 Fn.cycle.b3 o.values o.store) := by
    simp [Thread.enter_of_func func_cycle, Fn.cycle.ir]
  have hsteps := hcont _ hacc hent3
  have hBm : Bm ⟨A, m1⟩ ≤ B256 := hB ⟨A, m1⟩ (by rw [hl_toNat]; omega)
  have hkeptO' : KeptBytes m1 o.store [(c.ptrs i + BitVec.ofNat 64 done, l)] := by
    simpa only [hA7, hl_toNat] using hkeptO
  have hkept2 : KeptBytes c.call.mem o.store (cycleWrites c) :=
    hkept1.extend hkeptO' (Pre.elemRangeMem hi) (by omega) (by omega) hwi.1
  have hdisjSA := hp.stackArDisj
  have hslots1 : Slots c m1 := hslots.of_kept hp hkept.space hpush fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; dsimp only
    exact ⟨by omega, Or.inr (by dsimp only; omega)⟩
  have hslots2 : Slots c o.store := hslots1.of_kept hp hkept1.space hkeptO' fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; dsimp only [NumDisjoint] at hdSi ⊢
    exact ⟨by have := hwi.1; omega, by omega⟩
  have hptrs1 : PtrsAt c m1 done l i := hptrs.of_kept hp hkept.space hpush fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; dsimp only [NumDisjoint] at hdisjSA ⊢
    exact ⟨by omega, by omega⟩
  have hptrs2 : PtrsAt c o.store done l i := hptrs1.of_kept hp hkept1.space hkeptO' fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; dsimp only [NumDisjoint] at hdAi ⊢
    exact ⟨by have := hwi.1; omega, by omega⟩
  have hcsO := hretO.2.2
  have hrspO : word o.values 4 = c.call.rsp - 296 := by
    rw [hretO.2.1]; change word A 4 + 8 = _; rw [hA4]; bv_omega
  refine ⟨o.values, o.store, hsteps.mono (by
    change max 1 ((Fn.cycle.ir place_cycle).counts 2).length + (Bm ⟨A, m1⟩ + 1) ≤ _
    have hc2 : max 1 ((Fn.cycle.ir place_cycle).counts 2).length = 4 := by decide
    omega),
    ⟨hrspO, hcsO.2.2.1.trans hA12, hcsO.2.2.2.1.trans hA13, hcsO.2.2.2.2.1.trans hA14,
      hcsO.2.2.2.2.2.1.trans hA15, hcsO.2.2.2.2.2.2.trans hActl, hdfO.trans hAdf⟩,
    hcsO.1.trans hA3, hcsO.2.1.trans hA5, hkept2, hslots2, hptrs2, ⟨m1,hpush,hkeptO',by simpa only [hA7,hA6,hl_toNat] using byteCopy⟩⟩

/-! ## Inner and outer loop inductions -/

private theorem innerLoop {Bm : Call → Nat} {B256 : Nat}
    (hmc : SatisfiesWithin image "memcpy" (memcpySpec image.code) Bm)
    (hB : ∀ cm, (word cm.args 2).toNat ≤ 256 → Bm cm ≤ B256)
    {c : CycleCtx} (hp : Pre c) {done rem l : Nat}
    (hsum : done + rem = c.width) (hl1 : 1 ≤ l) (hl2 : l ≤ min rem 256) :
    ∀ k i (v : Regs) (m : KernelData), i + k = c.n →
      FrameRegs c rem v → word v 3 = c.ar + BitVec.ofNat 64 (8 * i) →
      word v 5 = BitVec.ofNat 64 l →
      KeptBytes c.call.mem m (cycleWrites c) → Slots c m → PtrsAt c m done l i →
      ∃ v' m', StepsLe image (k * (B256 + 9) + 2) (atBlock 4 Fn.cycle.b4 v m)
          (atBlock 5 Fn.cycle.b5 v' m') ∧
        FrameRegs c rem v' ∧ word v' 5 = BitVec.ofNat 64 l ∧
        KeptBytes c.call.mem m' (cycleWrites c) ∧ Slots c m' ∧ PtrsAt c m' (done + l) 0 0 ∧
        (done=0 → l=c.width → Records c m i → SavedFirst c m → Records c m' c.n) := by
  intro k
  induction k with
  | zero =>
    intro i v m hik hf hbx hbp hkept hslots hptrs
    have hiEq : i = c.n := by omega
    obtain ⟨v1, hstep4, hf1, -, hbp1⟩ := b4_step hp v m hf hbx (by omega)
    rw [ite_eq_right (not_not_intro hiEq)] at hstep4
    have hptrs' : PtrsAt c m (done + l) 0 0 :=
      ⟨fun j hj0 _ => (Nat.not_lt_zero _ hj0).elim,
       fun j _ hjn => hptrs.advanced j (by omega) hjn,
       hptrs.tmpSlot⟩
    exact ⟨v1, m, (StepsLe.blockAt (n := 2) func_cycle hstep4 (by decide)).mono (by omega),
      hf1, hbp1.trans hbp, hkept, hslots, hptrs', fun _ _ h _ => hiEq ▸ h⟩
  | succ k ih =>
    intro i v m hik hf hbx hbp hkept hslots hptrs
    have hne : i ≠ c.n := by omega
    obtain ⟨v1, hstep4, hf1, hbx1, hbp1⟩ := b4_step hp v m hf hbx (by omega)
    rw [ite_eq_left hne] at hstep4
    obtain ⟨v2, m2, hcall2, hf2, hbx2, hbp2, hkept2, hslots2, hptrs2, copy⟩ :=
      b2_call hmc hB hp hsum hl1 hl2 (by omega) v1 m hf1 (hbx1.trans hbx) (hbp1.trans hbp)
        hkept hslots hptrs
    obtain ⟨v3, m3, hstep3, hf3, hbx3, hbp3, hkept3, hslots3, hptrs3, write⟩ :=
      b3_step hp v2 m2 hf2 hbx2 hbp2 (by omega) hkept2 hslots2 hptrs2
    obtain ⟨v', m', hrest, hf', hbp', hkept', hslots', hptrs', finish⟩ :=
      ih (i + 1) v3 m3 (by omega) hf3 hbx3 hbp3 hkept3 hslots3 hptrs3
    refine ⟨v', m',
      (((StepsLe.blockAt (n := 2) func_cycle hstep4 (by decide)).trans hcall2).trans
        ((StepsLe.blockAt (n := 2) func_cycle hstep3 (by decide)).trans hrest)).mono ?_,
      hf', hbp', hkept', hslots', hptrs', ?_⟩
    · rw [Nat.succ_mul]; omega
    · rintro rfl rfl records tmp
      have fit : c.width ≤ 256 := Nat.le_trans hl2 (Nat.min_le_right _ _)
      have valid : i < c.n := by omega
      have src : memLoad m (c.ar+BitVec.ofNat 64 (8*(i+1))) 64 = source c i := by
        unfold source
        split
        · rename_i next; simpa using hptrs.pending (i+1) (by omega) next
        · rename_i last; rw [show i+1=c.n by omega]; exact hptrs.tmpSlot
      rw [src,show c.ptrs i+BitVec.ofNat 64 0=c.ptrs i by bv_omega] at copy
      have state := copyNext hp.regions (hp.inj.of_space hkept.space) fit valid records tmp copy
      have updated := increment hp.regions (hp.inj.of_space hkept2.space) fit valid state.1 state.2 write
      exact finish rfl rfl updated.1 updated.2

private theorem outerLoop {Bm : Call → Nat} {B256 : Nat}
    (hmc : SatisfiesWithin image "memcpy" (memcpySpec image.code) Bm)
    (hB : ∀ cm, (word cm.args 2).toNat ≤ 256 → Bm cm ≤ B256)
    {c : CycleCtx} (hp : Pre c) :
    ∀ chunks done rem (v : Regs) (m : KernelData),
      done + rem = c.width → rem ≤ 256 * chunks →
      FrameRegs c rem v → KeptBytes c.call.mem m (cycleWrites c) → Slots c m →
      PtrsAt c m done 0 0 →
      ∃ o, ExecWithin image (chunks * ((c.n + 1) * B256 + 9 * c.n + 15) + 9)
          (atBlock 6 Fn.cycle.b6 v m) o ∧
        (cycleSpec image.code).post c o ∧
          (c.width ≤ 256 → (done=0 ∨ rem=0) → Records c m (if done=0 then 0 else c.n) →
            Records c o.store c.n) := by
  have drained {done : Nat} {m : KernelData} (eq : done+0=c.width)
      (known : Records c m (if done=0 then 0 else c.n)) : Records c m c.n := by
    by_cases z : done=0
    · have empty : c.width=0 := by omega
      intro k hk j hj; omega
    · simpa only [ite_eq_right z] using known
  have hwidthLt : c.width < 2 ^ 64 := (word c.call.args 7).isLt
  intro chunks
  induction chunks with
  | zero =>
    intro done rem v m hsum hle hf hkept hslots hptrs
    have hrem0 : rem = 0 := by omega
    obtain ⟨v1, hstep6, hf1⟩ := b6_step v m hf (by omega)
    rw [ite_eq_left hrem0] at hstep6
    obtain ⟨o, hstep9, hret, hdf, hstore⟩ := b9_step hp v1 m hf1 hkept hslots
    exact ⟨o,
      (ExecWithin.step func_cycle (N := 2) (by decide) (by decide) hstep6
        (ExecWithin.doneAt func_cycle hstep9 (by decide : _ ≤ 7))).mono (by omega),
      ⟨hret, hdf, hstore ▸ hkept⟩, fun _ _ known => hstore ▸ drained (hrem0 ▸ hsum) known⟩
  | succ chunks ih =>
    intro done rem v m hsum hle hf hkept hslots hptrs
    obtain ⟨v1, hstep6, hf1⟩ := b6_step v m hf (by omega)
    by_cases hrem0 : rem = 0
    · rw [ite_eq_left hrem0] at hstep6
      obtain ⟨o, hstep9, hret, hdf, hstore⟩ := b9_step hp v1 m hf1 hkept hslots
      exact ⟨o,
        (ExecWithin.step func_cycle (N := 2) (by decide) (by decide) hstep6
          (ExecWithin.doneAt func_cycle hstep9 (by decide : _ ≤ 7))).mono (by omega),
        ⟨hret, hdf, hstore ▸ hkept⟩, fun _ _ known => hstore ▸ drained (hrem0 ▸ hsum) known⟩
    · rw [ite_eq_right hrem0] at hstep6
      let l := min rem 256
      obtain ⟨v2, m2, hcall7, hf2, hbx2, hbp2, hkept2, hslots2, hptrs2, save⟩ :=
        b7_call hmc hB hp hsum (by omega) v1 m hf1 hkept hslots hptrs
      obtain ⟨v2', hstep8, hf2', hbx2', hbp2'⟩ := b8_step v2 m2 hf2
      have hbx2'' : word v2' 3 = c.ar + BitVec.ofNat 64 (8 * 0) := by
        rw [hbx2', hbx2]; simp
      obtain ⟨v3, m3, hinner, hf3, hbp3, hkept3, hslots3, hptrs3, shifted⟩ :=
        innerLoop hmc hB hp hsum (by omega) (Nat.le_refl l) c.n 0 v2' m2 (by omega)
          hf2' hbx2'' (hbp2'.trans hbp2) hkept2 hslots2 hptrs2
      obtain ⟨v4, hstep5, hf4⟩ := b5_step v3 m3 hf3 hbp3 (by omega) (by omega)
      obtain ⟨o, hrest, hpost, final⟩ :=
        ih (done + l) (rem - l) v4 m3 (by omega) (by omega) hf4 hkept3 hslots3 hptrs3
      have hiterSteps : StepsLe image ((c.n + 1) * B256 + 9 * c.n + 15)
          (atBlock 6 Fn.cycle.b6 v m) (atBlock 6 Fn.cycle.b6 v4 m3) := by
        have h := (((StepsLe.blockAt (n := 2) func_cycle hstep6 (by decide)).trans hcall7).trans
          ((StepsLe.blockAt (n := 1) func_cycle hstep8 (by decide)).trans
            (hinner.trans (StepsLe.blockAt (n := 1) func_cycle hstep5 (by decide)))))
        refine h.mono ?_
        have : (c.n + 1) * B256 = c.n * B256 + B256 := Nat.succ_mul c.n B256
        have : c.n * (B256 + 9) = c.n * B256 + 9 * c.n := by
          rw [Nat.mul_add, Nat.mul_comm c.n 9]
        omega
      refine ⟨o, (hiterSteps.exec hrest).mono ?_, hpost, ?_⟩
      · rw [Nat.succ_mul chunks]; omega
      · intro fit start known
        have zero := start.resolve_right hrem0
        subst done
        have width : rem = c.width := by omega
        have full : l = c.width := by dsimp [l]; omega
        rw [show c.ptrs 0+BitVec.ofNat 64 0=c.ptrs 0 by bv_omega] at save
        change CopyEffect c m m2 (c.call.rsp-296) (c.ptrs 0) l at save
        have init := saveFirst hp.regions (hp.inj.of_space hkept.space) fit hp.nPos
          (by simpa only [↓reduceIte] using known) (full ▸ save)
        have complete := shifted rfl full init.2 init.1
        apply final fit (Or.inr (by omega))
        simpa only [ite_eq_right (by omega : ¬ 0+l=0)] using complete

end Cycle

/-- **`cycle` satisfies its counted contract**, parameterized over any counted `memcpy` contract. -/
theorem cycle_contents_within_of {Bm : Call → Nat} {B256 : Nat}
    (hmc : SatisfiesWithin image "memcpy" (memcpySpec image.code) Bm)
    (hB : ∀ cm, (word cm.args 2).toNat ≤ 256 → Bm cm ≤ B256) :
    SatisfiesWithin image "cycle" (Cycle.contentsSpec image.code)
      (fun c => Cycle.bound B256 c.width c.n) := by
  rintro c args m ⟨⟨rfl, rfl⟩, hinj, hdf, hn1, hn2, hrsp, hstkR, hstkW, hretLt,
    harR, harW, hdisjSA, helems, helemDisj⟩
  have hp : Cycle.Pre c :=
    ⟨hinj, hdf, hn1, hn2, hrsp, hstkR, hstkW, hretLt, harR, harW, hdisjSA, helems, helemDisj⟩
  obtain ⟨v1, hstep0, hk1, hdf1, h21, h61, h71⟩ := Cycle.b0_step c.call.args c.call.mem
  have hent : Thread.enterFn image "cycle" c.call.args c.call.mem [] =
      some (Cycle.atBlock 0 Fn.cycle.b0 c.call.args c.call.mem) := by
    simp [Thread.enterFn_of_func func_cycle, Fn.cycle.ir]; rfl
  by_cases hnEq1 : ((word c.call.args 2).setWidth 32 == 1) = true
  · rw [ite_eq_left hnEq1] at hstep0
    obtain ⟨o, hstep10, hret, hdfO, hstore⟩ := Cycle.b10_step c hp v1 hk1 hdf1
    exact ⟨_, o, hent,
      (ExecWithin.step func_cycle (N := 2) (by decide) (by decide) hstep0
        (ExecWithin.doneAt func_cycle hstep10 (by decide : _ ≤ 1))).mono
        (by dsimp only; unfold Cycle.bound; omega),
      ⟨hret, hdfO, hstore ▸ KeptBytes.refl _ _⟩, by
        intro _ k hk j hj
        have one : c.n=1 := congrArg BitVec.toNat (beq_iff_eq.mp hnEq1)
        have z : k=0 := by omega
        subst k
        simp only [hstore,Cycle.nextIndex,one]
        rfl⟩
  · rw [ite_eq_right hnEq1] at hstep0
    obtain ⟨v2, m2, hstep1, hf2, hkept2, hslots2, hptrs2, records⟩ :=
      Cycle.b1_step hp v1 hk1 hdf1 h21 h61 h71
    let chunks := (c.width + 255) / 256
    have hchunks : c.width ≤ 256 * chunks := by omega
    obtain ⟨o, hex, hpost, rotated⟩ :=
      Cycle.outerLoop hmc hB hp chunks 0 c.width v2 m2 (by omega) hchunks hf2 hkept2 hslots2 hptrs2
    exact ⟨_, o, hent,
      (ExecWithin.step func_cycle (N := 2) (by decide) (by decide) hstep0
        (ExecWithin.step func_cycle (N := 12) (by decide) (by decide) hstep1 hex)).mono
        (by dsimp only [chunks]; unfold Cycle.bound; omega),
      hpost,fun fit => rotated fit (Or.inl rfl) records⟩

/-- Counted termination and ABI frame for all widths, with the bytewise rotation
conclusion for any payload that fits in one 256-byte chunk. -/
theorem cycle_contents_within :
    SatisfiesWithin image "cycle" (Cycle.contentsSpec image.code)
      (fun c => Cycle.bound (Memcpy.bound 256) c.width c.n) :=
  cycle_contents_within_of memcpy_within fun _ h => by unfold Memcpy.bound; omega

theorem cycle_within_of {Bm : Call → Nat} {B256 : Nat}
    (hmc : SatisfiesWithin image "memcpy" (memcpySpec image.code) Bm)
    (hB : ∀ cm, (word cm.args 2).toNat ≤ 256 → Bm cm ≤ B256) :
    SatisfiesWithin image "cycle" (cycleSpec image.code) (fun c => Cycle.bound B256 c.width c.n) := by
  intro c v m pre
  obtain ⟨t,o,entry,run,post,_⟩ := cycle_contents_within_of hmc hB c v m pre
  exact ⟨t,o,entry,run,post⟩

/-- **Unconditional counted contract for `cycle`**, composed with `memcpy_within`. -/
theorem cycle_within :
    SatisfiesWithin image "cycle" (cycleSpec image.code)
      (fun c => Cycle.bound (Memcpy.bound 256) c.width c.n) :=
  cycle_within_of memcpy_within fun _ h => by unfold Memcpy.bound; omega

/-- Uncounted corollary (`Satisfies`). -/
theorem cycle_satisfies : Satisfies image "cycle" (cycleSpec image.code) :=
  cycle_within.satisfies

#print axioms cycle_within

end ProvableZdr.Llama2c
