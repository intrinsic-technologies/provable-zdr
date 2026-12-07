import ProvableZdr.Llama2c.Img.Evals487
import ProvableZdr.Llama2c.Img.Evals488
import ProvableZdr.Llama2c.Img.Evals489
import ProvableZdr.Llama2c.Img.Evals490
import ProvableZdr.Llama2c.Img.Evals491
import ProvableZdr.Llama2c.Img.Evals492
import ProvableZdr.Llama2c.Img.Evals493
import ProvableZdr.Llama2c.Img.Evals494
import ProvableZdr.Llama2c.Img.Evals495
import ProvableZdr.Llama2c.Img.Evals496
import ProvableZdr.Llama2c.Img.Evals497
import ProvableZdr.Llama2c.Img.Evals498
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Shgetc
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Table

/-! # `__intscan(f, 16, 0, ULLONG_MAX)` at width 2 on two hex digits

The `%02hhX` conversion: `vfscanf` has set `shlim(f, 2)` with `rpos` at the
first digit. Two in-place reads give the digits; the third read hits the
width limit and `__shgetc` returns EOF without reading. The result is
`16 h + l`. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

set_option maxRecDepth 8192 in
theorem lookupIntscan : image.func "__intscan" = some (Fn.__intscan.ir place___intscan) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__intscan.fn, place___intscan⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__intscan")) rfl

theorem hex_ns1 : ∀ b : UInt8, isHex b = true →
    (decide ((BitVec.setWidth 32 (BitVec.setWidth 64 b.toBitVec - 9#64)).toNat < 4) ||
      BitVec.setWidth 32 (BitVec.setWidth 64 b.toBitVec - 9#64) == 4#32) = false := by decide +kernel

theorem hex_ns2 : ∀ b : UInt8, isHex b = true → BitVec.setWidth 32 (BitVec.setWidth 64 b.toBitVec) ≠ 32#32 := by
  decide +kernel

theorem hex_sign : ∀ b : UInt8, isHex b = true →
    (!(andFlags (BitVec.setWidth 32 (BitVec.setWidth 64 b.toBitVec - 43#64) &&& 4294967293#32)).ZF.getD false) =
      true := by
  decide +kernel

theorem zext_eq48 : ∀ b : UInt8, (BitVec.setWidth 32 (BitVec.setWidth 64 b.toBitVec) = 48#32) = (b = 48) := by
  decide +kernel

theorem zext_sext : ∀ b : UInt8,
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 b.toBitVec)) = BitVec.setWidth 64 b.toBitVec := by
  decide +kernel

theorem tabBase : place___intscan.pc Fn.__intscan.code 47 + 7#64 +
    BitVec.signExtend 64 (place___intscan.rel32 Fn.__intscan.code 0) = 4278657#64 := by decide +kernel

theorem tabAddr (x : BitVec 64) : place___intscan.pc Fn.__intscan.code 47 +
    (7#64 + (BitVec.signExtend 64 (place___intscan.rel32 Fn.__intscan.code 0) + x)) = 4278657#64 + x := by
  rw [← tabBase]; bv_omega

theorem tabIdx (b : UInt8) : 4278656#64 + BitVec.ofNat 64 (1 + b.toNat) = 4278657#64 + BitVec.setWidth 64 b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := b.toNat_lt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
  omega

theorem hex_le15 : ∀ b : UInt8, isHex b = true →
    (!(decide ((BitVec.setWidth 8 (BitVec.setWidth 64 (UInt8.ofNat (hexValue b)).toBitVec)).toNat < 15) ||
      BitVec.setWidth 8 (BitVec.setWidth 64 (UInt8.ofNat (hexValue b)).toBitVec) == 15#8)) = false := by
  decide +kernel

theorem hex_lt16a : ∀ b : UInt8, isHex b = true →
    (!decide ((BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 8 (BitVec.setWidth 64 (UInt8.ofNat (hexValue b)).toBitVec)))).toNat < 16)) = false := by
  decide +kernel

theorem tabBase' : place___intscan.pc Fn.__intscan.code 47 +
    (7#64 + BitVec.signExtend 64 (place___intscan.rel32 Fn.__intscan.code 0)) = 4278657#64 := by
  rw [← tabBase]; bv_omega

theorem cbw_zext : ∀ b : UInt8,
    cbwSpec 64 (BitVec.setWidth 32 (BitVec.setWidth 64 b.toBitVec)) = BitVec.setWidth 64 b.toBitVec := by
  decide +kernel

theorem hex_lt16b : ∀ b : UInt8, isHex b = true →
    (!decide ((BitVec.setWidth 32 (BitVec.setWidth 64 (UInt8.ofNat (hexValue b)).toBitVec)).toNat < 16)) = false := by
  decide +kernel

theorem cbw_m1 : cbwSpec 64 4294967295#32 = 18446744073709551615#64 := by decide +kernel

theorem sext0 : BitVec.signExtend 64 0#32 = 0#64 := by decide

theorem pcShgetcRet : place___intscan.pc Fn.__intscan.code 217 = 4263336#64 := by decide +kernel

theorem combine : ∀ n m : Fin 16,
    BitVec.setWidth 64 (BitVec.setWidth 32 (UInt8.ofNat n.val).toBitVec <<< shiftCount 32 4#8 |||
      BitVec.setWidth 32 (UInt8.ofNat m.val).toBitVec) = BitVec.ofNat 64 (16 * n.val + m.val) := by decide

theorem combine0 : ∀ m : Fin 16,
    BitVec.setWidth 64 (BitVec.setWidth 32 (UInt8.ofNat m.val).toBitVec) = BitVec.ofNat 64 (16 * 0 + m.val) := by
  decide

theorem hex_nx1 : ∀ b : UInt8, isHex b = true →
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 b.toBitVec))) ||| 32#32 ≠ 120#32 := by
  decide +kernel

theorem hex_nx2 : ∀ b : UInt8, isHex b = true → BitVec.setWidth 32 (BitVec.setWidth 64 b.toBitVec) ||| 32#32 ≠ 120#32 := by
  decide +kernel

theorem tabBase3 : place___intscan.pc Fn.__intscan.code 78 + 7#64 +
    BitVec.signExtend 64 (place___intscan.rel32 Fn.__intscan.code 3) = 4278657#64 := by decide +kernel

theorem tabBase3' : place___intscan.pc Fn.__intscan.code 78 +
    (7#64 + BitVec.signExtend 64 (place___intscan.rel32 Fn.__intscan.code 3)) = 4278657#64 := by
  rw [← tabBase3]; bv_omega

theorem tabAddr3 (x : BitVec 64) : place___intscan.pc Fn.__intscan.code 78 +
    (7#64 + (BitVec.signExtend 64 (place___intscan.rel32 Fn.__intscan.code 3) + x)) = 4278657#64 + x := by
  rw [← tabBase3]; bv_omega

theorem sw_8_64_8 (x : BitVec 8) : (x.setWidth 64).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq; simp
theorem sw_32_64 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp
theorem sw_8_64_32 (x : BitVec 8) : (x.setWidth 64).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp

theorem hex_ja : ∀ n : Fin 16,
    (!(decide ((BitVec.setWidth 32 (UInt8.ofNat n.val).toBitVec).toNat < 134217727) ||
      BitVec.setWidth 32 (UInt8.ofNat n.val).toBitVec == 134217727#32)) = false := by decide

def intscanSpec : FnSpec KernelData where
  Ctx := ReadCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ v[22].get 1 = 0 ∧
    Sep m (word v 7) 232 (c.rsp - 216) 224 ∧ Live m (word v 7) c.src c.s ∧
    c.s.cookie = c.src + BitVec.ofNat 64 c.pos ∧ c.pos ≤ c.bs.length ∧
    Piece m c.src c.bs ∧ Apart m c.src (c.bs.length + 1) (c.rsp - 216) 224 ∧
    Apart m c.src (c.bs.length + 1) (word v 7) 232 ∧
    TableAt m ∧ Apart m 4278656#64 257 (c.rsp - 216) 224 ∧ Apart m 4278656#64 257 (word v 7) 232 ∧
    (word v 6).setWidth 32 = 16#32 ∧ (word v 2).setWidth 32 = 0#32 ∧ word v 1 = 18446744073709551615#64 ∧
    5 ≤ c.bs.length ∧ isHex (c.bs[3]!) = true ∧ isHex (c.bs[4]!) = true ∧
    c.s.rpos = c.src + 3#64 ∧ c.s.shend = c.src + 5#64 ∧ c.s.shlim = 2#64 ∧
    c.s.shcnt = 18446744073709551613#64
  post c o := c.Returns o ∧ o.values[22] = c.args[22] ∧
    word o.values 0 = BitVec.ofNat 64 (16 * hexValue (c.bs[3]!) + hexValue (c.bs[4]!)) ∧
    Live o.store (word c.args 7) c.src
      { c.s with rpos := c.src + 5#64, shend := c.src + 5#64, shlim := 18446744073709551615#64,
                 shcnt := 18446744073709551613#64 } ∧
    KeptBytes c.mem o.store [(c.rsp - 216, 216), (word c.args 7, 232)]

set_option maxHeartbeats 20000000 in
theorem intscan_within : SatisfiesWithin image "__intscan" intscanSpec (fun c => 9 * c.k + 1500) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, df, sep, live, cookie, posLe, piece, srcApart, srcFile, tab, tabApart,
    tabFile, base, pok, lim, len5, hex3, hex4, r3, e5, l2, c3⟩
  change ReadCall at c
  have fr := sep.right
  obtain ⟨-, -⟩ := (fr.base_toNat (by decide) : 216 ≤ c.rsp.toNat ∧ _)
  have rsp : c.rsp = (c.rsp - 216) + 216#64 := by bv_omega
  generalize hB : c.rsp - 216 = B at fr sep srcApart tabApart rsp
  generalize hp : word c.args 7 = p at sep live srcFile tabFile
  have entry : Thread.enterFn image "__intscan" c.args c.mem [] =
      some ⟨"__intscan", 0, 0, ⟨c.args, Fn.__intscan.b0 place___intscan, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupIntscan]; rfl
  have g4 : Value.get 64 c.args[4] = B + 216#64 := rsp
  have g7 : Value.get 64 c.args[7] = p := hp
  have g6 : BitVec.setWidth 32 (Value.get 64 c.args[6]) = 16#32 := base
  have g2 : BitVec.setWidth 32 (Value.get 64 c.args[2]) = 0#32 := pok
  have g1 : Value.get 64 c.args[1] = 18446744073709551615#64 := lim
  have plow := piece.low
  have b3 := piece.byte 3 (by omega)
  have b4 := piece.byte 4 (by omega)
  refine within_of_runs entry ?_
  apply Runs.mono
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b0_eval]
    scan_simp [g4, g6, fr.wrL, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b1_eval]
    scan_simp [g6, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  have ne35 : c.src + 3#64 ≠ c.src + 5#64 := by bv_omega
  have e3 := toNat_add_ofNat plow (show 3 < c.bs.length + 1 by omega)
  have pa3 : Apart c.mem (c.src + 3#64) 1 B 224 :=
    Apart.within srcApart plow fr.low (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have pf3 : Apart c.mem (c.src + 3#64) 1 p 232 :=
    Apart.within srcFile plow sep.left.low (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have pl3 : (c.src + 3#64).toNat + 1 ≤ Memory.userLimit := by
    have : (c.src + 3#64).toNat = c.src.toNat + 3 := e3; omega
  have b3' : memLoad c.mem (c.src + 3#64) 8 = (c.bs[3]!).toBitVec := by
    have := b3; simp only [List.getElem_append_left (show 3 < c.bs.length by omega)] at this
    rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, this]; simp [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show 3 < c.bs.length by omega)]
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b2_eval]
    scan_simp [Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b3_eval]
    scan_simp [g7, live.rpos, live.shend, r3, e5, ne35, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
      sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupIntscan,
      Fn.__intscan.ir]
    rfl
  have rd3 : ∀ {k : KernelData}, Memory.space k = Memory.space c.mem → Readable k (c.src + 3#64) 1 :=
    fun hs => readOfSpace hs (by simpa using piece.readByte 3 (by omega))
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b4_eval]
    scan_simp [g7, live.rpos, r3, fr.outRead pa3 pl3, sep.left.outRead pf3 pl3, b3', rd3, hex_ns1 _ hex3, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
      sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out,
      Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b5_eval]
    scan_simp [hex_ns2 _ hex3, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b6_eval]
    scan_simp [hex_sign _ hex3, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b9_eval]
    scan_simp [g6, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  have tabL : ∀ b : UInt8, (4278657#64 + BitVec.setWidth 64 b.toBitVec).toNat + 1 ≤ Memory.userLimit := by
    intro b; have := tab.read.1; rw [← tabIdx]
    have e := toNat_add_ofNat tab.read.1 (show 1 + b.toNat < 257 by have := b.toNat_lt; omega)
    rw [e]; have := b.toNat_lt; omega
  have tabA : ∀ b : UInt8, Apart c.mem (4278657#64 + BitVec.setWidth 64 b.toBitVec) 1 B 224 := by
    intro b; rw [← tabIdx]
    have e := toNat_add_ofNat tab.read.1 (show 1 + b.toNat < 257 by have := b.toNat_lt; omega)
    exact Apart.within tabApart tab.read.1 fr.low (by rw [e]; omega) (by rw [e]; have := b.toNat_lt; omega)
      (Nat.le_refl _) (Nat.le_refl _)
  have tabF : ∀ b : UInt8, Apart c.mem (4278657#64 + BitVec.setWidth 64 b.toBitVec) 1 p 232 := by
    intro b; rw [← tabIdx]
    have e := toNat_add_ofNat tab.read.1 (show 1 + b.toNat < 257 by have := b.toNat_lt; omega)
    exact Apart.within tabFile tab.read.1 sep.left.low (by rw [e]; omega) (by rw [e]; have := b.toNat_lt; omega)
      (Nat.le_refl _) (Nat.le_refl _)
  have tabRd : ∀ (b : UInt8) {k : KernelData}, Memory.space k = Memory.space c.mem →
      Readable k (4278657#64 + BitVec.setWidth 64 b.toBitVec) 1 := by
    intro b k hs
    have hb := b.toNat_lt
    have e := toNat_add_ofNat tab.read.1 (show 1 + b.toNat < 257 by omega)
    rw [← tabIdx]
    exact readOfSpace hs (tab.read.sub (by rw [e]; omega) (by rw [e]; omega))
  have tabLd : ∀ b : UInt8, memLoad c.mem (4278657#64 + BitVec.setWidth 64 b.toBitVec) 8 =
      (scanTable[1 + b.toNat]!).toBitVec := by
    intro b; rw [← tabIdx]; exact tab.bytes _ (by have := b.toNat_lt; omega)
  have outTB : ∀ (b : UInt8) {k : KernelData} {bb : BitVec 64} {w r : Nat} (v : BitVec w),
      Memory.space k = Memory.space c.mem → r / 8 ≤ 1 ∧ bb.toNat + w / 8 ≤ 224 ∧ 0 < w / 8 →
      memLoad (memStore k (B + bb) v) (4278657#64 + BitVec.setWidth 64 b.toBitVec) r =
        memLoad k (4278657#64 + BitVec.setWidth 64 b.toBitVec) r := fun b => fr.outRead (tabA b) (tabL b)
  have outTF : ∀ (b : UInt8) {k : KernelData} {bb : BitVec 64} {w r : Nat} (v : BitVec w),
      Memory.space k = Memory.space c.mem → r / 8 ≤ 1 ∧ bb.toNat + w / 8 ≤ 232 ∧ 0 < w / 8 →
      memLoad (memStore k (p + bb) v) (4278657#64 + BitVec.setWidth 64 b.toBitVec) r =
        memLoad k (4278657#64 + BitVec.setWidth 64 b.toBitVec) r := fun b => sep.left.outRead (tabF b) (tabL b)
  have ne45 : c.src + 4#64 ≠ c.src + 5#64 := by bv_omega
  have e4 := toNat_add_ofNat plow (show 4 < c.bs.length + 1 by omega)
  have pa4 : Apart c.mem (c.src + 4#64) 1 B 224 :=
    Apart.within srcApart plow fr.low (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have pf4 : Apart c.mem (c.src + 4#64) 1 p 232 :=
    Apart.within srcFile plow sep.left.low (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have pl4 : (c.src + 4#64).toNat + 1 ≤ Memory.userLimit := by
    have : (c.src + 4#64).toNat = c.src.toNat + 4 := e4; omega
  have b4' : memLoad c.mem (c.src + 4#64) 8 = (c.bs[4]!).toBitVec := by
    have := b4; simp only [List.getElem_append_left (show 4 < c.bs.length by omega)] at this
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, this]; simp [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show 4 < c.bs.length by omega)]
  have rd4 : ∀ {k : KernelData}, Memory.space k = Memory.space c.mem → Readable k (c.src + 4#64) 1 :=
    fun hs => readOfSpace hs (by simpa using piece.readByte 4 (by omega))
  have hv3 : hexValue (c.bs[3]!) < 16 := (hex_facts _ hex3).1
  have hv4 : hexValue (c.bs[4]!) < 16 := (hex_facts _ hex4).1
  show Runs (9 * c.k + 1300) _ _
  by_cases h0 : c.bs[3]! = 48
  · have hz : hexValue (c.bs[3]!) = 0 := by rw [h0]; rfl
    have cmbB : BitVec.setWidth 64 (BitVec.setWidth 32 (UInt8.ofNat (hexValue c.bs[4]!)).toBitVec) =
        BitVec.ofNat 64 (16 * hexValue c.bs[3]! + hexValue c.bs[4]!) := by
      rw [hz]; exact combine0 ⟨_, hv4⟩
    have e48 : (BitVec.setWidth 32 (BitVec.setWidth 64 (c.bs[3]!).toBitVec) = 48#32) = True := by
      rw [zext_eq48]; exact eq_true h0
    apply Runs.mono
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b10_eval]
      scan_simp [e48, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b20_eval]
      scan_simp [g7, ne45, live.shend, e5, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b21_eval]
      scan_simp [g7, fr.outRead pa4 pl4, sep.left.outRead pf4 pl4, b4', rd4, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b22_eval]
      scan_simp [hex_nx1 _ hex4, hex_nx2 _ hex4, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b23_eval]
      scan_simp [zext_sext, cbw_zext, tabBase3, tabBase3', tabAddr3, tabRd, outTB, outTF, tabLd, table_hex _ hex4, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b13_eval]
      scan_simp [Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b14_eval]
      scan_simp [Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b75_eval]
      scan_simp [hex_lt16a _ hex4, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b76_eval]
      scan_simp [BitVec.zero_shiftLeft, BitVec.zero_or, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b77_eval]
      scan_simp [BitVec.zero_shiftLeft, BitVec.zero_or, sw_8_64_8, sw_32_64, sw_8_64_32, g7, live.shend, e5, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    have hs : Memory.space (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
          (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
          (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
          (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
          (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64) = Memory.space c.mem := by simp only [space_memStore]
    have k0 : KeptBytes c.mem (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
          (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
          (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
          (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
          (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64) [(B, 216), (p, 232)] := by
      have f216 : Region c.mem B 216 := by simpa using fr.sub 0 216 (by decide) (by decide)
      kept_chain2 f216, sep.left
    have ec : c.src + 5#64 - c.src + 18446744073709551613#64 = 2#64 := by
      rw [BitVec.add_comm c.src 5#64, BitVec.add_sub_cancel]; decide
    have ec2 : c.src - (c.src + 5#64) + 2#64 = 18446744073709551613#64 := by
      rw [← BitVec.sub_sub, BitVec.sub_self, BitVec.zero_sub]; decide
    apply Runs.mono (B' := 9 * c.k + 700)
    apply Runs.callK shgetc_within (c := ⟨⟨_, (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
          (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
          (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
          (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
          (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64)⟩, c.src, c.bs, { c.s with rpos := c.src + 5#64 }, c.pos⟩)
      lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b72_eval]
      scan_simp [BitVec.zero_shiftLeft, BitVec.zero_or, sw_8_64_8, sw_32_64, sw_8_64_32, fr.wrL, pcShgetcRet, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    · refine ⟨⟨rfl, rfl⟩, ?r, ?d, ?s, ?l, cookie, posLe, ?pc, ?pa, ?pf, Or.inr ⟨?l0, ?le⟩⟩
      all_goals call_norm
      case r => exact ⟨fr.rdL hs (by decide), by scan_simp [fr.hitL]; decide⟩
      case d => exact df
      case s => exact (sep.subR0 144 (by decide) (by decide)).ofSpace hs
      case l =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals scan_simp [g7, sep.out, sep.outA0, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, live.flags,
          live.rpos, live.rend, live.wpos, live.wbase, live.read, live.buf, live.size, live.mode, live.lock,
          live.cookie, live.shend, live.shlim, live.shcnt]
      case pc =>
        refine piece.kept k0 (fun w hw => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Apart.within srcApart plow fr.low (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            (by dsimp only; omega)
        · exact srcFile
      case pa =>
        exact Apart.of_space' hs (Apart.within srcApart plow fr.low (Nat.le_refl _) (Nat.le_refl _)
          (Nat.le_refl _) (by omega))
      case pf => exact Apart.of_space' hs srcFile
      case l0 => rw [l2]; decide
      case le => simp only [ReadCall.cnt, c3, ec, l2]; decide
    · intro o1 post1
      obtain ⟨⟨tag1, rsp1, keep1⟩, df1, kept1, res1⟩ := post1
      call_norm at tag1 rsp1 keep1 df1 kept1 res1
      obtain ⟨w3, w5, w12, w13, w14, w15, wctl⟩ := keep1
      have l2' : ¬ c.s.shlim = 0#64 := by rw [l2]; decide
      rw [ite_eq_right l2'] at res1
      obtain ⟨ax1, live1⟩ := res1
      call_norm at live1
      have hs1 : Memory.space o1.store = Memory.space c.mem := by rw [kept1.space, hs]
      have hW : ∀ a : BitVec 64, 136 ≤ a.toNat → ∀ w ∈ [(B, 136), (p, 232)], w = (p, 232) ∨
          ∃ o : BitVec 64, w.1 = B + o ∧ o.toNat + w.2 ≤ 224 ∧ (a.toNat + 64 / 8 ≤ o.toNat ∨ o.toNat + w.2 ≤ a.toNat) := by
        intro a ha w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · refine Or.inr ⟨0#64, by simp, ?_, Or.inr ?_⟩ <;> dsimp only <;> simp only [BitVec.toNat_ofNat] <;> omega
        · exact Or.inl rfl
      have hW32 : ∀ a : BitVec 64, 136 ≤ a.toNat → ∀ w ∈ [(B, 136), (p, 232)], w = (p, 232) ∨
          ∃ o : BitVec 64, w.1 = B + o ∧ o.toNat + w.2 ≤ 224 ∧ (a.toNat + 32 / 8 ≤ o.toNat ∨ o.toNat + w.2 ≤ a.toNat) := by
        intro a ha w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · refine Or.inr ⟨0#64, by simp, ?_, Or.inr ?_⟩ <;> dsimp only <;> simp only [BitVec.toNat_ofNat] <;> omega
        · exact Or.inl rfl
      have ld : ∀ a : BitVec 64, 136 ≤ a.toNat → a.toNat + 8 ≤ 224 →
          memLoad o1.store (B + a) 64 = memLoad (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
          (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
          (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
          (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
          (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64) (B + a) 64 :=
        fun a ha hb => kept1.loadFrame (sep.ofSpace hs) ⟨by omega, by decide⟩ (hW a ha)
      have ld32 : memLoad o1.store (B + 152#64) 32 = memLoad (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
          (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
          (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
          (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
          (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64) (B + 152#64) 32 :=
        kept1.loadFrame (sep.ofSpace hs) ⟨by decide, by decide⟩ (hW32 _ (by decide))
      have tab0 : memLoad c.mem 4278656#64 8 = 255#8 := by
        have := tab.bytes 0 (by decide)
        rw [show (4278656#64 : BitVec 64) + BitVec.ofNat 64 0 = 4278656#64 from rfl, table_eof] at this
        exact this
      have tA0 : Apart c.mem 4278656#64 1 B 224 :=
        Apart.within tabApart tab.read.1 fr.low (Nat.le_refl _) (by decide) (Nat.le_refl _) (Nat.le_refl _)
      have tF0 : Apart c.mem 4278656#64 1 p 232 :=
        Apart.within tabFile tab.read.1 sep.left.low (Nat.le_refl _) (by decide) (Nat.le_refl _) (Nat.le_refl _)
      have tL0 : (4278656#64 : BitVec 64).toNat + 1 ≤ Memory.userLimit := by decide
      have ldT : memLoad o1.store 4278656#64 8 = memLoad (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
          (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
          (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
          (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
          (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64) 4278656#64 8 := by
        refine kept1.load (by decide) (fun w hw => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Apart.of_space' hs (Apart.within tabApart tab.read.1 fr.low (Nat.le_refl _) (by decide)
            (Nat.le_refl _) (by dsimp only; omega))
        · exact Apart.of_space' hs tF0
      have rdT : Readable o1.store 4278656#64 1 := readOfSpace hs1 (tab.read.sub (Nat.le_refl _) (by decide))
      have hret : c.ret = memLoad c.mem (B + 216#64) 64 := by unfold Call.ret; rw [rsp]
      have rret : (memLoad c.mem (B + 216#64) 64).toNat < Memory.userLimit := by rw [← hret]; exact ret.2
      have cmb := cmbB
      rw [cmb] at w5
      generalize hY : BitVec.ofNat 64 (16 * hexValue c.bs[3]! + hexValue c.bs[4]!) = Y at w5
      have hYlt : Y.toNat < 18446744073709551615 := by
        rw [← hY, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (m := 256) (by omega) (by decide))]
        omega
      simp only [ReadCall.cnt, c3, ec, ec2] at live1
      have l168 : memLoad o1.store (B + 168#64) 64 = Value.get 64 c.args[3] := by
        rw [ld 168#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
      have l176 : memLoad o1.store (B + 176#64) 64 = Value.get 64 c.args[5] := by
        rw [ld 176#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
      have l184 : memLoad o1.store (B + 184#64) 64 = Value.get 64 c.args[12] := by
        rw [ld 184#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
      have l192 : memLoad o1.store (B + 192#64) 64 = Value.get 64 c.args[13] := by
        rw [ld 192#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
      have l200 : memLoad o1.store (B + 200#64) 64 = Value.get 64 c.args[14] := by
        rw [ld 200#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
      have l208 : memLoad o1.store (B + 208#64) 64 = Value.get 64 c.args[15] := by
        rw [ld 208#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
      have l216 : memLoad o1.store (B + 216#64) 64 = memLoad c.mem (B + 216#64) 64 := by
        rw [ld 216#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
      have kfin : KeptBytes c.mem o1.store [(B, 216), (p, 232)] := by
        refine KeptBytes.absorb k0 kept1 (fun w hw => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨_, List.mem_cons_self, Nat.le_refl _, by dsimp only; omega, by have := fr.low; dsimp only; omega⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _, sep.left.low⟩
      have klist : [(c.rsp - 216, 216), (word c.args 7, 232)] = [(B, 216), (p, 232)] := by rw [hB, hp]
      refine ⟨by rw [tag1]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
        by simp only [Thread.enter_of_func lookupIntscan, Fn.__intscan.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
      apply Runs.mono (B' := 9 * 20)
      apply Runs.stepK lookupIntscan 20
      · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b73_eval]
        scan_simp [rsp1, hs1, ld32, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
        rfl
      apply Runs.stepK lookupIntscan 20
      · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b74_eval]
        scan_simp [ax1, cbw_m1, w15, hs1, rdT, ldT, fr.outRead tA0 tL0, sep.left.outRead tF0 tL0, tab0, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out,
          Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
        rfl
      apply Runs.stepK lookupIntscan 20
      · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b75_eval]
        scan_simp [w14, Refine.cmpSpec_CF, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
        rfl
      apply Runs.stepK lookupIntscan 20
      · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b79_eval]
        scan_simp [Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
        rfl
      apply Runs.stepK lookupIntscan 20
      · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b83_eval]
        scan_simp [w14, Refine.cmpSpec_CF, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
        rfl
      apply Runs.stepK lookupIntscan 20
      · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b68_eval]
        scan_simp [w3, hs1, live1.shlim, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
        rfl
      apply Runs.stepK lookupIntscan 20
      · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b70_eval]
        scan_simp [w5, w12, g1, hYlt, Refine.cmpSpec_CF, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
        rfl
      apply Runs.stepK lookupIntscan 20
      · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b71_eval]
        scan_simp [w5, w13, BitVec.xor_zero, BitVec.sub_zero, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
        rfl
      apply Runs.doneK lookupIntscan 20
      · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b47_eval]
        scan_simp [rsp1, hs1, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
            sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, l168, l176, l184, l192, l200, l208, l216, rret]
        rfl
      · refine ⟨⟨?qt, ?qr, ?qc⟩, ?qd, ?qv, ?ql, ?qk⟩
        case qt => rw [hret]
        case qr => call_norm; rw [g4]; bv_omega
        case qc =>
          call_norm; simp only [savedControls, true_and]
          try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
          exact wctl
        case qd =>
          try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
          exact df1
        case qv =>
          call_norm
          simp only [sext0, BitVec.xor_zero, BitVec.sub_zero]; exact hY.symm
        case ql => rw [hp]; exact live1
        case qk => rw [klist]; exact kfin
      all_goals first | decide | (dsimp only; omega)
    all_goals first | (simp only [ReadCall.k]; omega) | decide
  apply Runs.mono
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b10_eval]
    scan_simp [zext_eq48, h0, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b11_eval]
    scan_simp [zext_sext, tabAddr, tabRd, outTB, outTF, tabLd, table_hex _ hex3, Thread.enter_of_func lookupIntscan,
      Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b12_eval]
    scan_simp [hex_le15 _ hex3, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b13_eval]
    scan_simp [Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b14_eval]
    scan_simp [Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b75_eval]
    scan_simp [hex_lt16a _ hex3, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b76_eval]
    scan_simp [Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b77_eval]
    scan_simp [g7, ne45, live.shend, e5, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
      sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b78_eval]
    scan_simp [g7, fr.outRead pa4 pl4, sep.left.outRead pf4 pl4, b4', rd4, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
      sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out,
      Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b74_eval]
    scan_simp [cbw_zext, zext_sext, tabBase', tabRd, outTB, outTF, tabLd, table_hex _ hex4, Thread.enter_of_func lookupIntscan,
      Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b75_eval]
    scan_simp [hex_lt16b _ hex4, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b76_eval]
    scan_simp [BitVec.zero_shiftLeft, BitVec.zero_or, sw_8_64_8, sw_32_64, sw_8_64_32, hex_ja ⟨_, hv3⟩,
      Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  apply Runs.stepK lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b77_eval]
    scan_simp [BitVec.zero_shiftLeft, BitVec.zero_or, sw_8_64_8, sw_32_64, sw_8_64_32, g7, live.shend, e5, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
      sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  have hs : Memory.space (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
        (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
        (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
        (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
        (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64) = Memory.space c.mem := by simp only [space_memStore]
  have k0 : KeptBytes c.mem (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
        (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
        (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
        (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
        (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64) [(B, 216), (p, 232)] := by
    have f216 : Region c.mem B 216 := by simpa using fr.sub 0 216 (by decide) (by decide)
    kept_chain2 f216, sep.left
  have ec : c.src + 5#64 - c.src + 18446744073709551613#64 = 2#64 := by
    rw [BitVec.add_comm c.src 5#64, BitVec.add_sub_cancel]; decide
  have ec2 : c.src - (c.src + 5#64) + 2#64 = 18446744073709551613#64 := by
    rw [← BitVec.sub_sub, BitVec.sub_self, BitVec.zero_sub]; decide
  apply Runs.mono (B' := 9 * c.k + 700)
  apply Runs.callK shgetc_within (c := ⟨⟨_, (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
        (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
        (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
        (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
        (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64)⟩, c.src, c.bs, { c.s with rpos := c.src + 5#64 }, c.pos⟩)
    lookupIntscan 20
  · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b72_eval]
    scan_simp [BitVec.zero_shiftLeft, BitVec.zero_or, sw_8_64_8, sw_32_64, sw_8_64_32, fr.wrL, pcShgetcRet, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
    rfl
  · refine ⟨⟨rfl, rfl⟩, ?r, ?d, ?s, ?l, cookie, posLe, ?pc, ?pa, ?pf, Or.inr ⟨?l0, ?le⟩⟩
    all_goals call_norm
    case r => exact ⟨fr.rdL hs (by decide), by scan_simp [fr.hitL]; decide⟩
    case d => exact df
    case s => exact (sep.subR0 144 (by decide) (by decide)).ofSpace hs
    case l =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals scan_simp [g7, sep.out, sep.outA0, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, live.flags,
        live.rpos, live.rend, live.wpos, live.wbase, live.read, live.buf, live.size, live.mode, live.lock,
        live.cookie, live.shend, live.shlim, live.shcnt]
    case pc =>
      refine piece.kept k0 (fun w hw => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Apart.within srcApart plow fr.low (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
          (by dsimp only; omega)
      · exact srcFile
    case pa =>
      exact Apart.of_space' hs (Apart.within srcApart plow fr.low (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) (by omega))
    case pf => exact Apart.of_space' hs srcFile
    case l0 => rw [l2]; decide
    case le => simp only [ReadCall.cnt, c3, ec, l2]; decide
  · intro o1 post1
    obtain ⟨⟨tag1, rsp1, keep1⟩, df1, kept1, res1⟩ := post1
    call_norm at tag1 rsp1 keep1 df1 kept1 res1
    obtain ⟨w3, w5, w12, w13, w14, w15, wctl⟩ := keep1
    have l2' : ¬ c.s.shlim = 0#64 := by rw [l2]; decide
    rw [ite_eq_right l2'] at res1
    obtain ⟨ax1, live1⟩ := res1
    call_norm at live1
    have hs1 : Memory.space o1.store = Memory.space c.mem := by rw [kept1.space, hs]
    have hW : ∀ a : BitVec 64, 136 ≤ a.toNat → ∀ w ∈ [(B, 136), (p, 232)], w = (p, 232) ∨
        ∃ o : BitVec 64, w.1 = B + o ∧ o.toNat + w.2 ≤ 224 ∧ (a.toNat + 64 / 8 ≤ o.toNat ∨ o.toNat + w.2 ≤ a.toNat) := by
      intro a ha w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine Or.inr ⟨0#64, by simp, ?_, Or.inr ?_⟩ <;> dsimp only <;> simp only [BitVec.toNat_ofNat] <;> omega
      · exact Or.inl rfl
    have hW32 : ∀ a : BitVec 64, 136 ≤ a.toNat → ∀ w ∈ [(B, 136), (p, 232)], w = (p, 232) ∨
        ∃ o : BitVec 64, w.1 = B + o ∧ o.toNat + w.2 ≤ 224 ∧ (a.toNat + 32 / 8 ≤ o.toNat ∨ o.toNat + w.2 ≤ a.toNat) := by
      intro a ha w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine Or.inr ⟨0#64, by simp, ?_, Or.inr ?_⟩ <;> dsimp only <;> simp only [BitVec.toNat_ofNat] <;> omega
      · exact Or.inl rfl
    have ld : ∀ a : BitVec 64, 136 ≤ a.toNat → a.toNat + 8 ≤ 224 →
        memLoad o1.store (B + a) 64 = memLoad (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
        (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
        (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
        (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
        (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64) (B + a) 64 :=
      fun a ha hb => kept1.loadFrame (sep.ofSpace hs) ⟨by omega, by decide⟩ (hW a ha)
    have ld32 : memLoad o1.store (B + 152#64) 32 = memLoad (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
        (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
        (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
        (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
        (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64) (B + 152#64) 32 :=
      kept1.loadFrame (sep.ofSpace hs) ⟨by decide, by decide⟩ (hW32 _ (by decide))
    have tab0 : memLoad c.mem 4278656#64 8 = 255#8 := by
      have := tab.bytes 0 (by decide)
      rw [show (4278656#64 : BitVec 64) + BitVec.ofNat 64 0 = 4278656#64 from rfl, table_eof] at this
      exact this
    have tA0 : Apart c.mem 4278656#64 1 B 224 :=
      Apart.within tabApart tab.read.1 fr.low (Nat.le_refl _) (by decide) (Nat.le_refl _) (Nat.le_refl _)
    have tF0 : Apart c.mem 4278656#64 1 p 232 :=
      Apart.within tabFile tab.read.1 sep.left.low (Nat.le_refl _) (by decide) (Nat.le_refl _) (Nat.le_refl _)
    have tL0 : (4278656#64 : BitVec 64).toNat + 1 ≤ Memory.userLimit := by decide
    have ldT : memLoad o1.store 4278656#64 8 = memLoad (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
        (memStore c.mem (B + 208#64) (Value.get 64 c.args[15])) (B + 200#64) (Value.get 64 c.args[14]))
        (B + 192#64) (Value.get 64 c.args[13])) (B + 184#64) (Value.get 64 c.args[12]))
        (B + 176#64) (Value.get 64 c.args[5])) (B + 168#64) (Value.get 64 c.args[3]))
        (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 5#64)) (B + 152#64) 4#32) (B + 136#64) 4263336#64) 4278656#64 8 := by
      refine kept1.load (by decide) (fun w hw => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Apart.of_space' hs (Apart.within tabApart tab.read.1 fr.low (Nat.le_refl _) (by decide)
          (Nat.le_refl _) (by dsimp only; omega))
      · exact Apart.of_space' hs tF0
    have rdT : Readable o1.store 4278656#64 1 := readOfSpace hs1 (tab.read.sub (Nat.le_refl _) (by decide))
    have hret : c.ret = memLoad c.mem (B + 216#64) 64 := by unfold Call.ret; rw [rsp]
    have rret : (memLoad c.mem (B + 216#64) 64).toNat < Memory.userLimit := by rw [← hret]; exact ret.2
    have cmb := combine ⟨_, hv3⟩ ⟨_, hv4⟩
    dsimp only at cmb
    rw [cmb] at w5
    generalize hY : BitVec.ofNat 64 (16 * hexValue c.bs[3]! + hexValue c.bs[4]!) = Y at w5
    have hYlt : Y.toNat < 18446744073709551615 := by
      rw [← hY, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (m := 256) (by omega) (by decide))]
      omega
    simp only [ReadCall.cnt, c3, ec, ec2] at live1
    have l168 : memLoad o1.store (B + 168#64) 64 = Value.get 64 c.args[3] := by
      rw [ld 168#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
    have l176 : memLoad o1.store (B + 176#64) 64 = Value.get 64 c.args[5] := by
      rw [ld 176#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
    have l184 : memLoad o1.store (B + 184#64) 64 = Value.get 64 c.args[12] := by
      rw [ld 184#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
    have l192 : memLoad o1.store (B + 192#64) 64 = Value.get 64 c.args[13] := by
      rw [ld 192#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
    have l200 : memLoad o1.store (B + 200#64) 64 = Value.get 64 c.args[14] := by
      rw [ld 200#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
    have l208 : memLoad o1.store (B + 208#64) 64 = Value.get 64 c.args[15] := by
      rw [ld 208#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
    have l216 : memLoad o1.store (B + 216#64) 64 = memLoad c.mem (B + 216#64) 64 := by
      rw [ld 216#64 (by decide) (by decide)]; scan_simp [fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out]
    have kfin : KeptBytes c.mem o1.store [(B, 216), (p, 232)] := by
      refine KeptBytes.absorb k0 kept1 (fun w hw => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨_, List.mem_cons_self, Nat.le_refl _, by dsimp only; omega, by have := fr.low; dsimp only; omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _, sep.left.low⟩
    have klist : [(c.rsp - 216, 216), (word c.args 7, 232)] = [(B, 216), (p, 232)] := by rw [hB, hp]
    refine ⟨by rw [tag1]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
      by simp only [Thread.enter_of_func lookupIntscan, Fn.__intscan.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
    apply Runs.mono (B' := 9 * 20)
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b73_eval]
      scan_simp [rsp1, hs1, ld32, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b74_eval]
      scan_simp [ax1, cbw_m1, w15, hs1, rdT, ldT, fr.outRead tA0 tL0, sep.left.outRead tF0 tL0, tab0, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out,
        Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b75_eval]
      scan_simp [w14, Refine.cmpSpec_CF, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b79_eval]
      scan_simp [Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b83_eval]
      scan_simp [w14, Refine.cmpSpec_CF, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b68_eval]
      scan_simp [w3, hs1, live1.shlim, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b70_eval]
      scan_simp [w5, w12, g1, hYlt, Refine.cmpSpec_CF, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.stepK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b71_eval]
      scan_simp [w5, w13, BitVec.xor_zero, BitVec.sub_zero, Thread.enter_of_func lookupIntscan, Fn.__intscan.ir]
      rfl
    apply Runs.doneK lookupIntscan 20
    · rw [Thread.blockStep_enter lookupIntscan, Fn.__intscan.b47_eval]
      scan_simp [rsp1, hs1, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.left.hitL, sep.left.skipL,
          sep.left.skipA0L, sep.out, sep.outA0, sep.symm.out, l168, l176, l184, l192, l200, l208, l216, rret]
      rfl
    · refine ⟨⟨?qt, ?qr, ?qc⟩, ?qd, ?qv, ?ql, ?qk⟩
      case qt => rw [hret]
      case qr => call_norm; rw [g4]; bv_omega
      case qc =>
        call_norm; simp only [savedControls, true_and]
        try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
        exact wctl
      case qd =>
        try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
        exact df1
      case qv =>
        call_norm
        simp only [sext0, BitVec.xor_zero, BitVec.sub_zero]; exact hY.symm
      case ql => rw [hp]; exact live1
      case qk => rw [klist]; exact kfin
    all_goals first | decide | (dsimp only; omega)
  all_goals first | (simp only [ReadCall.k]; omega) | decide

end ProvableZdr.Llama2c.Musl.Fmt.Scan
