import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfDirState
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Shlim
import ProvableZdr.Llama2c.Img.Evals437
import ProvableZdr.Llama2c.Img.Evals438
import ProvableZdr.Llama2c.Img.Evals440
import ProvableZdr.Llama2c.Img.Evals441
import ProvableZdr.Llama2c.Img.Evals442
import ProvableZdr.Llama2c.Img.Evals443
import ProvableZdr.Llama2c.Img.Evals446
import ProvableZdr.Llama2c.Img.Evals447
import ProvableZdr.Llama2c.Img.Evals448
import ProvableZdr.Llama2c.Img.Evals449
import ProvableZdr.Llama2c.Img.Evals461
import ProvableZdr.Llama2c.Img.Evals464

/-! # `vfscanf`: the `%02hhX` directive

From the loop head at format byte 3 (`%`): the width `02`, the length `hh`
(size −2) and the conversion `X`; the destination from the `va_list`
(`gp_offset` 16 → 24); `__shlim(f, 0)` and the whitespace skip (none);
`__shlim(f, 2)`; the jump table to `__intscan(f, 16, 0, −1)`; the size jump
table to the byte store; the count; and back to the loop head at byte 9. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

theorem pcDirShlim1 : place_vfscanf.pc Fn.vfscanf.code 347 = 4257999#64 := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem vfDirectivePrefix {c : VfCall} {B p : BitVec 64} {d : BitVec 8} {s : SF}
    {v : Regs} {m : KernelData} {Bk : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (pre : VfPre c B p) (h : VfAt c B p 3 3 6 0 16#32 d s v m) (len6 : c.bs.length = 6)
    (hex3 : isHex c.bs[3]! = true)
    (k : ∀ v' m' s', VfWidth c B p d s' v' m' →
      Runs Bk ⟨"vfscanf", 103, 0, ⟨v', Fn.vfscanf.b103 place_vfscanf, m'⟩, []⟩ Q) :
    Runs (1200 + Bk) (vfHead v m) Q := by
  have hs := h.fr.space
  have fr := pre.frame
  have sep := pre.sep
  have fl := pre.low
  have plow := pre.piece.low
  have al := pre.apReg.low
  have sepFA : Sep c.mem p 232 c.ap 24 := ⟨sep.left, pre.apReg, pre.apFile.symm⟩
  have sepRA : Sep c.mem B 640 c.ap 24 := ⟨fr, pre.apReg, pre.apFrame.symm⟩
  -- the format bytes 3..8
  have fmtV : ∀ k, k < 11 → memLoad m (4272247#64 + BitVec.ofNat 64 k) 8 =
      ((Stdio.Formats.scanFormat ++ [0])[k]!).toBitVec := fun k hk => by
    have ek := toNat_add_ofNat (show (4272247#64 : BitVec 64).toNat + 11 ≤ Memory.userLimit by decide) hk
    rw [h.fr.loadIn pre (y := 4272247#64) (n := 11) (by decide) pre.fmtFrame pre.fmtFile pre.fmtAp pre.fmtDst
      (by rw [ek]; omega) (by rw [ek]; omega)]
    have hl : k < (Stdio.Formats.scanFormat ++ [0]).length := by
      rw [List.length_append, scanFormat_length]; simp; omega
    rw [pre.fmt.2.2 k hl, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  have fmtA : ∀ k, k < 11 → Apart c.mem (4272247#64 + BitVec.ofNat 64 k) 1 B 640 ∧
      Apart c.mem (4272247#64 + BitVec.ofNat 64 k) 1 c.ap 24 ∧
      (4272247#64 + BitVec.ofNat 64 k).toNat + 1 ≤ Memory.userLimit ∧
      Readable c.mem (4272247#64 + BitVec.ofNat 64 k) 1 := fun k hk => by
    have ek := toNat_add_ofNat (show (4272247#64 : BitVec 64).toNat + 11 ≤ Memory.userLimit by decide) hk
    have l11 : (4272247#64 : BitVec 64).toNat + 11 ≤ Memory.userLimit := by decide
    refine ⟨Apart.within pre.fmtFrame l11 fl (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _),
      Apart.within pre.fmtAp l11 al (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _), by omega,
      pre.fmt.2.1.sub (by omega) (by rw [scanFormat_length]; omega)⟩
  have f3 : memLoad m 4272250#64 8 = 37#8 := (fmtV 3 (by decide)).trans (by rw [scanFormat_eq]; decide)
  have f4 : memLoad m 4272251#64 8 = 48#8 := (fmtV 4 (by decide)).trans (by rw [scanFormat_eq]; decide)
  have f5 : memLoad m 4272252#64 8 = 50#8 := (fmtV 5 (by decide)).trans (by rw [scanFormat_eq]; decide)
  have f6 : memLoad m 4272253#64 8 = 104#8 := (fmtV 6 (by decide)).trans (by rw [scanFormat_eq]; decide)
  have f7 : memLoad m 4272254#64 8 = 104#8 := (fmtV 7 (by decide)).trans (by rw [scanFormat_eq]; decide)
  have f8 : memLoad m 4272255#64 8 = 88#8 := (fmtV 8 (by decide)).trans (by rw [scanFormat_eq]; decide)
  obtain ⟨a3F, a3A, l3, r3⟩ := fmtA 3 (by decide)
  obtain ⟨a4F, a4A, l4, r4⟩ := fmtA 4 (by decide)
  obtain ⟨a5F, a5A, l5, r5⟩ := fmtA 5 (by decide)
  obtain ⟨a6F, a6A, l6, r6⟩ := fmtA 6 (by decide)
  obtain ⟨a7F, a7A, l7, r7⟩ := fmtA 7 (by decide)
  obtain ⟨a8F, a8A, l8, r8⟩ := fmtA 8 (by decide)
  simp only [BitVec.reduceAdd] at a3F a3A l3 r3 a4F a4A l4 r4 a5F a5A l5 r5
  simp only [BitVec.reduceAdd] at a6F a6A l6 r6 a7F a7A l7 r7 a8F a8A l8 r8
  -- the va_list
  have gpR : Readable m c.ap 4 := readOfSpace hs (pre.apReg.read.sub (Nat.le_refl _) (by omega))
  have e16 := toNat_add_ofNat pre.apReg.read.1 (show 16 < 24 by omega)
  have ap16 : memLoad m (c.ap + 16#64) 64 = c.rsa := by
    rw [h.fr.load (by omega) ?_ ?_ ?_ ?_]
    · exact pre.ap16
    · exact Apart.within pre.apFrame al fl (by omega) (by omega) (Nat.le_refl _) (by omega)
    · exact Apart.within pre.apFile al pre.sep.left.low (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    · simpa using pre.apReg.apartAt 16 8 0 4 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
    · exact Apart.within pre.apDst al pre.dstW.1 (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have ap16R : Readable m (c.ap + 16#64) 8 := readOfSpace hs (pre.apReg.read.sub (by omega) (by omega))
  have slotL := pre.slotRead.1
  have slotv : memLoad m (c.rsa + 16#64) 64 = c.dst := by
    rw [h.fr.loadIn pre (y := c.rsa + 16#64) (n := 8) slotL pre.slotFrame pre.slotFile pre.slotAp pre.slotDst
      (Nat.le_refl _) (by omega)]
    exact pre.slot
  have slotR : Readable m (c.rsa + 16#64) 8 := readOfSpace hs pre.slotRead
  have ad16 : (16#64 : BitVec 64) + c.rsa = c.rsa + 16#64 := BitVec.add_comm _ _
  have apW : Writable code m c.ap 4 := writeOfSpace hs (pre.apReg.write.sub (Nat.le_refl _) (by omega))
  have fR : ∀ {x : BitVec 64}, Readable c.mem x 1 → ∀ {k : KernelData}, Memory.space k = Memory.space c.mem →
      Readable k x 1 := fun hx _ hk => readOfSpace hk hx
  have slotRR : ∀ {k : KernelData}, Memory.space k = Memory.space c.mem → Readable k (c.rsa + 16#64) 8 :=
    fun hk => readOfSpace hk pre.slotRead
  apply Runs.mono
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b9_eval]
    scan_simp [h.r12, f3, readOfSpace hs r3, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b10_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b11_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b12_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b13_eval]
    scan_simp [h.r12, f4, readOfSpace hs r4, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf,
      Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b53_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b54_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b55_eval]
    scan_simp [h.r12, f5, readOfSpace hs r5, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf,
      Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b56_eval]
    scan_simp [h.r12, h.r3, h.fr.gpv, gpR, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b57_eval]
    scan_simp [h.r12, h.r3, ap16, ap16R, apW, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b58_eval]
    scan_simp [h.r12, ad16, slotv, slotRR, pre.apReg.outRead0 pre.slotAp slotL, h.r4, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sepRA.outB0, sepRA.outAB0, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b59_eval]
    scan_simp [h.r12, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b65_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b64_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, f5, fR r5, fr.outRead a5F l5, pre.apReg.outRead0 a5A l5, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b65_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b64_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, f6, fR r6, fr.outRead a6F l6, pre.apReg.outRead0 a6A l6, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b65_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b66_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, h.r4, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sepRA.outB0, sepRA.outAB0, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b67_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b68_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b69_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b70_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b71_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b111_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, f7, fR r7, fr.outRead a7F l7, pre.apReg.outRead0 a7A l7, h.r4, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sepRA.outB0, sepRA.outAB0, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b112_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, f8, fR r8, fr.outRead a8F l8, pre.apReg.outRead0 a8A l8, h.r4, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sepRA.outB0, sepRA.outAB0, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b99_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b100_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, h.r4, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sepRA.outB0, sepRA.outAB0, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b101_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, h.r4, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sepRA.outB0, sepRA.outAB0, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b102_eval]
    scan_simp [h.r12, sw_8_64_8, sw_32_64, sw_8_64_32, h.r4, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sepRA.outB0, sepRA.outAB0, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  have frM1 : VfFrame c B p 24#32 d (memStore (memStore (memStore (memStore (memStore (memStore m c.ap 24#32) (B + 224#64) c.dst) (B + 240#64) 0#32) (B + 244#64) 4294967295#32) (B + 244#64) 4294967294#32) (B + 236#64) 88#32) :=
    ((((((h.fr.storeAp pre 24#32).storeIn pre 224 c.dst (Or.inr (Or.inl ⟨by decide, by decide⟩)) (by decide)).storeIn
      pre 240 0#32 (Or.inr (Or.inr ⟨by decide, by decide⟩)) (by decide)).storeIn pre 244 4294967295#32
      (Or.inr (Or.inr ⟨by decide, by decide⟩)) (by decide)).storeIn pre 244 4294967294#32
      (Or.inr (Or.inr ⟨by decide, by decide⟩)) (by decide)).storeIn pre 236 88#32
      (Or.inr (Or.inr ⟨by decide, by decide⟩)) (by decide))
  have hsM1 : Memory.space (memStore (memStore (memStore (memStore (memStore (memStore m c.ap 24#32) (B + 224#64) c.dst) (B + 240#64) 0#32) (B + 244#64) 4294967295#32) (B + 244#64) 4294967294#32) (B + 236#64) 88#32) = Memory.space c.mem := frM1.space
  apply Runs.callK shlimS_within (c := ⟨⟨_, memStore (memStore (memStore (memStore (memStore (memStore (memStore m c.ap 24#32) (B + 224#64) c.dst) (B + 240#64) 0#32) (B + 244#64) 4294967295#32) (B + 244#64) 4294967294#32) (B + 236#64) 88#32) (B + 216#64) 4257999#64⟩, c.src, s⟩) lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b118_eval]
    scan_simp [h.r12, h.r4, h.r15, fr.wrL, pcDirShlim1]
    rfl
  · have hs' : Memory.space (memStore (memStore (memStore (memStore (memStore (memStore (memStore m c.ap 24#32) (B + 224#64) c.dst) (B + 240#64) 0#32) (B + 244#64) 4294967295#32) (B + 244#64) 4294967294#32) (B + 236#64) 88#32) (B + 216#64) 4257999#64) = Memory.space c.mem := by
      simp only [space_memStore]; exact hs
    refine ⟨⟨rfl, rfl⟩, ?r, ?s, ?l⟩
    case r => call_norm; exact ⟨fr.rdL hs' (by decide), by scan_simp [fr.hitL]; decide⟩
    case s => call_norm; exact (sep.subR 216 8 (by decide) (by decide)).ofSpace hs'
    case l =>
      change Live (memStore (memStore (memStore (memStore (memStore (memStore (memStore m c.ap 24#32) (B + 224#64) c.dst) (B + 240#64) 0#32) (B + 244#64) 4294967295#32) (B + 244#64) 4294967294#32) (B + 236#64) 88#32) (B + 216#64) 4257999#64) p c.src s
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals scan_simp [sep.out, sep.outA0, sepFA.outB0, sepFA.outAB0, h.live.flags, h.live.rpos,
        h.live.rend, h.live.wpos, h.live.wbase, h.live.read, h.live.buf, h.live.size, h.live.mode, h.live.lock,
        h.live.cookie, h.live.shend, h.live.shlim, h.live.shcnt]
  · intro o1 post1
    obtain ⟨⟨tag1, rsp1, keep1⟩, df1, live1, kept1⟩ := post1
    call_norm at tag1 rsp1 keep1 df1 live1 kept1
    try simp only [h.r15] at live1 kept1
    simp only [SF.shlimTo, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at live1
    obtain ⟨w3, w5, w12, w13, w14, w15, wctl⟩ := keep1
    have hs1 : Memory.space o1.store = Memory.space c.mem := by
      rw [kept1.space]; simp only [space_memStore]; exact hs
    have fr1 : VfFrame c B p 24#32 d o1.store :=
      (frM1.storeIn pre 216 4257999#64 (Or.inl (by decide)) (by decide)).transfer pre
        (kept1.widen (fun w hw => by
          rw [List.mem_singleton] at hw; subst hw
          exact ⟨(p, 232), by simp [vfInner], Nat.le_refl _, Nat.le_refl _, sep.left.low⟩))
    have b3v : memLoad o1.store (c.src + 3#64) 8 = (c.bs[3]!).toBitVec := by
      have e3 := toNat_add_ofNat plow (show 3 < c.bs.length + 1 by omega)
      rw [fr1.loadIn pre (y := c.src) (n := c.bs.length + 1) plow pre.pieceFrame pre.pieceFile pre.pieceAp
        pre.pieceDst (by rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, e3]; omega)
        (by rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, e3]; omega)]
      have := pre.piece.byte 3 (by omega)
      simp only [List.getElem_append_left (show 3 < c.bs.length by omega)] at this
      rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, this]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 3 < c.bs.length by omega)]
    have b3R : ∀ {k : KernelData}, Memory.space k = Memory.space c.mem → Readable k (c.src + 3#64) 1 :=
      fun hk => readOfSpace hk (by simpa using pre.piece.readByte 3 (by omega))
    have e3' : (c.src + 3#64).toNat = c.src.toNat + 3 := toNat_add_ofNat plow (show 3 < c.bs.length + 1 by omega)
    have pa3 : Apart c.mem (c.src + 3#64) 1 p 232 :=
      Apart.within pre.pieceFile plow sep.left.low (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    have pl3 : (c.src + 3#64).toNat + 1 ≤ Memory.userLimit := by omega
    have st3 := h.st.rpos; have st6 := h.st.rend
    try simp only [BitVec.ofNat_eq_ofNat] at st3 st6
    have ne36 : (c.src + 3#64 = c.src + 6#64) = False := by
      apply eq_false; intro e; have := congrArg (fun x => x - c.src) e; simp at this
    refine ⟨by rw [tag1]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
      by simp only [Thread.enter_of_func lookupVf, Fn.vfscanf.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
    apply Runs.mono (B' := 250 + Bk)
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b119_eval]
      scan_simp [Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b120_eval]
      scan_simp [w15, h.r15, hs1, sep.left.rdL, live1.rpos, live1.shend, st3, st6, ne36,
        Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b121_eval]
      scan_simp [w15, h.r15, sep.left.wrL, sep.left.outRead pa3 pl3, b3v, b3R, Thread.enter_of_func lookupVf,
        Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b122_eval]
      scan_simp [hex_ns1 _ hex3, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b123_eval]
      scan_simp [hex_ns2 _ hex3, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b124_eval]
      scan_simp [w15, h.r15, hs1, sep.left.rdL, sep.left.hitL, sep.left.skipL, live1.shlim,
        Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b125_eval]
      scan_simp [w15, h.r15, hs1, sep.left.wrL, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b126_eval]
      scan_simp [w15, h.r15, hs1, sep.left.rdL, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    have st3' : c.src + 3#64 + 1#64 - 1#64 = c.src + 3#64 := by bv_omega
    refine k _ _ { s with rpos := c.src + 3#64, shlim := 0#64, shend := s.rend, shcnt := c.src - s.rpos }
      ⟨?r3, ?r4, ?r5, ?r12, ?r14, ?r15, ?df, ?ctl, ?fr, ?live, ?st, ?locals⟩
    case r3 => call_norm; rw [w3, h.r3]; rfl
    case r4 => call_norm; rw [rsp1]
    case r5 => call_norm; rw [w5, h.r5]
    case r12 => call_norm; rw [w12]
    case r14 => call_norm; rw [w14]
    case r15 => call_norm; rw [w15, h.r15]
    case df => call_norm; rw [df1, h.df]
    case ctl =>
      have hc := h.ctl
      simp only [savedControls] at hc wctl ⊢
      try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at wctl ⊢
      rw [wctl]; exact hc
    case fr =>
      apply fr1.transfer pre
      have fp := sep.left.ofSpace hs1
      apply fp.keptStore (mem := by simp) (a := 8#64) _ _ (by decide)
      exact fp.keptStore (KeptBytes.refl _ _) (by simp) (a := 8#64) _ (by decide)
    case live =>
      constructor <;> scan_simp [hs1, w15, h.r15, st3, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, live1.flags, live1.rend,
        live1.wpos, live1.wbase, live1.read, live1.buf, live1.size, live1.mode, live1.lock,
        live1.cookie, live1.shend, live1.shlim, live1.shcnt]
    case st => exact ⟨rfl, h.st.rend, h.st.cookie, h.st.mode⟩
    case locals =>
      have hs' := (frM1.storeIn pre 216 4257999#64 (Or.inl (by decide)) (by decide)).space
      have sf := sep.ofSpace hs'
      constructor <;> scan_simp [hs1, w15, h.r15, sep.symm.out, kept1.loadL sf.right sf.apart, fr.hitL, fr.skipL]
    all_goals first | exact And.intro (by decide +kernel) (by decide) | (simp only [← Nat.add_assoc, Nat.reduceAdd]; exact Nat.add_le_add_right (by decide) Bk)
  all_goals first | exact And.intro (by decide +kernel) (by decide) | (simp only [← Nat.add_assoc, Nat.reduceAdd]; exact Nat.add_le_add_right (by decide) Bk)

end ProvableZdr.Llama2c.Musl.Fmt.Scan
