import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfState
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Shlim
import ProvableZdr.Llama2c.Img.Evals437
import ProvableZdr.Llama2c.Img.Evals438
import ProvableZdr.Llama2c.Img.Evals439
import ProvableZdr.Llama2c.Img.Evals440
import ProvableZdr.Llama2c.Img.Evals441
import ProvableZdr.Llama2c.Img.Evals463

/-! # `vfscanf`: one literal byte of the format

From the loop head with format byte `ch` (not NUL, space or `%`): `__shlim(f, 0)`,
one read, and the comparison. A match returns to the loop head one byte further
in both strings; a mismatch ungets the byte and leaves for the exit with the
count unchanged. `litInline` reads in place; `litCall` reads through
`__shgetc` (the buffer is empty: before the first refill, or at the end). -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

/-- A format byte `vfscanf` matches literally: not NUL, not space, not `%`. -/
def isLit (b : UInt8) : Bool := b != 0 && !(9 ≤ b.toNat && b.toNat ≤ 13) && b != 32 && b != 37

theorem lit_nz : ∀ b : UInt8, isLit b = true → b.toBitVec ≠ 0#8 := by decide +kernel

theorem lit_ns1 : ∀ b : UInt8, isLit b = true →
    (decide ((BitVec.setWidth 32 b.toBitVec - 9#32).toNat < 4) || BitVec.setWidth 32 b.toBitVec - 9#32 == 4#32) =
      false := by decide +kernel

theorem lit_ns2 : ∀ b : UInt8, isLit b = true → b.toBitVec ≠ 32#8 := by decide +kernel

theorem lit_pct : ∀ b : UInt8, isLit b = true → b.toBitVec ≠ 37#8 := by decide +kernel

theorem lit_pctB : ∀ b : UInt8, isLit b = true → (b.toBitVec == 37#8) = false := by decide +kernel

theorem zext32_ne {a b : UInt8} (h : a ≠ b) : BitVec.setWidth 32 a.toBitVec ≠ BitVec.setWidth 32 b.toBitVec := by
  intro e; apply h
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec] at this
  have := a.toNat_lt; have := b.toNat_lt
  exact UInt8.toNat_inj.mp (by omega)

theorem zext_msb : ∀ b : UInt8, (BitVec.setWidth 32 b.toBitVec).msb = false := by decide +kernel

theorem ofNat_add1 (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sw_ofNat (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem pcLitShlim : place_vfscanf.pc Fn.vfscanf.code 45 = 4256737#64 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem litInline {c : VfCall} {B p : BitVec 64} {j i mt : Nat} {gp : BitVec 32} {d : BitVec 8} {s : SF}
    {v : Regs} {m : KernelData} {Bk : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    {e : Nat} (pre : VfPre c B p) (h : VfAt c B p j i e mt gp d s v m) (hie : i < e)
    {ch : UInt8} (hj : j < 11) (fb : memLoad c.mem (4272247#64 + BitVec.ofNat 64 j) 8 = ch.toBitVec)
    (lit : isLit ch = true)
    (hit : ch = c.bs[i]! → ∀ v' m' s', VfAt c B p (j + 1) (i + 1) e mt gp d s' v' m' →
      Runs Bk (vfHead v' m') Q)
    (miss : ch ≠ c.bs[i]! → ∀ v' m', VfOut c B p (BitVec.ofNat 32 mt) gp d v' m' → Runs Bk (vfExit v' m') Q) :
    Runs (300 + Bk) (vfHead v m) Q := by
  have hi : i < c.bs.length := Nat.lt_of_lt_of_le hie h.elen
  have hs := h.fr.space
  have fr := pre.frame
  have sep := pre.sep
  have fl := pre.low
  have plow := pre.piece.low
  have ej := toNat_add_ofNat (show (4272247#64 : BitVec 64).toNat + 11 ≤ Memory.userLimit by decide) hj
  have ei := toNat_add_ofNat plow (show i < c.bs.length + 1 by omega)
  have fmtB : ∀ {k : KernelData} {gp' : BitVec 32} {d' : BitVec 8}, VfFrame c B p gp' d' k →
      memLoad k (4272247#64 + BitVec.ofNat 64 j) 8 = ch.toBitVec := fun fk => by
    rw [fk.loadIn pre (y := 4272247#64) (n := 11) (by decide) pre.fmtFrame pre.fmtFile pre.fmtAp pre.fmtDst
      (by rw [ej]; omega) (by rw [ej]; omega)]
    exact fb
  have fmtR : ∀ {k : KernelData}, Memory.space k = Memory.space c.mem →
      Readable k (4272247#64 + BitVec.ofNat 64 j) 1 := fun hk =>
    readOfSpace hk (pre.fmt.2.1.sub (by rw [ej]; omega) (by rw [ej, scanFormat_length]; omega))
  have srcB : ∀ {k : KernelData} {gp' : BitVec 32} {d' : BitVec 8}, VfFrame c B p gp' d' k →
      memLoad k (c.src + BitVec.ofNat 64 i) 8 = (c.bs[i]!).toBitVec := fun fk => by
    rw [fk.loadIn pre (y := c.src) (n := c.bs.length + 1) plow pre.pieceFrame pre.pieceFile pre.pieceAp
      pre.pieceDst (by rw [ei]; omega) (by rw [ei]; omega)]
    have := pre.piece.byte i (by omega)
    simp only [List.getElem_append_left hi] at this
    rw [this]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have srcR : ∀ {k : KernelData}, Memory.space k = Memory.space c.mem →
      Readable k (c.src + BitVec.ofNat 64 i) 1 := fun hk => readOfSpace hk (pre.piece.readByte i (by omega))
  have pa : Apart c.mem (c.src + BitVec.ofNat 64 i) 1 p 232 :=
    Apart.within pre.pieceFile plow sep.left.low (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have pl : (c.src + BitVec.ofNat 64 i).toNat + 1 ≤ Memory.userLimit := by omega
  have ne_li : (c.src + BitVec.ofNat 64 e = c.src + BitVec.ofNat 64 i) = False := by
    apply eq_false; intro he
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat plow (show e < c.bs.length + 1 by have := h.elen; omega), ei] at this
    omega
  have ne_il : (c.src + BitVec.ofNat 64 i = c.src + BitVec.ofNat 64 e) = False := by
    apply eq_false; intro he
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat plow (show e < c.bs.length + 1 by have := h.elen; omega), ei] at this
    omega
  have rret : (memLoad c.mem (B + 632#64) 64).toNat < Memory.userLimit := by
    have := pre.ret.2; unfold Call.ret at this; rw [pre.rsp] at this; exact this
  apply Runs.mono
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b9_eval]
    scan_simp [h.r12, fmtB h.fr, fmtR hs, lit_nz _ lit, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b10_eval]
    scan_simp [sw_8_64_8, sw_32_64, sw_8_64_32, lit_ns1 _ lit, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b11_eval]
    scan_simp [sw_8_64_8, sw_32_64, sw_8_64_32, lit_ns2 _ lit, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b12_eval]
    scan_simp [sw_8_64_8, sw_32_64, sw_8_64_32, lit_pct _ lit, lit_pctB _ lit, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.callK shlimS_within (c := ⟨⟨_, memStore m (B + 216#64) 4256737#64⟩, c.src, s⟩) lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b14_eval]
    scan_simp [h.r4, h.r15, fr.wrL, pcLitShlim]
    rfl
  · have hs' : Memory.space (memStore m (B + 216#64) 4256737#64) = Memory.space c.mem := by
      simp only [space_memStore]; exact hs
    refine ⟨⟨rfl, rfl⟩, ?r, ?s, ?l⟩
    all_goals call_norm
    case r => exact ⟨fr.rdL hs' (by decide), by scan_simp [fr.hitL]; decide⟩
    case s => exact (sep.subR 216 8 (by decide) (by decide)).ofSpace hs'
    case l =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals scan_simp [sep.out, sep.outA0, h.live.flags, h.live.rpos, h.live.rend, h.live.wpos, h.live.wbase,
        h.live.read, h.live.buf, h.live.size, h.live.mode, h.live.lock, h.live.cookie, h.live.shend, h.live.shlim,
        h.live.shcnt]
  · intro o1 post1
    obtain ⟨⟨tag1, rsp1, keep1⟩, df1, live1, kept1⟩ := post1
    call_norm at tag1 rsp1 keep1 df1 live1 kept1
    try simp only [h.r15] at live1 kept1
    simp only [SF.shlimTo, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at live1
    obtain ⟨w3, w5, w12, w13, w14, w15, wctl⟩ := keep1
    have hs1 : Memory.space o1.store = Memory.space c.mem := by
      rw [kept1.space]; simp only [space_memStore]; exact hs
    have k1 : KeptBytes m o1.store (vfInner B p) := by
      have f224 : Region m B 224 := by simpa using (fr.sub 0 224 (by decide) (by decide)).ofSpace hs
      refine KeptBytes.absorb ?_ kept1 (fun w hw => ?_)
      · exact Region.keptStore f224 (KeptBytes.refl m _) (by simp) (a := 216#64) _ (by decide)
      · simp only [List.mem_singleton] at hw; subst hw
        exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _, sep.left.low⟩
    have fr1 := h.fr.transfer pre k1
    refine ⟨by rw [tag1]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
      by simp only [Thread.enter_of_func lookupVf, Fn.vfscanf.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
    apply Runs.mono (B' := 160 + Bk)
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b15_eval]
      scan_simp [w12, h.r12, w15, h.r15, fmtB fr1, fmtR hs1, live1.rpos, live1.shend, h.st.rpos, h.st.rend,
        sw_8_64_8, sw_32_64, sw_8_64_32, lit_pct _ lit, lit_pctB _ lit, sep.left.rdL, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b16_eval]
      scan_simp [ne_li, ne_il, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b17_eval]
      scan_simp [w15, h.r15, ofNat_add1, sep.left.wrL, sep.left.outRead pa pl, srcB fr1, srcR,
        Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    show Runs (80 + Bk) _ _
    have f1 : Region o1.store p 232 := sep.left.ofSpace hs1
    have k2 : KeptBytes o1.store (memStore o1.store (p + 8#64) (c.src + BitVec.ofNat 64 (i + 1)))
        (vfInner B p) := Region.keptStore f1 (KeptBytes.refl _ _) (by simp) (a := 8#64) _ (by decide)
    have fr2 := fr1.transfer pre k2
    by_cases heq : ch = c.bs[i]!
    · apply Runs.mono
      apply Runs.stepK lookupVf 20
      · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b18_eval]
        scan_simp [heq, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
        rfl
      apply Runs.stepK lookupVf 20
      · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b52_eval]
        scan_simp [w15, h.r15, sep.left.rdL, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
        rfl
      apply Runs.stepK lookupVf 20
      · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b38_eval]
        scan_simp [ofNat_add1, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
        rfl
      refine hit heq _ _
        { s with shlim := 0#64, shcnt := c.src - s.rpos, shend := s.rend, rpos := c.src + BitVec.ofNat 64 (i + 1) }
        ⟨?r3, ?r4, ?r5, ?r12, ?r15, ?df, ?ctl, fr2, ?live, ?st, hie, h.elen⟩
      case r3 => call_norm; rw [w3, h.r3]; rfl
      case r4 => call_norm; rw [rsp1]
      case r5 => call_norm; rw [w5, h.r5]
      case r12 => call_norm; rw [w12, h.r12, BitVec.add_assoc, ofNat_add1]
      case r15 => call_norm; rw [w15, h.r15]
      case df => call_norm; rw [df1, h.df]
      case ctl =>
        have hc := h.ctl
        simp only [savedControls] at hc wctl ⊢
        try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at wctl ⊢
        rw [wctl]; exact hc
      case live =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals scan_simp [hs1, sep.left.hitL, sep.left.skipL, sep.left.skipA0L, live1.flags, live1.rpos,
          live1.rend, live1.wpos, live1.wbase, live1.read, live1.buf, live1.size, live1.mode, live1.lock,
          live1.cookie, live1.shend, live1.shlim, live1.shcnt]
      case st => exact ⟨rfl, h.st.rend, h.st.cookie, h.st.mode⟩
      all_goals first | decide | omega
    · apply Runs.mono
      apply Runs.stepK lookupVf 20
      · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b18_eval]
        scan_simp [eq_false (zext32_ne heq), eq_false (zext32_ne (Ne.symm heq)), sw_8_64_8, sw_32_64, sw_8_64_32,
          Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
        rfl
      apply Runs.stepK lookupVf 20
      · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b19_eval]
        scan_simp [w15, h.r15, hs1, sep.left.rdL, sep.left.skipL, live1.shlim, Thread.enter_of_func lookupVf,
          Fn.vfscanf.ir]
        rfl
      apply Runs.stepK lookupVf 20
      · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b20_eval]
        scan_simp [w15, h.r15, hs1, sep.left.rdL, sep.left.wrL, sep.left.hitL, Thread.enter_of_func lookupVf,
          Fn.vfscanf.ir]
        rfl
      apply Runs.stepK lookupVf 20
      · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b21_eval]
        scan_simp [zext_msb, sw_8_64_8, sw_32_64, sw_8_64_32, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
        rfl
      refine miss heq _ _ ⟨?r4, ?r5, ?df, ?ctl, ?fr⟩
      case r4 => call_norm; rw [rsp1]
      case r5 => call_norm; rw [w5, h.r5, sw_ofNat]
      case df => call_norm; rw [df1, h.df]
      case ctl =>
        have hc := h.ctl
        simp only [savedControls] at hc wctl ⊢
        try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at wctl ⊢
        rw [wctl]; exact hc
      case fr =>
        refine fr2.transfer pre ?_
        exact Region.keptStore (sep.left.ofSpace (by simp only [space_memStore]; exact hs1))
          (KeptBytes.refl _ _) (by simp) (a := 8#64) _ (by decide)
      all_goals first | decide | omega
    all_goals first | decide | omega
  all_goals first | decide | omega

end ProvableZdr.Llama2c.Musl.Fmt.Scan
