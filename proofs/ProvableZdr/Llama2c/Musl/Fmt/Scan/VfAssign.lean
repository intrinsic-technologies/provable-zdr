import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfJumpX
import ProvableZdr.Llama2c.Img.Evals440
import ProvableZdr.Llama2c.Img.Evals461
import ProvableZdr.Llama2c.Img.Evals464

/-! The base-16 integer call, the `hh` size dispatch, and assignment. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

abbrev scannedByte (c : VfCall) : BitVec 8 := (BitVec.ofNat 64 (16 * hexValue c.bs[3]! + hexValue c.bs[4]!)).setWidth 8

private theorem intRet : place_vfscanf.pc Fn.vfscanf.code 734 = 0x40ff49#64 := by decide +kernel
/-- A FILE load past the one-byte assignment to a disjoint destination. -/
private theorem afterDst {c : VfCall} {B p : BitVec 64} {m : KernelData} (pre : VfPre c B p)
    (hs : Memory.space m = Memory.space c.mem) {a : BitVec 64} {w : Nat} (x : BitVec 8)
    (ha : a.toNat + w/8 ≤ 232 ∧ 0 < w/8) :
    memLoad (memStore m c.dst x) (p+a) w = memLoad m (p+a) w := by
  have ap := (pre.sep.left.apartOut pre.dstFile a.toNat (w/8) ha.1 ha.2).symm
  rw [ofNat_toNat64] at ap
  exact memLoad_memStore_apart_kernel m x (pre.sep.left.rdL hs ha).1 (Apart.of_space' hs ap)

private theorem afterDst0 {c : VfCall} {B p : BitVec 64} {m : KernelData} (pre : VfPre c B p)
    (hs : Memory.space m = Memory.space c.mem) (x : BitVec 8) :
    memLoad (memStore m c.dst x) p 32 = memLoad m p 32 := by
  simpa using afterDst pre hs (a := 0#64) (w := 32) x (by decide)

set_option maxHeartbeats 4000000 in
theorem vfAssign {c : VfCall} {B p : BitVec 64} {s : SF} {v : Regs} {m : KernelData}
    {Bk : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (pre : VfPre c B p) (h : VfWidth c B p (memLoad c.mem c.dst 8) s v m)
    (end5 : s.shend = c.src + 5#64) (lim : s.shlim = 2#64) (cnt : s.shcnt = 18446744073709551613#64)
    (len : c.bs.length = 6) (hi : isHex c.bs[3]! = true) (lo : isHex c.bs[4]! = true)
    (k : ∀ v' m' s', VfAt c B p 9 5 6 1 24#32 (scannedByte c) s' v' m' → Runs Bk (vfHead v' m') Q) :
    Runs (1800 + Bk) ⟨"vfscanf", 245, 0, ⟨v, Fn.vfscanf.b245 place_vfscanf, m⟩, []⟩ Q := by
  have fr := pre.frame
  have sep := pre.sep
  have hs := h.fr.space
  have fp := h.fr.storeIn pre 216 0x40ff49#64 (Or.inl (by decide)) (by decide)
  have hsP := fp.space
  have piece := pre.piece.kept fp.kept (fun w hw => by
    have pl := pre.piece.low
    have al := pre.apReg.low
    simp only [VfCall.foot, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact Apart.within pre.pieceFrame pl pre.low (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by dsimp only; omega)
    · exact pre.pieceFile
    · exact Apart.within pre.pieceAp pl al (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by dsimp only; omega)
    · exact pre.pieceDst)
  have tbl : (4278436#64 : BitVec 64).toNat + 477 ≤ Memory.userLimit := by decide
  apply Runs.mono
  apply Runs.callK intscan_within
    (c := ⟨⟨_, memStore m (B + 216#64) 0x40ff49#64⟩, c.src, c.bs, s, 6⟩) lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b245_eval]
    scan_simp [h.r4, h.r15, fr.wrL, intRet]
    rfl
  · refine ⟨⟨rfl, rfl⟩, ?ret, ?df, ?sep, ?live, ?ck, ?pos, piece, ?pf, ?pF, fp.table pre, ?tf, ?tF,
      ?base, ?pok, ?max, ?len, hi, lo, h.st.rpos, end5, lim, cnt⟩
    all_goals call_norm
    case ret => exact ⟨fr.rdL hsP (by decide), by scan_simp [fr.hitL]; decide⟩
    case df => rw [h.df]; exact pre.df
    case sep => exact (sep.subR0 224 (by decide) (by decide)).ofSpace hsP
    case live =>
      constructor <;> scan_simp [sep.out, sep.outA0, h.live.flags, h.live.rpos, h.live.rend, h.live.wpos,
        h.live.wbase, h.live.read, h.live.buf, h.live.size, h.live.mode, h.live.lock, h.live.cookie,
        h.live.shend, h.live.shlim, h.live.shcnt]
    case ck => exact h.st.cookie
    case pf => exact Apart.of_space' hsP (Apart.within pre.pieceFrame pre.piece.low pre.low (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) (by omega))
    case pF => exact Apart.of_space' hsP pre.pieceFile
    case tf => exact Apart.of_space' hsP (Apart.within pre.tabFrame tbl pre.low (by decide) (by decide)
      (Nat.le_refl _) (by omega))
    case tF => exact Apart.of_space' hsP (Apart.within pre.tabFile tbl sep.left.low (by decide) (by decide)
      (Nat.le_refl _) (Nat.le_refl _))
    all_goals first | rfl | omega
  · intro o post
    obtain ⟨⟨tag, rsp, keep⟩, df, ax, live, kept⟩ := post
    call_norm at tag rsp keep df ax live kept
    obtain ⟨w3, w5, _, _, w14, w15, ctl⟩ := keep
    have fr1 := fp.transfer pre (kept.widen (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨(B,224), by simp [vfInner], Nat.le_refl _, by dsimp only; omega, by have := pre.low; dsimp only; omega⟩
      · exact ⟨(p,232), by simp [vfInner], Nat.le_refl _, Nat.le_refl _, sep.left.low⟩))
    have hs1 := fr1.space
    have tab := fr1.table pre
    have load (a : BitVec 64) (w : Nat) (ha : a.toNat + w/8 ≤ 640 ∧ 0 < w/8 ∧ 216 ≤ a.toNat) :
        memLoad o.store (B+a) w = memLoad (memStore m (B+216#64) 0x40ff49#64) (B+a) w := by
      refine kept.loadFrame (sep.ofSpace hsP) ⟨ha.1, ha.2.1⟩ (fun x hx => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr ⟨0, (by simp), (by change 0 + 216 ≤ 640; decide), Or.inr (by simpa using ha.2.2)⟩
      · exact Or.inl rfl
    have loc : VfLocals c B o.store := by
      constructor <;> rw [load _ _ (by decide)] <;> scan_simp [fr.skipL, h.locals.dst, h.locals.conv, h.locals.size]
    have five : c.src + (5#64 - c.src) = 5#64 := by bv_omega
    have counted : (addSpec 5#64 18446744073709551613#64).2.ZF = false := by decide
    have nz : (c.dst = 0#64) = False := by
      apply eq_false; intro e; have := pre.dst0; rw [e] at this; exact absurd this (by decide)
    have dstW := writeOfSpace hs1 pre.dstW
    refine ⟨by rw [tag]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
      by simp only [Thread.enter_of_func lookupVf, Fn.vfscanf.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
    apply Runs.mono (B' := 220 + Bk)
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b246_eval]
      scan_simp [w15, h.r15, sep.left.rdL, live.rpos, live.buf, live.shcnt, five, counted,
        Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b247_eval]
      scan_simp [rsp, fr.rdL, loc.conv, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b280_eval]
      scan_simp [rsp, fr.rdL, loc.dst, nz, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b281_eval]
      scan_simp [rsp, fr.rdL, loc.size, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, vfHHEval _ _ (by rfl) tab]
      simp only [Edge.eval, Thread.transfer_jump_local, Thread.enter_of_func lookupVf, Fn.vfscanf.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b251_eval]
      call_norm
      scan_simp [w15, h.r15, rsp, fr.rdL, loc.dst, ax, dstW, sep.left.rdL,
        Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b250_eval]
      call_norm
      scan_simp [w5, h.r5, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b38_eval]
      call_norm
      scan_simp [w14, h.r14, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    let s' : SF := { s with
      rpos := c.src + 5#64, shend := c.src + 5#64,
      shlim := 18446744073709551615#64, shcnt := 18446744073709551613#64 }
    refine k _ _ s' ⟨?r3, ?r4, ?r5, ?r12, ?r15, ?df, ?ctl, ?fr, ?live, ?st, by decide, by omega⟩
    case r3 => call_norm; rw [w3, h.r3]; rfl
    case r4 => call_norm; rw [rsp]
    case r5 => call_norm
    case r12 => call_norm
    case r15 => call_norm; rw [w15, h.r15]
    case df => call_norm; rw [df, h.df]
    case ctl =>
      simp only [savedControls] at ctl ⊢
      call_norm
      dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at ctl
      rw [ctl]; exact h.ctl
    case fr =>
      exact fr1.storeDst pre _
    case live =>
      dsimp only [s']
      constructor <;> scan_simp [afterDst pre hs1, afterDst0 pre hs1, live.flags, live.rpos, live.rend,
        live.wpos, live.wbase, live.read, live.buf, live.size, live.mode, live.lock, live.cookie,
        live.shend, live.shlim, live.shcnt]
    case st => exact ⟨rfl, h.st.rend, h.st.cookie, h.st.mode⟩
    all_goals first | decide | omega
  · decide
  · change 20 + (9 * min (c.bs.length - 6) 257 + 1500 + 1) + (220 + Bk) ≤ 1800 + Bk
    rw [len]
    exact (show ∀ k : Nat, 20 + 1501 + (220 + k) ≤ 1800 + k by intro k; omega) Bk

end ProvableZdr.Llama2c.Musl.Fmt.Scan
