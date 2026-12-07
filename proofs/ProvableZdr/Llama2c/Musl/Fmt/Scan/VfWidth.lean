import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfDirState
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Shlim
import ProvableZdr.Llama2c.Img.Evals446
import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfJumpX

/-! The width check, one-byte lookahead and conversion-table jump of vfscanf. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

private theorem widthRet : place_vfscanf.pc Fn.vfscanf.code 304 = 0x40f809#64 := by decide +kernel
private theorem widthShlim {s : SF} {src : BitVec 64} (st : s.At src 3 6) :
    s.shlimTo src 2#64 = { s with shlim := 2#64, shend := src + 5#64, shcnt := 18446744073709551613#64 } := by
  have sub : (src + 6#64) - (src + 3#64) = 3#64 := by bv_omega
  have cnt : src - (src + 3#64) = 18446744073709551613#64 := by bv_omega
  simp only [SF.shlimTo, st.rpos, st.rend, sub, cnt]
  congr 1
  exact (show src + 3#64 + 2#64 = src + 5#64 by bv_omega)

set_option maxHeartbeats 4000000 in
theorem vfWidth {c : VfCall} {B p : BitVec 64} {s : SF} {v : Regs} {m : KernelData}
    {Bk : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (pre : VfPre c B p) (h : VfWidth c B p (memLoad c.mem c.dst 8) s v m)
    (k : ∀ v' m' s', VfWidth c B p (memLoad c.mem c.dst 8) s' v' m' →
      s'.shend = c.src + 5#64 → s'.shlim = 2#64 → s'.shcnt = 18446744073709551613#64 →
      Runs Bk ⟨"vfscanf", 245, 0, ⟨v', Fn.vfscanf.b245 place_vfscanf, m'⟩, []⟩ Q) :
    Runs (240 + Bk) ⟨"vfscanf", 103, 0, ⟨v, Fn.vfscanf.b103 place_vfscanf, m⟩, []⟩ Q := by
  have fr := pre.frame
  have sep := pre.sep
  have hs := h.fr.space
  have sx : BitVec.signExtend 64 2#32 = 2#64 := by decide
  have frPush := ((h.fr.storeIn pre 264 2#64 (Or.inr (Or.inr ⟨by decide, by decide⟩)) (by decide)).storeIn
    pre 216 0x40f809#64 (Or.inl (by decide)) (by decide))
  have hsP := frPush.space
  apply Runs.mono
  apply Runs.callK shlimS_within
    (c := ⟨⟨_, memStore (memStore m (B + 264#64) 2#64) (B + 216#64) 0x40f809#64⟩, c.src, s⟩) lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b103_eval]
    scan_simp [h.r12, h.r15, h.r4, sx, widthRet, fr.wrL]
    rfl
  · refine ⟨⟨rfl, rfl⟩, ?r, ?sep, ?live⟩
    all_goals call_norm
    case r => exact ⟨fr.rdL hsP (by decide), by scan_simp [fr.hitL]; decide⟩
    case sep => exact (sep.subR 216 8 (by decide) (by decide)).ofSpace hsP
    case live =>
      constructor <;> scan_simp [sep.out, sep.outA0, h.live.flags, h.live.rpos, h.live.rend,
        h.live.wpos, h.live.wbase, h.live.read, h.live.buf, h.live.size, h.live.mode, h.live.lock,
        h.live.cookie, h.live.shend, h.live.shlim, h.live.shcnt]
  · intro o post
    obtain ⟨⟨tag, rsp, keep⟩, df, live, kept⟩ := post
    call_norm at tag rsp keep df live kept
    rw [widthShlim h.st] at live
    obtain ⟨w3, w5, w12, w13, w14, w15, ctl⟩ := keep
    have fr1 := frPush.transfer pre (kept.widen (fun x hx => by
      rw [List.mem_singleton] at hx; subst x
      exact ⟨(p, 232), by simp [vfInner], Nat.le_refl _, Nat.le_refl _, sep.left.low⟩))
    have hs1 := fr1.space
    have sf := sep.ofSpace hsP
    have loc : VfLocals c B o.store := by
      constructor <;> scan_simp [kept.loadL sf.right sf.apart, fr.skipL, h.locals.dst, h.locals.conv, h.locals.size]
    have rp : s.rpos = c.src + 3#64 := h.st.rpos
    have ne35 : (c.src + 3#64 = c.src + 5#64) = False := by apply eq_false; bv_omega
    let s' := { s with rpos := c.src + 3#64, shlim := 2#64, shend := c.src + 5#64, shcnt := 18446744073709551613#64 }
    let m' := memStore (memStore o.store (p + 8#64) (c.src + 4#64)) (p + 8#64) (c.src + 3#64)
    have fr2 : VfFrame c B p 24#32 (memLoad c.mem c.dst 8) m' := by
      apply fr1.transfer pre
      dsimp only [m']
      kept_chain (sep.left.ofSpace hs1)
    have tab := fr2.table pre
    refine ⟨by rw [tag]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
      by simp only [Thread.enter_of_func lookupVf, Fn.vfscanf.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
    apply Runs.mono (B' := 200 + Bk)
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b104_eval]
      scan_simp [w15, h.r15, sep.left.rdL, live.rpos, live.shend, rp, ne35,
        Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b105_eval]
      scan_simp [w15, h.r15, sep.left.wrL, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b106_eval]
      scan_simp [w15, h.r15, sep.left.rdL, sep.left.skipL, live.shlim, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b107_eval]
      scan_simp [w15, h.r15, sep.left.rdL, sep.left.wrL, sep.left.hitL, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    apply Runs.stepK lookupVf 20
    · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b108_eval]
      scan_simp [rsp, fr.rdL, sep.symm.out, loc.conv, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
      rfl
    refine vfJumpX (s := s') ?_ tab (by rfl) (fun v' h' => k v' _ s' h' rfl rfl rfl)
    refine ⟨?r3, ?r4, ?r5, ?r12, ?r14, ?r15, ?df, ?ctl, fr2, ?live, ?st, ?locals⟩
    case r3 => call_norm; rw [w3, h.r3]; rfl
    case r4 => call_norm; rw [rsp]
    case r5 => call_norm; rw [w5, h.r5]
    case r12 => call_norm; rw [w12, h.r12]
    case r14 => call_norm; rw [w14, h.r14]
    case r15 => call_norm; rw [w15, h.r15]
    case df => call_norm; rw [df, h.df]
    case ctl =>
      simp only [savedControls] at ctl ⊢
      call_norm
      dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at ctl
      rw [ctl]; exact h.ctl
    case live =>
      dsimp only [s', m']
      constructor <;> scan_simp [sep.left.skipL, sep.left.skipA0L, sep.left.hitL,
        live.flags, live.rend, live.wpos, live.wbase, live.read, live.buf, live.size, live.mode, live.lock,
        live.cookie, live.shend, live.shlim, live.shcnt]
    case st => exact ⟨rfl, h.st.rend, h.st.cookie, h.st.mode⟩
    case locals =>
      constructor <;> scan_simp [sep.symm.out, loc.dst, loc.conv, loc.size]
    all_goals first | decide | omega
  all_goals first | decide | omega

end ProvableZdr.Llama2c.Musl.Fmt.Scan
