import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce.Calls
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce.Leg
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedRecord
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Record

/-! # The nonce buffer from the ATTEST arm to the encoder

`nonce_from_arm`: at a selected live position of `nonceRow`, the buffer's bytes are those of an
earlier state at `0x400d32`. By induction on the history length: the row's last anchor is the
`jne` at `0x400d2c` (it fell through: its target `0x40105c` is off the row), or a memcpy RET under
one of the four copy CALLs, whose leg (`memcpy_leg_stack`) moves no buffer byte and whose CALL is
an earlier live position. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase WriteCensus
open ProvableZdr.Gate.Contracts.Wire

/-- The conclusion: the buffer's bytes at `s` are those of a state `t` at `0x400d32` after a
prefix of `h`. -/
def FromArm (h : List Edge) (s : KernelState) : Prop :=
  ∃ pre post t c, h = pre ++ post ∧ Invariant installed pre t c ∧ Control.selected t ∧
    t.RIP = 0x400d32 ∧ ∀ j < 32, ∀ v, Control.gateByte t (0x4510c0 + j) = some v →
      Control.gateByte s (0x4510c0 + j) = some v

theorem q_of {a : Nat} (l : 0x4510c0 ≤ a) (u : a < 0x4510e0) : nonceRow.Q a :=
  ⟨(0x4510c0, 0x4510e0), by simp [nonceRow], l, u⟩

/-- One memcpy leg: the RET's after-state holds the buffer of the CALL's state. -/
theorem leg_case (retAligned : Receive.Pid1RetAlignedOwn) (liveFrames : Coverage.Pid1LiveFramesOwn)
    (site : AttestMove) (sitePC : site = .save ∨ site = .intoRecord ∨ site = .record ∨ site = .reload)
    {sp : Span} (spMem : sp ∈ nonceRow.live) (spChain : sp.chain = ch)
    (spLo : sp.lo ≤ site.callPC.toNat) (spHi : site.callPC.toNat ≤ sp.hi)
    (args : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = site.callPC →
      s.regValue .rsi = BitVec.ofNat 64 site.source ∧ s.regValue .rdi = BitVec.ofNat 64 site.dest ∧
        s.regValue .rdx = BitVec.ofNat 64 site.count)
    (origin : ∀ j : Fin 32, Key.moveOrigin site (0x4510c0 + j.val) = 0x4510c0 + j.val)
    {n : Nat} (ih : ∀ {h s w}, h.length ≤ n → Invariant installed h s w → Control.selected s →
      (∃ p ∈ nonceRow.live, onSpan h (ctxOf s) p) → FromArm h s)
    {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i}
    (inv0 : Invariant installed h0 e0.before w0) (sel0 : Control.selected e0.before)
    (pc0 : e0.before.RIP = 0x40681e) (dec : e0.decision = .run i)
    (step : Engine.step P e0.before (.run i) = .next e0.after e0.events)
    (chain : (site.callPC.toNat :: ch) <+: callSites h0) (len : h0.length ≤ n) :
    ∃ pre post t c, h0 = pre ++ post ∧ Invariant installed pre t c ∧ Control.selected t ∧
      t.RIP = 0x400d32 ∧ ∀ j < 32, ∀ v, Control.gateByte t (0x4510c0 + j) = some v →
        Control.gateByte e0.after (0x4510c0 + j) = some v := by
  obtain ⟨pre, call, body, c, split, sites, invC, selC, callPC, copy⟩ :=
    Key.memcpy_leg_stack retAligned liveFrames site sitePC inv0 sel0 pc0 dec step
      (List.IsPrefix.trans ⟨ch, rfl⟩ chain)
  obtain ⟨si, di, dx⟩ := args invC selC callPC
  have moved := copy si di dx
  have below : ch <+: callSites pre := by
    rw [sites, callPC] at chain
    exact (List.prefix_cons_inj _).mp chain
  have lenPre : pre.length ≤ n := by
    have := congrArg List.length split
    simp at this
    omega
  obtain ⟨pre', post', t, c', eq', invT, selT, pcT, kept⟩ :=
    ih lenPre invC selC ⟨sp, spMem, by show sp.lo ≤ call.before.RIP.toNat; rw [callPC]; exact spLo,
      by show call.before.RIP.toNat ≤ sp.hi; rw [callPC]; exact spHi, by rw [spChain]; exact below⟩
  refine ⟨pre', post' ++ call :: body, t, c', by rw [split, eq']; simp, invT, selT, pcT, ?_⟩
  intro j hj v read
  have o := origin ⟨j, hj⟩
  exact moved _ v (by rw [o]; omega) (by rw [o]; exact kept j hj v read)

/-- The `jne` at `0x400d2c` fell through when PID 1 is on the row after it. -/
theorem jne_falls {h s w} (inv : Invariant installed h s w)
    (on : ∃ p ∈ nonceRow.live, onSpan h (ctxOf s) p) {h0 e0 rest i w0}
    (eq : h = h0 ++ e0 :: rest) (dec : e0.decision = .run i)
    (inv0 : Invariant installed h0 e0.before w0) (sel0 : Control.selected e0.before)
    (ip : e0.before.RIP = 0x400d2c)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ nonceRow.live ++ nonceRow.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    Control.selected e0.after ∧ e0.after.RIP = 0x400d32 := by
  obtain ⟨_, ext, _, rip⟩ := Receive.jumpForm_step_exact (.jcc32 5 0x32a)
    inv0.endpoint.refined.machine sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    (by rw [ip]; decide +kernel) (anchor_step inv eq dec)
  have selA := Key.selected_ext ext sel0
  refine ⟨selA, ?_⟩
  cases c : condHolds 5 (StatusFlags.ofRFLAGS e0.before.RFLAGS)
  · simp only [c, Bool.false_eq_true, ite_false, ip] at rip
    rw [rip]; rfl
  · simp only [c, ite_true, ip] at rip
    have tk : e0.after.RIP.toNat = 0x40105c := by rw [rip]; decide
    obtain ⟨p, mem, plo, phi⟩ := Key.after_on inv on eq stay selA (by rw [tk]; decide +kernel)
    rw [tk] at plo phi
    simp only [nonceRow, ch, Span.at, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp at plo phi; all_goals omega)

theorem save_origin : ∀ j : Fin 32, Key.moveOrigin .save (0x4510c0 + j.val) = 0x4510c0 + j.val := by
  decide +kernel
theorem intoRecord_origin :
    ∀ j : Fin 32, Key.moveOrigin .intoRecord (0x4510c0 + j.val) = 0x4510c0 + j.val := by
  decide +kernel
theorem record_origin :
    ∀ j : Fin 32, Key.moveOrigin .record (0x4510c0 + j.val) = 0x4510c0 + j.val := by
  decide +kernel
theorem reload_origin' :
    ∀ j : Fin 32, Key.moveOrigin .reload (0x4510c0 + j.val) = 0x4510c0 + j.val := by
  decide +kernel

/-- **The nonce buffer from the ATTEST arm.** -/
theorem nonce_from_arm (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) :
    ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → Control.selected s →
      (∃ p ∈ nonceRow.live, onSpan h (ctxOf s) p) → FromArm h s := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv sel on
    obtain ⟨h0, e0, w0, rest, i, eq, _⟩ := nonce_holds inv (ctxOf s) (here_of sel) on
    subst eq
    simp at len
  | succ n ih =>
    intro h s w len inv sel on
    obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, bytes, stay, _⟩ :=
      nonce_holds inv (ctxOf s) (here_of sel) on
    have st := anchor_step inv eq dec
    have len0 : h0.length ≤ n := by
      have := congrArg List.length eq
      simp at this
      omega
    have keep : ∀ j < 32, ∀ v, Control.gateByte e0.after (0x4510c0 + j) = some v →
        Control.gateByte s (0x4510c0 + j) = some v := by
      intro j hj v read
      rw [bytes _ (q_of (by omega) (by omega))]
      exact read
    rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
    · simp only [nonceRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
      rcases pmem with rfl | rfl | rfl | rfl | rfl
      · have ip : e0.before.RIP = 0x400d2c := pc_of_at rfl rfl lo hi
        obtain ⟨selA, pcA⟩ := jne_falls inv on eq dec inv0 sel0 ip stay
        obtain ⟨wA, invA⟩ := after_inv inv eq
        exact ⟨h0 ++ [e0], rest, e0.after, wA, by rw [eq]; simp, invA, selA, pcA, keep⟩
      all_goals
        have ip : e0.before.RIP = 0x40681e := pc_of_at rfl rfl lo hi
      · obtain ⟨pre, post, t, c, eq', invT, selT, pcT, kept⟩ :=
          leg_case retAligned liveFrames .save (.inl rfl) (sp := ⟨0x4013fd, 0x401dba, ch⟩)
            (by simp [nonceRow]) rfl (by decide) (by decide)
            (fun inv sel pc => Key.save_args inv sel pc) save_origin (n := n) ih inv0 sel0 ip dec st
            chain len0
        exact ⟨pre, post ++ e0 :: rest, t, c, by rw [eq, eq']; simp, invT, selT, pcT,
          fun j hj v read => keep j hj v (kept j hj v read)⟩
      · obtain ⟨pre, post, t, c, eq', invT, selT, pcT, kept⟩ :=
          leg_case retAligned liveFrames .intoRecord (.inr (.inl rfl))
            (sp := ⟨0x4013fd, 0x401dba, ch⟩) (by simp [nonceRow]) rfl (by decide) (by decide)
            (fun inv sel pc => Key.intoRecord_args Key.r12AtCopies inv sel pc) intoRecord_origin
            (n := n) ih inv0 sel0 ip dec st chain len0
        exact ⟨pre, post ++ e0 :: rest, t, c, by rw [eq, eq']; simp, invT, selT, pcT,
          fun j hj v read => keep j hj v (kept j hj v read)⟩
      · obtain ⟨pre, post, t, c, eq', invT, selT, pcT, kept⟩ :=
          leg_case retAligned liveFrames .record (.inr (.inr (.inl rfl)))
            (sp := ⟨0x4013fd, 0x401dba, ch⟩) (by simp [nonceRow]) rfl (by decide) (by decide)
            (fun inv sel pc => Key.record_args inv sel pc) record_origin
            (n := n) ih inv0 sel0 ip dec st chain len0
        exact ⟨pre, post ++ e0 :: rest, t, c, by rw [eq, eq']; simp, invT, selT, pcT,
          fun j hj v read => keep j hj v (kept j hj v read)⟩
      · obtain ⟨pre, post, t, c, eq', invT, selT, pcT, kept⟩ :=
          leg_case retAligned liveFrames .reload (.inr (.inr (.inr rfl)))
            (sp := ⟨0x402d20, 0x402d7e, ch⟩) (by simp [nonceRow]) rfl (by decide) (by decide)
            (fun inv sel pc => Key.reload_args inv sel pc) reload_origin'
            (n := n) ih inv0 sel0 ip dec st chain len0
        exact ⟨pre, post ++ e0 :: rest, t, c, by rw [eq, eq']; simp, invT, selT, pcT,
          fun j hj v read => keep j hj v (kept j hj v read)⟩
    · simp [nonceRow] at pmem

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
