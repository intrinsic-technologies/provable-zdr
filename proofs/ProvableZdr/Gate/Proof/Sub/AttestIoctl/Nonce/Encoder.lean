import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce.Keep
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce.Caller
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Challenge
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Premises

/-! # `NonceAtStart`

`armRow` keeps the nonce buffer `[0x4510c0, 0x4510e0)` from the ATTEST arm's second instruction
`0x401400` to the encoder start `0x402d7e` with no call-stack condition. At its anchor `0x4013fd`
the history identifies the arm's caller (`attest_arm_chain`), so `nonceRow` applies from there back
to `gate_main`'s ATTEST arm `0x400d32` (`nonce_from_arm`). There `AttestArrival` gives the
transcript's challenge in the buffer, and the challenge of a prefix is the history's. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase WriteCensus
open ProvableZdr.Gate.Contracts.Wire

/-- The receive buffer holds the transcript's 32-byte challenge at `gate_main`'s ATTEST arm. -/
def AttestArrival : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400d32 →
    ∃ body : ByteArray, body.size = 32 ∧ challenge (rxAt installed h) = some body ∧
      bytesAt s 0x4510c0 body

/-- `nonceRow` without the call stack, from `0x401400`. -/
def armRow : Row where
  anchors := [Span.at 0x4013fd, Span.at 0x40681e [0x40194a], Span.at 0x40681e [0x401bed],
    Span.at 0x40681e [0x401c08], Span.at 0x40681e [0x402d35]]
  live := [⟨0x401400, 0x401dba, []⟩, ⟨0x402d20, 0x402d7e, []⟩, ⟨0x400140, 0x400157, [0x401453]⟩]
  bytes := [(0x4510c0, 0x4510e0)]
  byHand := [0x402d4b, 0x402d52, 0x402d61, 0x402d70, 0x402d77]

set_option maxRecDepth 65536

theorem arm_closed : armRow.closed = true := by kept_closed armRow

theorem arm_q {a : Nat} (q : armRow.Q a) : 0x4510c0 ≤ a ∧ a < 0x4510e0 := by
  obtain ⟨p, mem, l, u⟩ := q
  simp only [armRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  subst mem
  exact ⟨l, u⟩

theorem arm_q_of {a : Nat} (l : 0x4510c0 ≤ a) (u : a < 0x4510e0) : armRow.Q a :=
  ⟨(0x4510c0, 0x4510e0), by simp [armRow], l, u⟩

theorem arm_hand : ∀ pc ∈ armRow.byHand, OwnStepKeeps armRow pc := by
  intro pc mem
  simp only [armRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact Key.rbx_keeps W4011a0P06.write402d4b (by decide) (by decide) (lo := 0x451040) (by decide)
      (by decide) (fun a q => by have := arm_q q; omega)
  · exact Key.rbx_keeps W4011a0P06.write402d52 (by decide) (by decide) (lo := 0x451048) (by decide)
      (by decide) (fun a q => by have := arm_q q; omega)
  · exact Key.rbx_keeps W4011a0P06.write402d61 (by decide) (by decide) (lo := 0x451050) (by decide)
      (by decide) (fun a q => by have := arm_q q; omega)
  · exact Key.rbx_keeps W4011a0P06.write402d70 (by decide) (by decide) (lo := 0x451058) (by decide)
      (by decide) (fun a q => by have := arm_q q; omega)
  · exact Key.rbx_keeps W4011a0P06.write402d77 (by decide) (by decide) (lo := 0x5510e0) (by decide)
      (by decide) (fun a q => by have := arm_q q; omega)

theorem arm_calls : ∀ p ∈ armRow.live, CallMisses armRow p := by
  intro p mem
  simp only [armRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact
      { pending := fun _ parts call on => by
          obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
          exact (sys_off (by decide +kernel) parts.machine found (Or.inl phase) on).elim
        blocked := fun _ parts task entry wait found phase on =>
          (sys_off (by decide +kernel) parts.machine found (Or.inr (Or.inl ⟨wait, phase⟩)) on).elim
        crypto := fun inv parts call on a q =>
          phase_crypto (by decide) (by decide) inv parts call on a (q_of (arm_q q).1 (arm_q q).2) }
  · exact calls_quiet (by decide +kernel) (by decide +kernel)
  · exact
      { pending := fun inv parts call on => by
          obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
          exact wrapper_disjoint inv parts found (Or.inl phase) (by decide) (by decide) on
        blocked := fun inv parts task entry wait found phase on =>
          parts.stop.pid1_blocked_write_disjoint found phase
            (wrapper_disjoint inv parts found (Or.inr (Or.inl ⟨wait, phase⟩)) (by decide)
              (by decide) on)
        crypto := fun _ _ call on => (crypto_off (by decide +kernel) call on).elim }

/-- **`armRow` holds** at every reachable state. -/
theorem arm_holds {h s w} (inv : Invariant installed h s w) : armRow.Holds h s :=
  Row.holds armRow arm_closed arm_hand arm_calls (fun _ mem => by simp [armRow] at mem) inv

/-- One memcpy leg of `armRow`: the RET's after-state holds the buffer of the CALL's state. -/
theorem arm_leg (retAligned : Receive.Pid1RetAlignedOwn) (liveFrames : Coverage.Pid1LiveFramesOwn)
    (site : AttestMove) (sitePC : site = .save ∨ site = .intoRecord ∨ site = .record ∨ site = .reload)
    {sp : Span} (spMem : sp ∈ armRow.live) (spChain : sp.chain = [])
    (spLo : sp.lo ≤ site.callPC.toNat) (spHi : site.callPC.toNat ≤ sp.hi)
    (args : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = site.callPC →
      s.regValue .rsi = BitVec.ofNat 64 site.source ∧ s.regValue .rdi = BitVec.ofNat 64 site.dest ∧
        s.regValue .rdx = BitVec.ofNat 64 site.count)
    (origin : ∀ j : Fin 32, Key.moveOrigin site (0x4510c0 + j.val) = 0x4510c0 + j.val)
    {n : Nat} (ih : ∀ {h s w}, h.length ≤ n → Invariant installed h s w → Control.selected s →
      (∃ p ∈ armRow.live, onSpan h (ctxOf s) p) → FromArm h s)
    {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i}
    (inv0 : Invariant installed h0 e0.before w0) (sel0 : Control.selected e0.before)
    (pc0 : e0.before.RIP = 0x40681e) (dec : e0.decision = .run i)
    (step : Engine.step P e0.before (.run i) = .next e0.after e0.events)
    (chain : [site.callPC.toNat] <+: callSites h0) (len : h0.length ≤ n) :
    ∃ pre post t c, h0 = pre ++ post ∧ Invariant installed pre t c ∧ Control.selected t ∧
      t.RIP = 0x400d32 ∧ ∀ j < 32, ∀ v, Control.gateByte t (0x4510c0 + j) = some v →
        Control.gateByte e0.after (0x4510c0 + j) = some v := by
  obtain ⟨pre, call, body, c, split, _, invC, selC, callPC, copy⟩ :=
    Key.memcpy_leg_stack retAligned liveFrames site sitePC inv0 sel0 pc0 dec step chain
  obtain ⟨si, di, dx⟩ := args invC selC callPC
  have moved := copy si di dx
  have lenPre : pre.length ≤ n := by
    have := congrArg List.length split
    simp at this
    omega
  obtain ⟨pre', post', t, c', eq', invT, selT, pcT, kept⟩ :=
    ih lenPre invC selC ⟨sp, spMem, by show sp.lo ≤ call.before.RIP.toNat; rw [callPC]; exact spLo,
      by show call.before.RIP.toNat ≤ sp.hi; rw [callPC]; exact spHi,
      by rw [spChain]; exact List.nil_prefix⟩
  refine ⟨pre', post' ++ call :: body, t, c', by rw [split, eq']; simp, invT, selT, pcT, ?_⟩
  intro j hj v read
  have o := origin ⟨j, hj⟩
  exact moved _ v (by rw [o]; omega) (by rw [o]; exact kept j hj v read)

/-- **The nonce buffer from the ATTEST arm, without a call-stack condition.** -/
theorem nonce_from_entry (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (coverage : GateTransferCoverage)
    (machine : Receive.ReachedMachineInv) :
    ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → Control.selected s →
      (∃ p ∈ armRow.live, onSpan h (ctxOf s) p) → FromArm h s := by
  intro n
  induction n with
  | zero =>
    intro h s w len inv sel on
    obtain ⟨h0, e0, w0, rest, i, eq, _⟩ := arm_holds inv (ctxOf s) (here_of sel) on
    subst eq
    simp at len
  | succ n ih =>
    intro h s w len inv sel on
    obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, bytes, stay, _⟩ :=
      arm_holds inv (ctxOf s) (here_of sel) on
    have st := anchor_step inv eq dec
    have len0 : h0.length ≤ n := by
      have := congrArg List.length eq
      simp at this
      omega
    have keep : ∀ j < 32, ∀ v, Control.gateByte e0.after (0x4510c0 + j) = some v →
        Control.gateByte s (0x4510c0 + j) = some v := by
      intro j hj v read
      rw [bytes _ (arm_q_of (by omega) (by omega))]
      exact read
    have shift : ∀ {pre post t c}, h0 = pre ++ post → Invariant installed pre t c →
        Control.selected t → t.RIP = 0x400d32 →
        (∀ j < 32, ∀ v, Control.gateByte t (0x4510c0 + j) = some v →
          Control.gateByte e0.after (0x4510c0 + j) = some v) → FromArm h s :=
      fun {pre post t c} eq' invT selT pcT kept =>
        ⟨pre, post ++ e0 :: rest, t, c, by rw [eq, eq']; simp, invT, selT, pcT,
          fun j hj v read => keep j hj v (kept j hj v read)⟩
    rcases anch with ⟨_, p, pmem, lo, hi, chain⟩ | ⟨p, pmem, _⟩
    · simp only [armRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
      rcases pmem with rfl | rfl | rfl | rfl | rfl
      · have ip : e0.before.RIP = 0x4013fd := pc_of_at rfl rfl lo hi
        have eff := effectAt Census.F4011a0P00.row4013fd inv0 sel0 st ip
        have selA : Control.selected e0.after :=
          Receive.selected_of_tables sel0 (CryptoBridge.kernelTables_of_effect eff)
        have pcA : e0.after.RIP = 0x401400 := eff.rip.trans rfl
        obtain ⟨wA, invA⟩ := after_inv inv eq
        have chainA := attest_arm_chain coverage machine invA selA pcA
        obtain ⟨pre, post, t, c, eq', invT, selT, pcT, kept⟩ :=
          nonce_from_arm retAligned liveFrames _ (Nat.le_refl _) invA selA
            ⟨⟨0x4013fd, 0x401dba, ch⟩, by simp [nonceRow],
              by show 0x4013fd ≤ e0.after.RIP.toNat; rw [pcA]; decide,
              by show e0.after.RIP.toNat ≤ 0x401dba; rw [pcA]; decide, chainA⟩
        exact ⟨pre, post ++ rest, t, c,
          by rw [eq, show h0 ++ e0 :: rest = (h0 ++ [e0]) ++ rest by simp, eq']; simp, invT, selT, pcT,
          fun j hj v read => keep j hj v (kept j hj v read)⟩
      all_goals
        have ip : e0.before.RIP = 0x40681e := pc_of_at rfl rfl lo hi
      · obtain ⟨pre, post, t, c, eq', invT, selT, pcT, kept⟩ :=
          arm_leg retAligned liveFrames .save (.inl rfl) (sp := ⟨0x401400, 0x401dba, []⟩)
            (by simp [armRow]) rfl (by decide) (by decide)
            (fun inv sel pc => Key.save_args inv sel pc) save_origin (n := n) ih inv0 sel0 ip dec st
            chain len0
        exact shift eq' invT selT pcT kept
      · obtain ⟨pre, post, t, c, eq', invT, selT, pcT, kept⟩ :=
          arm_leg retAligned liveFrames .intoRecord (.inr (.inl rfl))
            (sp := ⟨0x401400, 0x401dba, []⟩) (by simp [armRow]) rfl (by decide) (by decide)
            (fun inv sel pc => Key.intoRecord_args Key.r12AtCopies inv sel pc) intoRecord_origin
            (n := n) ih inv0 sel0 ip dec st chain len0
        exact shift eq' invT selT pcT kept
      · obtain ⟨pre, post, t, c, eq', invT, selT, pcT, kept⟩ :=
          arm_leg retAligned liveFrames .record (.inr (.inr (.inl rfl)))
            (sp := ⟨0x401400, 0x401dba, []⟩) (by simp [armRow]) rfl (by decide) (by decide)
            (fun inv sel pc => Key.record_args inv sel pc) record_origin
            (n := n) ih inv0 sel0 ip dec st chain len0
        exact shift eq' invT selT pcT kept
      · obtain ⟨pre, post, t, c, eq', invT, selT, pcT, kept⟩ :=
          arm_leg retAligned liveFrames .reload (.inr (.inr (.inr rfl)))
            (sp := ⟨0x402d20, 0x402d7e, []⟩) (by simp [armRow]) rfl (by decide) (by decide)
            (fun inv sel pc => Key.reload_args inv sel pc) reload_origin'
            (n := n) ih inv0 sel0 ip dec st chain len0
        exact shift eq' invT selT pcT kept
    · simp [armRow] at pmem

/-- **`NonceAtStart`** from the challenge at the ATTEST arm. -/
theorem nonceAtStart (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (coverage : GateTransferCoverage)
    (machine : Receive.ReachedMachineInv) (arrival : AttestArrival) : NonceAtStart := by
  intro h s w inv sel pc
  obtain ⟨pre, post, t, c, eq, invT, selT, pcT, kept⟩ :=
    nonce_from_entry retAligned liveFrames coverage machine _ (Nat.le_refl _) inv sel
      ⟨⟨0x402d20, 0x402d7e, []⟩, by simp [armRow],
        by show 0x402d20 ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ 0x402d7e; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨body, size, got, here⟩ := arrival invT selT pcT
  refine ⟨body, by rw [eq]; exact challenge_of_prefix got, ?_⟩
  intro j
  have b := ProvableZdr.Gate.Contracts.Wire.gateByte_of_bytesAt here j
  exact kept j.val (by have := j.isLt; omega) _ b

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce
