import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Save
import ProvableZdr.Gate.Proof.Sub.Kept.InCall
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes
import ProvableZdr.Gate.Proof.ReceiveArgs
import ProvableZdr.Gate.Contracts.Wire.AttestPayloadSize

/-! # The save source at the save CALL is the public key

At the save CALL `0x40194a` the 65 bytes at `0x447bb8` are the public key the P-256 call at
`0x40191a` returned:
* `pubKeyRow` keeps `[0x447bb8, 0x447bf9)` from PID 1's step back from that call (a `returns`
  anchor) through the status checks `0x40191f..0x401938` to the save CALL;
* the step back is the call's first return: inside the call PID 1 is at no release PC
  (`liveCrypto_window`), and the step lands at `0x40191f` with the CALL's `%rsp`
  (`liveCrypto_step_core`); `attest_public_result` reads the result there;
* `public_regs`: at the CALL `rcx = 0x447bb0`, `rdi = 0x447aa0` (`pubRcxRow`, `pubRdiRow` up to
  `0x401913`, then that instruction's step), so the key is at `0x447bb0 + 8`;
* `public_seen`: `attest_public_argument` with `rdi` from `public_regs` instead of the setup
  history. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase
open ProvableZdr.Gate.Contracts.Wire

/-- A copy of `Sub.Kept.inv_after_split` (private in `R14Steps.lean`). -/
theorem inv_after {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ c, Invariant installed (front ++ [e]) e.after c := by
  obtain ⟨_, path⟩ := last_segment (e := e) (split ▸ inv.reached)
  cases back with
  | nil =>
    cases path
    exact ⟨w, by simpa [split] using inv⟩
  | cons nxt rest =>
    have eqAfter : e.after = nxt.before := by cases path; rfl
    have hsplit : h = (front ++ [e]) ++ nxt :: rest := by simp [split]
    obtain ⟨v, arch⟩ := inv.prefix (front ++ [e]).length nxt (by simp [hsplit])
    have takeEq : h.take (front ++ [e]).length = front ++ [e] := by rw [hsplit, List.take_left]
    rw [eqAfter]
    exact ⟨v, takeEq ▸ arch⟩

/-! ### `rcx` and `rdi` at the public-key CALL -/

/-- `mov r9,0x301000` at `0x401913` keeps `rcx` and `rdi`. -/
theorem mov401913 : SlotLoops.OwnStep 0x401913 fun t u =>
    u.regValue .rcx = t.regValue .rcx ∧ u.regValue .rdi = t.regValue .rdi := by
  refine ⟨fun {g t w' i u es} inv sel ip st => ?_⟩
  have at_ : t.RIP = 0x401913 := BitVec.eq_of_toNat_eq (by rw [ip]; rfl)
  obtain ⟨effect, _, _⟩ := Census.F4011a0P01.row401913.step inv.endpoint.refined.machine sel at_ st
  exact ⟨Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect effect),
    effect.agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl,
    effect.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl⟩

def pubRcxRow : Row where
  anchors := [Span.at 0x40190b]
  live := [⟨0x401913, 0x401913, []⟩]
  regs := [.rcx]

def pubRdiRow : Row where
  anchors := [Span.at 0x4018fb]
  live := [⟨0x401903, 0x401913, []⟩]
  regs := [.rdi]

def pubKeyRow : Row where
  anchors := []
  live := [⟨0x40191f, 0x40194a, []⟩]
  returns := [Span.at 0x40191a]
  bytes := [(0x447bb8, 0x447bf9)]

set_option maxRecDepth 65536

theorem pubRcx_closed : pubRcxRow.closed = true :=
  closed_one rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
theorem pubRdi_closed : pubRdiRow.closed = true :=
  closed_one rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
theorem pubKey_closed : pubKeyRow.closed = true := by kept_closed pubKeyRow

theorem pubRcx_holds {h s w} (inv : Invariant installed h s w) : pubRcxRow.Holds h s :=
  Row.holds_regs pubRcxRow pubRcx_closed (fun _ mem => by simp [pubRcxRow] at mem) rfl
    (fun _ mem => by simp [pubRcxRow] at mem) inv
theorem pubRdi_holds {h s w} (inv : Invariant installed h s w) : pubRdiRow.Holds h s :=
  Row.holds_regs pubRdiRow pubRdi_closed (fun _ mem => by simp [pubRdiRow] at mem) rfl
    (fun _ mem => by simp [pubRdiRow] at mem) inv
theorem pubKey_holds {h s w} (inv : Invariant installed h s w) : pubKeyRow.Holds h s :=
  Row.holds pubKeyRow pubKey_closed (fun _ mem => by simp [pubKeyRow] at mem)
    (fun p mem => by
      simp only [pubKeyRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
      subst mem
      exact calls_quiet (by decide +kernel) (by decide +kernel))
    (fun _ mem => by simp [pubKeyRow] at mem) inv

/-- At a selected public-key CALL: the output descriptor `rcx` and the input descriptor `rdi`. -/
theorem public_regs {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40191a) : s.regValue .rcx = 0x447bb0 ∧ s.regValue .rdi = 0x447aa0 := by
  obtain ⟨_, e2, _, _, _, sel2, ip2, inv2, ⟨kc, kd⟩, cap⟩ :=
    SlotLoops.prev_step inv sel (by rw [pc]) (by decide +kernel) mov401913
  refine ⟨?_, ?_⟩
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      pubRcx_holds inv2 (ctxOf e2.before) (here_of sel2) ⟨_, List.mem_singleton_self _,
        by show 0x401913 ≤ e2.before.RIP.toNat; omega,
        by show e2.before.RIP.toNat ≤ 0x401913; omega, List.nil_prefix⟩
    have ip := at_anchor (r := pubRcxRow) rfl rfl anch
    have w := (Census.F4011a0P01.row40190b.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv2 eq dec)).1.writes
    have sp := rsp_body inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    have r := regs .rcx (by simp [pubRcxRow])
    change e2.before.regValue .rcx = _ at r
    rw [SlotLoops.reg_of_cap cap, kc, r]
    change e0.after.regValue .rcx = e0.before.regValue .rsp + 0x1e0 at w
    rw [w, sp]
    rfl
  · obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
      pubRdi_holds inv2 (ctxOf e2.before) (here_of sel2) ⟨_, List.mem_singleton_self _,
        by show 0x401903 ≤ e2.before.RIP.toNat; omega,
        by show e2.before.RIP.toNat ≤ 0x401913; omega, List.nil_prefix⟩
    have ip := at_anchor (r := pubRdiRow) rfl rfl anch
    have w := (Census.F4011a0P01.row4018fb.step inv0.endpoint.refined.machine sel0 ip
      (anchor_step inv2 eq dec)).1.writes
    have sp := rsp_body inv0 sel0 (by rw [ip]; decide) (by rw [ip]; decide)
    have r := regs .rdi (by simp [pubRdiRow])
    change e2.before.regValue .rdi = _ at r
    rw [SlotLoops.reg_of_cap cap, kd, r]
    change e0.after.regValue .rdi = e0.before.regValue .rsp + 0xd0 at w
    rw [w, sp]
    rfl

/-- `attest_public_argument` with `rdi` from `public_regs`: the observed argument of the
public-key CALL is its input buffer. -/
theorem public_seen (spec : Crypto.AtCall Crypto.publicOp) {h e w seed}
    (inv : Invariant installed h e.before w) (sel : Control.selected e.before)
    (pc : e.before.RIP = 0x40191a) (call : CryptoCall .p256 e 0x40191f)
    (descriptor : wordAt e.before 0x447aa0 0x447a50) (size : seed.size = 32)
    (buffer : bytesAt e.before 0x447a50 seed) : Crypto.publicOp.observed e.after seed := by
  have machine := inv.endpoint.refined.machine
  have within : 0x4011b1 ≤ e.before.RIP.toNat ∧ e.before.RIP.toNat ≤ 0x4057e4 := by
    rw [pc]; decide
  have targets : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x40191a → r.2.1 = 0x101d10 := by
    decide +kernel
  have entry := targets _ call.call (by rw [pc]; rfl)
  obtain ⟨observed, seen⟩ := (spec.1 inv.reached inv (by rw [pc]; decide) call entry).2.1
  have arguments := seen
  obtain ⟨⟨_, slices, _, _⟩, count, _⟩ := arguments
  obtain ⟨addr, low, ptr, _, bytes⟩ := slices 0 observed (by simp)
  have di := (public_regs inv sel pc).2
  have register : reg e.after .rdi = 0x447aa0 :=
    ((call_push machine call).registers .rdi (by decide)).trans (congrArg BitVec.toNat di)
  have pointer : wordAt e.after 0x447aa0 addr := by simpa [register] using ptr
  have saved := Receive.phase_call_bytes machine call within
    (.inr ⟨by decide, by rw [Crypto.littleBytes_size]; decide⟩) descriptor
  obtain rfl := wordAt_unique low (by decide) pointer saved
  have payload := Receive.phase_call_bytes machine call within
    (.inr ⟨by decide, by rw [size]; decide⟩) buffer
  have eq := bytesAt_unique (count.trans size.symm) bytes payload
  exact eq ▸ seen

/-- **The public key at the save CALL.** At a selected save CALL `0x40194a` there is an earlier
selected public-key CALL `0x40191a` whose result, for any observed seed, is the 65 bytes at
`0x447bb8`. -/
theorem public_at_save (publicCall : Crypto.AtCall Crypto.publicOp) (image : ImageCertificate .p256)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40194a) :
    ∃ pre e post c, h = pre ++ e :: post ∧ Invariant installed pre e.before c ∧
      Control.selected e.before ∧ e.before.RIP = 0x40191a ∧ CryptoCall .p256 e 0x40191f ∧
      ∀ seed key, Crypto.publicOp.observed e.after seed → Hpke.publicKey seed = some key →
        ∀ j : Fin key.size, Control.gateByte s (0x447bb8+j.val) = some key[j.val] := by
  have n : s.RIP.toNat = 0x40194a := by rw [pc]; rfl
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, bytes, _, _⟩ :=
    pubKey_holds inv (ctxOf s) (here_of sel) ⟨_, List.mem_singleton_self _,
      by show 0x40191f ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ 0x40194a; omega,
      List.nil_prefix⟩
  rcases anch with ⟨_, p, pmem, _⟩ |
      ⟨p, pmem, preA, eA, sufA, imA, retA, _, callA, csA, onCall, liveC, ripA⟩
  · simp [pubKeyRow] at pmem
  simp only [pubKeyRow, List.mem_singleton] at pmem
  subst pmem
  have ipA : eA.before.RIP = 0x40191a := pc_of_at rfl rfl onCall.1 onCall.2.1
  have row : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x40191a → r.2.1 = 0x101d10 ∧ r.2.2 = 0x40191f := by
    decide +kernel
  have retEq : retA = 0x40191f := (row _ callA.call (by rw [ipA]; rfl)).2
  have entryA : eA.after.RIP.toNat = 0x101d10 := (row _ callA.call (by rw [ipA]; rfl)).1
  have step0 := anchor_step inv eq dec
  obtain ⟨_, _, tables, _, unreached0, back⟩ :=
    Census.LiveCryptoDF.liveCrypto_step_core inv0 liveC sel0 step0
  rcases back with ⟨unreachedU, _⟩ | ⟨pre2, e2, suf2, im2, ret2, _, _, cs2, _, _, _, rsp2, _⟩
  · rw [ripA, retEq] at unreachedU
    exact absurd unreachedU (by decide +kernel)
  obtain ⟨pre1, e1, suf1, im1, ret1, split1, call1, cs1, inCall⟩ := liveCrypto_window inv0 liveC
  have same1 : eA = e1 := (CallFrame.mk.inj (List.cons.inj (csA.symm.trans cs1)).1).1
  have same2 : eA = e2 := (CallFrame.mk.inj (List.cons.inj (csA.symm.trans cs2)).1).1
  subst same1 same2
  have isP : im1 = .p256 := by
    obtain ⟨wrapper, text, loc⟩ := call1.image
    rw [entryA, text] at loc
    cases im1 with
    | p256 => rfl
    | aesGcm => change 0x101d10 = 0x30000000 + wrapper.offset at loc; omega
    | hkdf => change 0x101d10 = 0x20000000 + wrapper.offset at loc; omega
  have ret1Eq : ret1 = 0x40191f := (row _ call1.call (by rw [ipA]; rfl)).2
  subst isP ret1Eq
  -- the history at the return
  obtain ⟨c1, invT⟩ := inv_after inv eq
  rw [split1] at invT
  have invT' : Invariant installed (pre1 ++ eA :: (suf1 ++ [e0])) e0.after c1 := by
    simpa only [List.append_assoc, List.cons_append] using invT
  have inside : ∀ z ∈ suf1 ++ [e0], ¬ (ParentUser z.before ∧ z.before.RIP.toNat = 0x40191f ∧
      reg z.before .rsp = reg eA.before .rsp) := by
    rintro z mem ⟨user, zpc, _⟩
    rcases List.mem_append.mp mem with inS | isE
    · obtain ⟨a, b, eqz⟩ := List.append_of_mem inS
      have r := inCall a z b eqz user.1
      rw [zpc] at r
      exact absurd r (by decide +kernel)
    · rw [List.mem_singleton] at isE
      subst isE
      rw [zpc] at unreached0
      exact absurd unreached0 (by decide +kernel)
  have selT : Control.selected e0.after := Receive.selected_of_tables sel0 tables
  have returned : ParentUser e0.after ∧ e0.after.RIP.toNat = 0x40191f ∧
      reg e0.after .rsp = reg eA.before .rsp :=
    ⟨selT, by rw [ripA, retEq] <;> rfl, congrArg BitVec.toNat rsp2⟩
  -- the CALL
  have selE : Control.selected eA.before := cryptoCall_selected callA
  obtain ⟨cE, archE⟩ := inv0.prefix pre1.length eA (by simp [split1])
  have invE : Invariant installed pre1 eA.before cE := by simpa [split1] using archE
  have rcxE := (public_regs invE selE ipA).1
  have ptr : reg eA.after .rcx = 0x447bb0 :=
    ((call_push invE.endpoint.refined.machine call1).registers .rcx (by decide)).trans
      (congrArg BitVec.toNat rcxE)
  refine ⟨pre1, eA, suf1 ++ e0 :: rest, cE, by rw [eq, split1]; simp, invE, selE, ipA, call1, ?_⟩
  intro seed key seen encoded j
  obtain ⟨_, _, bytesK⟩ :=
    attest_public_result publicCall invT' ipA call1 inside returned image seen encoded
  rw [ptr] at bytesK
  have g := gateByte_of_bytesAt bytesK j
  have size := attestation_public_key_size encoded
  have kept := bytes (0x447bb8 + j.val) ⟨_, List.mem_singleton_self _, by omega,
    by have := j.isLt; show 0x447bb8 + j.val < 0x447bf9; omega⟩
  rw [kept]
  exact g

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
