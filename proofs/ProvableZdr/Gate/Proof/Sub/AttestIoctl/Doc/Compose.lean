import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Words
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Exit
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Pure
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxCore
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxStatement
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Reload

/-! # The ATTEST arm's decode, composed

`docCall`: at the memcpy CALL `0x40309a` the copy is the reply's document, sent by the session.
Backwards from the CALL: each segment (`Seg5` … `Seg1`) gives the decoder's RET step, and its
contract (`BstrMaxLeg`, `TstrLeg`, `MapMaxLeg`) gives its CALL (`back`), down to `ReplyAtC` at the
first CALL `0x402f52`. Forwards: each contract's result, the segment's checks, and `Dec` and reply
bytes kept to the next CALL (`DecAt.move`), until `document_of`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser Sub.Kept Pid1Entries.Phase
open Sub.SealSite (QuietEdge)

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

open MapMaxDraft (ArgsF Sep Apart FrameK LegP MapMaxLegP)

/-- At each of the five decoder CALLs the output and decoder slots are disjoint
from one another, the input bytes and the callee's stack. -/
private theorem callerArgs {h s w pc raw pos} (inv : Invariant installed h s w)
    (sel : Control.selected s) (atPC : s.RIP.toNat = pc)
    (body : 0x4011b1 ≤ pc ∧ pc ≤ 0x4057e4) (size : raw.size ≤ 12288) (fit : pos ≤ raw.size)
    (args : Args s 0x447b10 0x447a50 0x44e040 raw pos) :
    ArgsF s 0x447b10 16 0x447a50 0x44e040 raw pos := by
  obtain ⟨di, si, dec⟩ := args
  refine ⟨by rw [di]; rfl, by rw [si]; rfl, dec, fit, ?_⟩
  have sp := Key.rsp_body inv sel (atPC ▸ body.1) (atPC ▸ body.2)
  simp only [MapMaxDraft.Sep, Apart, sp]
  change 0x4479d0 ≤ _ ∧ 0x4479d0 ≤ _ ∧ 0x4479d0 ≤ _ ∧ _
  omega

/-- The text decoder returns a non-null slice on success and preserves the ABI
registers when its separated input and result regions are valid. -/
def TstrLegP : Prop :=
  LegP [0x402f84, 0x403005] [0x4060bd] fun s u =>
    ∀ o d b raw pos, ArgsF s o 16 d b raw pos →
      CalleeSaved s u ∧ FrameK s u o 16 d 0x1000 ∧
      ((∃ n p, CborHead raw pos 3 = some (n, p) ∧ p + n ≤ raw.size ∧ wordAt u o (b + p) ∧
          wordAt u (o + 8) n ∧ DecAt u d b raw (p + n)) ∨ wordAt u o 0)

/-- The byte-string decoder also checks its 12288-byte maximum. -/
def BstrMaxLegP : Prop :=
  LegP [0x40304d] [0x40635f, 0x40639b] fun s u =>
    ∀ o d b raw pos, ArgsF s o 16 d b raw pos →
      CalleeSaved s u ∧ FrameK s u o 16 d 0x1000 ∧
      ((∃ n p, CborHead raw pos 2 = some (n, p) ∧ n ≤ 0x3000 ∧ p + n ≤ raw.size ∧
          wordAt u o (b + p) ∧ wordAt u (o + 8) n ∧ DecAt u d b raw (p + n)) ∨ wordAt u o 0)

/-- At the first decoder CALL `0x402f52`: `Dec` at `0x447a50` holds the reply `raw` (at most
`0x3000` bytes, at `0x44e040`) from position 0, the arguments are set, `r14` holds "Attestat" and
`rbx = 0x44e040`; if `raw` has a document, the session sends it (`Carry`). -/
def ReplyAtC : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x402f52 →
    ch <+: Sub.Kept.callSites h →
    ∃ raw : ByteArray, (∀ doc, document raw = some doc → Carry h doc) ∧ raw.size ≤ 0x3000 ∧
      Args s 0x447b10 0x447a50 0x44e040 raw 0 ∧
      s.regValue .r14 = 0x7461747365747441 ∧ s.regValue .rbx = BitVec.ofNat 64 0x44e040

/-- One step back: a segment's RET step and its contract give the CALL, with the segment's facts
and the contract's relation about the RET's after-state, and `Carry` from the CALL on. -/
theorem back {site : Nat} {rets sites : List Nat} {R : KernelState → KernelState → Prop}
    {F : KernelState → Prop} {h s w} (inv : Invariant installed h s w) (leg : LegP sites rets R)
    (mem : site ∈ sites) (seg : SegFrom site rets h F) :
    ∃ (pre : List Edge) (call : Edge) (c : Cursor) (u : KernelState),
      Invariant installed pre call.before c ∧ Control.selected call.before ∧
      call.before.RIP.toNat = site ∧ ch <+: Sub.Kept.callSites pre ∧ F u ∧
      R call.before u ∧ ∀ doc, Carry pre doc → Carry h doc := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, ret, chain, quiet, f⟩ := seg
  obtain ⟨pre, call, body, c, eqC, _, sites', invC, selC, pcC, rel, bodySel⟩ :=
    leg inv0 sel0 ret dec (anchor_step inv eq dec) mem (List.IsPrefix.trans ⟨ch, rfl⟩ chain)
  refine ⟨pre, call, c, e0.after, invC, selC, pcC, ?_, f, rel, fun doc carry => ?_⟩
  · rw [sites'] at chain
    exact (List.cons_prefix_cons.mp chain).2
  · exact (((carry.extend fun y m => quiet_of_selected (bodySel y m)).of_eq eqC).extend quiet).of_eq eq

theorem docCall (reply : ReplyAtC) (mm : MapMaxLegP) (ts : TstrLegP) (bm : BstrMaxLegP)
    (s1 : Seg1) (s2 : Seg2) (s3 : Seg3) (s4 : Seg4) (s5 : Seg5) : DocCall := by
  intro h s w inv sel pc chS
  -- backwards: the five calls
  obtain ⟨pre5, call5, c5, u5, inv5, sel5, pc5, ch5, F5, rel5, carry5⟩ :=
    back inv (@bm) (List.mem_singleton_self _) (s5 inv sel pc chS)
  obtain ⟨pre4, call4, c4, u4, inv4, sel4, pc4, ch4, F4, rel4, carry4⟩ :=
    back inv5 (@ts) (by simp) (s4 inv5 sel5 pc5 ch5)
  obtain ⟨pre3, call3, c3, u3, inv3, sel3, pc3, ch3, F3, rel3, carry3⟩ :=
    back inv4 (@mm) (by simp) (s3 inv4 sel4 pc4 ch4)
  obtain ⟨pre2, call2, c2, u2, inv2, sel2, pc2, ch2, F2, rel2, carry2⟩ :=
    back inv3 (@ts) (by simp) (s2 inv3 sel3 pc3 ch3)
  obtain ⟨pre1, call1, c1, u1, inv1, sel1, pc1, ch1, F1, rel1, carry1⟩ :=
    back inv2 (@mm) (by simp) (s1 inv2 sel2 pc2 ch2)
  obtain ⟨raw, carryR, size, args1, r14R, rbxR⟩ := reply inv1 sel1 pc1 ch1
  -- `map_max` #1: a map of one entry
  obtain ⟨⟨keep1, rbx1, rdi1, rsi1⟩, r14_1, mc1⟩ := F1
  obtain ⟨saved1, _, ok1⟩ := rel1 _ _ _ _ _ (callerArgs inv1 sel1 pc1 (by decide) size (Nat.zero_le _) args1)
  obtain ⟨_, v1, p1, m1, v1le, wv1, dec1⟩ := ok1.resolve_right mc1.1
  have v1eq : v1 = 1 := wordAt_eq wv1 mc1.2 (by omega) (by omega)
  subst v1eq
  -- `tstr` #1: the key "Attestation"
  obtain ⟨⟨keep2, rbx2, rdi2, rsi2⟩, kc2⟩ := F2
  obtain ⟨saved2, _, ok2⟩ := rel2 _ _ _ _ _ (callerArgs inv2 sel2 pc2 (by decide) size (MapMaxDraft.mapMax_cborHead_bounds m1).2.1
    ⟨rdi1, rsi1, DecAt.move inv2.endpoint.refined.machine sel2 dec1 size keep1⟩)
  obtain ⟨n2, q2, t1, fit2, wp2, wl2, dec2⟩ := ok2.resolve_right fun z => kc2.1 0 z rfl
  have n2eq : n2 = 11 := by
    have := wordAt_eq wl2 kc2.2.1 (by omega) (by rw [attestation_size]; omega)
    rw [this, attestation_size]
  subst n2eq
  have r14u2 : u2.regValue .r14 = 0x7461747365747441 := by
    rw [saved2 .r14 (by simp), r14_1, saved1 .r14 (by simp), r14R]
  have key1 := kc2.2.2 r14u2 _ wp2 (by omega) (by rw [attestation_size]; omega)
  have k1 := extract_of_bytesAt dec2.2.2.2.2 key1 (by rw [attestation_size]; omega)
  rw [attestation_size] at k1
  -- `map_max` #2
  obtain ⟨⟨keep3, rbx3, rdi3, rsi3⟩, mc3⟩ := F3
  obtain ⟨saved3, _, ok3⟩ := rel3 _ _ _ _ _ (callerArgs inv3 sel3 pc3 (by decide) size fit2
    ⟨rdi2, rsi2, DecAt.move inv3.endpoint.refined.machine sel3 dec2 size keep2⟩)
  obtain ⟨_, v3, p3, m2, v3le, wv3, dec3⟩ := ok3.resolve_right mc3.1
  have v3eq : v3 = 1 := wordAt_eq wv3 mc3.2 (by omega) (by omega)
  subst v3eq
  -- `tstr` #2: the key "document"
  obtain ⟨⟨keep4, rbx4, rdi4, rsi4⟩, kc4⟩ := F4
  obtain ⟨saved4, _, ok4⟩ := rel4 _ _ _ _ _ (callerArgs inv4 sel4 pc4 (by decide) size (MapMaxDraft.mapMax_cborHead_bounds m2).2.1
    ⟨rdi3, rsi3, DecAt.move inv4.endpoint.refined.machine sel4 dec3 size keep3⟩)
  obtain ⟨n4, q4, t2, fit4, wp4, wl4, dec4⟩ := ok4.resolve_right fun z => kc4.1 0 z rfl
  have n4eq : n4 = 8 := by
    have := wordAt_eq wl4 kc4.2.1 (by omega) (by rw [document_size]; omega)
    rw [this, document_size]
  subst n4eq
  have key2 := kc4.2.2 trivial _ wp4 (by omega) (by rw [document_size]; omega)
  have k2 := extract_of_bytesAt dec4.2.2.2.2 key2 (by rw [document_size]; omega)
  rw [document_size] at k2
  -- `bstr_max`: the byte string ends the reply
  obtain ⟨keep5, rdi5, ptr5, end5, len5⟩ := F5
  obtain ⟨saved5, _, ok5⟩ := rel5 _ _ _ _ _ (callerArgs inv5 sel5 pc5 (by decide) size fit4
    ⟨rdi4, rsi4, DecAt.move inv5.endpoint.refined.machine sel5 dec4 size keep4⟩)
  obtain ⟨n5, q5, bs, _, fit5, wp5, wl5, dec5⟩ := ok5.resolve_right fun z => (ptr5 0 z).1 rfl
  have fin : q5 + n5 = raw.size := by
    have := end5 _ _ dec5.2.2.1 dec5.2.1
    omega
  have docEq := document_of size m1 t1 k1 m2 t2 k2 bs fin
  have dsz : (raw.extract q5 raw.size).size = n5 := by
    simp only [ByteArray.size_extract, Nat.min_self]
    omega
  obtain ⟨_, r14S, rdxS⟩ := len5 _ wl5
  refine ⟨raw.extract q5 raw.size, q5,
    carry5 _ (carry4 _ (carry3 _ (carry2 _ (carry1 _ (carryR _ docEq))))),
    by rw [dsz]; omega, (ptr5 _ wp5).2, ?_, by rw [dsz]; exact rdxS, by rw [dsz]; exact r14S,
    bytesAt_extract inv.endpoint.refined.machine sel
      (DecAt.move inv.endpoint.refined.machine sel dec5 size keep5).2.2.2.2⟩
  rw [rdi5, saved5 .rbx (by simp), rbx4, saved4 .rbx (by simp), rbx3, saved3 .rbx (by simp), rbx2,
    saved2 .rbx (by simp), rbx1, saved1 .rbx (by simp), rbxR]
  rfl

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
