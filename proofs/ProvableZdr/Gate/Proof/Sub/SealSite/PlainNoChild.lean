import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRows
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSites
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P06
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10
import ProvableZdr.Gate.Proof.ReceiveWeightsWord

/-! The reply plaintext, the no-child entry: the step at the no-child join 0x403a61.

The request arm clears the record past its tag with `memset` (called at 0x402bfc) and stores the
tag `ZR3N` at 0x402c02. From that store the record is `frameOf .notStarted .empty`, and it stays so
on the whole prepare arm, through the clock call and the fork call, to the no-child join: the row
`Prep` of the "kept since" engine. At the join the session has sealed that record (`noChild` in
`Spec/Gate/Session.lean`).

Named hypotheses: `Prep` holds (the engine); `Zeroed`, the result of the `memset`, proved in
`PlainZero.lean`; `NoChildPhase`, the session's phase at the join, which is the launch track's; and
the main proof's source facts at every reached state (`Invariant.sourceFacts`). -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.Proof.Census ProvableZdr.Gate.Proof.WriteCensus
open ProvableZdr.Gate.Proof.Sub.Kept

/-- The record of an attempt whose child did not start. -/
def unstarted : ByteArray := frameOf .notStarted .empty

/-- Its bytes: the tag `ZR3N`, then zeros. -/
def tagByte (k : Nat) : UInt8 :=
  if k = 0 then 0x5a else if k = 1 then 0x52 else if k = 2 then 0x33 else if k = 3 then 0x4e else 0

theorem unstarted_eq : unstarted = ⟨#[0x5a, 0x52, 0x33, 0x4e, 0, 0, 0, 0, 0]⟩ ++ zeros 0x3618 := by
  have head : "ZR3".toUTF8.push Ending.notStarted.byte ++ Hpke.be 1 0 ++ Hpke.be 4 0 ++
      ByteArray.empty.extract 0 0 = ⟨#[0x5a, 0x52, 0x33, 0x4e, 0, 0, 0, 0, 0]⟩ := by decide +kernel
  have size : Llama2c.outMax = 0x3618 := by decide
  simp only [unstarted, frameOf, show (Ending.notStarted == Ending.notStarted) = true from rfl, ite_true]
  rw [show ByteArray.empty.size = 0 from rfl]
  simp only [Nat.zero_min, Nat.lt_irrefl, gt_iff_lt, ite_false, Nat.sub_zero, size]
  rw [head]

theorem unstarted_byte (k : Nat) (hk : k < 0x3621) : unstarted.data[k]? = some (tagByte k) := by
  rw [unstarted_eq, ByteArray.data_append, Array.getElem?_append]
  by_cases small : k < 9
  · have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have big : ¬ k < (⟨#[0x5a, 0x52, 0x33, 0x4e, 0, 0, 0, 0, 0]⟩ : ByteArray).data.size := small
    have tag : tagByte k = 0 := by
      unfold tagByte
      simp only [show ¬ k = 0 by omega, show ¬ k = 1 by omega, show ¬ k = 2 by omega,
        show ¬ k = 3 by omega, ite_false]
    rw [ite_eq_right_of_eq_false _ _ (eq_false big), tag]
    change (Array.replicate 0x3618 (0 : UInt8))[k - 9]? = some 0
    rw [Array.getElem?_replicate]
    exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))

/-- From the tag store to the no-child join: the prepare arm (the three `pipe2` calls, the second
`memset`, the prompt `write`, the `close`), the clock call and the fork call. The four PCs in
`byHand` store through a pointer the provenance table gives no fixed object that misses the
record: the fd slot (0x4033f6) and the three `rep stos` of the second `memset`, which clears the
scratch at 0x447bb0. -/
def Prep : Row where
  anchors := [.at 0x402c02]
  live := [⟨0x402c0c, 0x402d1b, []⟩, ⟨0x4032c7, 0x403415, []⟩, ⟨0x4036a8, 0x4037ad, []⟩, .at 0x403a61,
    ⟨0x400100, 0x400117, [0x402c16]⟩, ⟨0x400100, 0x400117, [0x402c2e]⟩, ⟨0x400100, 0x400117, [0x402c3f]⟩,
    ⟨0x4066d0, 0x406714, [0x402c62]⟩, ⟨0x400160, 0x400170, [0x403379]⟩, ⟨0x400220, 0x400234, [0x403409]⟩,
    ⟨0x400310, 0x40032a, [0x4036db]⟩, ⟨0x400200, 0x400216, [0x4037a5]⟩]
  bytes := recordBytes
  byHand := [0x4033f6, 0x406704, 0x406709, 0x40670f]

theorem Prep_bytes (k : Nat) (hk : k < 0x3621) : Prep.Q (0x5510f1 + k) := record_Q k hk

/-- The main proof's source facts at every reached state (`Invariant.sourceFacts`). -/
def ReachedSource : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → SourceFacts h s

/-- At the tag store the record past its tag is zero: the `memset` called at 0x402bfc returned. -/
def Zeroed : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x402c02 → ∀ k, 4 ≤ k → k < 0x3621 → Control.gateByte s (0x5510f1 + k) = some 0

/-- The launch track's fact at the no-child join: the session took `noChild`, on a failed prepare
at the clock reply or on a failed fork, and so waits to send the seal of the unstarted record. -/
def NoChildPhase : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x403a61 → ∃ keys i r f, (monAt installed h).session.phase = .waitingToReply keys i r f ∧
      sealRep keys i (frameOf .notStarted .empty) = some f

/-- A store of `width` bytes at `base` writes no address outside `[base, base + width)`. -/
theorem store_misses {base : BitVec 64} {lo width a : Nat} (place : base.toNat = lo)
    (fits : lo + width ≤ 2^64) (apart : a < lo ∨ lo + width ≤ a) :
    ¬ ∃ n < width, a = (base + BitVec.ofNat 64 n).toNat := by
  rintro ⟨n, hn, rfl⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), place,
    Nat.mod_eq_of_lt (by omega)] at apart
  omega

section
variable (source : ReachedSource) (zeroed : Zeroed)
include source zeroed

/-- The tag store at 0x402c02 completes the unstarted record. -/
theorem tag_stored {h0 : List Edge} {s0 u0 : KernelState} {i0 : StepInputs} {es0 : List Event}
    {w0 w1 : Cursor} (inv0 : Invariant installed h0 s0 w0) (sel0 : Control.selected s0)
    (ip : s0.RIP = 0x402c02) (step0 : Engine.step P s0 (.run i0) = .next u0 es0)
    (inv1 : Invariant installed (h0 ++ [⟨s0, .run i0, u0, es0⟩]) u0 w1) : Rec u0 unstarted := by
  have m := inv0.endpoint.refined.machine
  have rbx : s0.regValue .rbx = 0x44e040 :=
    (Pid1Prov.prepStoreInputs_of_table (Pid1Prov.prepInv_of_source inv0 (source inv0)) sel0).session
      (by rw [ip]; decide)
  obtain ⟨eff, _⟩ := F4011a0P06.row402c02.step m sel0 ip step0
  have kept := kept_of_effect (d := .rcx) eff rfl
  have sel1 : Control.selected u0 := Receive.selected_of_tables sel0 kept.tables
  have stored : memLoad u0.external (s0.regValue .rbx + (0x1030b1 : BitVec 32).signExtend 64) 32 =
      0x4e33525a := eff.writes
  have place : s0.regValue .rbx + (0x1030b1 : BitVec 32).signExtend 64 = 0x5510f1 := by
    rw [rbx]; decide
  rw [place] at stored
  intro k hk
  rw [unstarted_byte k hk]
  by_cases tag : k < 4
  · have byte := Receive.weights_bss_word_byte inv1.endpoint.refined.machine sel1 0x5510f1
      (0x4e33525a : BitVec 32) stored k (by omega) (by change 0x408000 ≤ 0x5510f1 + k; omega)
      (by change 0x5510f1 + k < 0x554728; omega)
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> exact byte
  · have frame := (W4011a0P06.write402c02 inv0 sel0 ip step0).1 (0x5510f1 + k)
      (store_misses (lo := 0x5510f1) (by change (s0.regValue .rbx + 0x1030b1).toNat = _; rw [rbx]; decide)
        (by decide) (.inr (by omega)))
    rw [frame, zeroed inv0 sel0 ip k (by omega) hk]
    have none : tagByte k = 0 := by
      unfold tagByte
      simp only [show ¬ k = 0 by omega, show ¬ k = 1 by omega, show ¬ k = 2 by omega,
        show ¬ k = 3 by omega, ite_false]
    rw [none]

variable (prep : RowHolds Prep)
include prep

/-- On `Prep` the record is the unstarted one. -/
theorem unstarted_on_prep {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (sel : Control.selected s) (on : ∃ p ∈ Prep.live, onSpan h (ThreadContext.capture s) p) :
    Rec s unstarted := by
  refine rec_of_holds rfl Prep_bytes ?_ inv (prep inv) sel on
  intro h0 s0 u0 i0 es0 w0 w1 inv0 sel0 anchor step0 inv1
  obtain ⟨p, mem, lo, hi, _⟩ := anchor
  change p.lo ≤ s0.RIP.toNat at lo
  change s0.RIP.toNat ≤ p.hi at hi
  simp only [Prep, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  exact tag_stored source zeroed inv0 sel0 (BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)) step0 inv1

variable (phase : NoChildPhase)
include phase

/-- The step at the no-child join. -/
theorem entry_noChild : Entry 0x403a61 := by
  intro h s w i u es inv sel pc run
  have ip : s.RIP = 0x403a61 := BitVec.toNat_inj.mp pc
  obtain ⟨keys, j, r, f, ph, sealed⟩ := phase inv sel ip
  have record := unstarted_on_prep source zeroed prep inv sel
    ⟨.at 0x403a61, by simp [Prep], by change 0x403a61 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x403a61; omega, List.nil_prefix⟩
  exact ⟨keys, j, r, f, unstarted, ph, sealed, record.unwritten W4011a0P10.write403a61 inv sel ip run⟩

end

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
