import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.EngineSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.Never
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSitesSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCallsSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

/-! # The record bytes on the WEIGHTS tail, from the chunk exit to the READY test

Four rows keep the bytes a WEIGHTS record reads (`Q4`: the session keys `0x451060..0x451080`, the
wrapping key `0x4510a0..0x4510b0`, the chunk index `0x5510d8..0x5510dc` and the state byte
`0x5510e0`), each with one register of the result lane:

* `tailRL`: from the not-last exit (`jne` at `0x403221`) or the state-3 store (`0x4032bb`) to the
  epilogue entry `0x402bd8`;
* `tailRT1`: from the result stores (`0x4057dd`: `-1`, `0x402bd8`: `0`) through the epilogue to
  `record_phase`'s `mov %rax,%r11`, keeping `rax`;
* `tailRT2`: from that move through the image wipe to `mov %r11,%rax`, keeping `r11`;
* `tailRT3`: from that move through main's body wipe to the `jne` at `0x400e2a`, keeping `rax`.

The rows are closed and their live spans hold no syscall and no crypto call. The body wipe's
stores (`0x400dca`'s scrub) are by hand: they stay in `[0x4510c0, 0x5510d0)` by the scrub's
loop facts, whose length bound uses the source facts (`scrub_400dcaS`), so `tailRT3` runs on the
source-facts engine (`holds_srcS`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept Pid1Entries.Weights

/-- The bytes of a WEIGHTS record: keys, wrapping key, chunk index and state. -/
def Q4 : List (Nat × Nat) :=
  [(0x451060, 0x451080), (0x4510a0, 0x4510b0), (0x5510d8, 0x5510dc), (0x5510e0, 0x5510e1)]

/-- The stores of main's body wipe (`scrubPCs 0x400dca`). -/
def bodyWipeStores : List Nat :=
  [0x400dda, 0x400df2, 0x400df5, 0x400df9, 0x400dfd, 0x400e01, 0x400e05, 0x400e09, 0x400e0d]

def tailRL : Row where
  anchors := [.at 0x403221 chain, .at 0x4032bb chain]
  live := [.at 0x402bd8 chain, .at 0x4032c2 chain]
  dead := readyTail.dead
  bytes := Q4

def tailRT1 : Row where
  anchors := [.at 0x4057dd chain, .at 0x402bd8 chain]
  live := [⟨0x4057e4, 0x4057f5, chain⟩, .at 0x402bda chain, ⟨0x400025, 0x40002a, [0x400dbe]⟩]
  dead := resultRax.dead
  regs := [.rax]
  bytes := Q4

def tailRT2 : Row where
  anchors := [.at 0x40002a [0x400dbe]]
  live := [⟨0x40002d, 0x400043, [0x400dbe]⟩, ⟨0x400047, 0x400082, [0x40003e, 0x400dbe]⟩]
  regs := [.r11]
  bytes := Q4

def tailRT3 : Row where
  anchors := [.at 0x400043 [0x400dbe]]
  live := [.at 0x400046 [0x400dbe], ⟨0x400dc3, 0x400e2a, []⟩]
  regs := [.rax]
  bytes := Q4
  byHand := bodyWipeStores

set_option maxRecDepth 100000 in
theorem tailRL_closed : tailRL.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tailRT1_closed : tailRT1.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tailRT2_closed : tailRT2.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tailRT3_closed : tailRT3.closed = true := by decide +kernel

/-- An address of `Q4` lies below the receive buffer or above the body wipe's end. -/
theorem q4_apart {a : Nat} (q : ∃ p ∈ Q4, p.1 ≤ a ∧ a < p.2) : a < 0x4510c0 ∨ 0x5510d0 ≤ a := by
  obtain ⟨p, mem, lo, hi⟩ := q
  simp only [Q4, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> simp only at lo hi <;> omega

/-! ## The body wipe's stores -/

section Wipe
open Sub.Kept.SlotLoops
open X86.Syntax (Reg)

/-- `keep_of_regDisp` for any set of addresses the store misses. -/
theorem keep_of_regDispQ {Q : Nat → Prop} {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64}
    {wd : Nat} (spec : WriteCensus.WriteSpec pc (.regDisp reg disp wd))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (nowrap : (WriteCensus.gpr64 s reg).toNat + disp.toNat + wd < 2 ^ 64)
    (miss : ∀ j < wd, ¬ Q ((WriteCensus.gpr64 s reg).toNat + disp.toNat + j)) :
    ∀ a, Q a → Control.gateByte u a = Control.gateByte s a := by
  intro a addr
  apply (spec inv sel ip step).1 a
  rintro ⟨j, hj, rfl⟩
  have one : (WriteCensus.gpr64 s reg + disp).toNat =
      (WriteCensus.gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [add_toNat_of_lt (by rw [one]; omega), one] at addr
  exact miss j hj addr

variable {b : Nat} {rP rC : Reg}

/-- A word-loop store of a scrub stays in `[0x4510c0, 0x5510d0)`. -/
theorem storeCQ (F : ScrubS b rP rC) {Q : Nat → Prop} (apart : ∀ a, Q a → a < 0x4510c0 ∨ 0x5510d0 ≤ a)
    {pc k : Nat} (hk : k < 8) (lo : b + 40 ≤ pc) (hi : pc ≤ b + 67)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1))
    {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s) (sel : Control.selected s)
    (ip : s.RIP.toNat = pc) (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, Q a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨⟨c1, c2, _⟩, cEnd⟩ := c_end_indS F _ (Nat.le_refl _) inv sf sel (by omega) (by omega)
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine keep_of_regDispQ spec inv sel (ripOf ip (by have := F.small; omega)) step ?_ ?_
  · rw [gpr_eq, kk]; omega
  · intro j hj q
    rw [gpr_eq, kk] at q
    have := apart _ q
    omega

/-- The stores of a scrub keep any bytes outside `[0x4510c0, 0x5510d0)`. -/
theorem scrub_keepQ (F : ScrubS b rP rC) {Q : Nat → Prop}
    (apart : ∀ a, Q a → a < 0x4510c0 ∨ 0x5510d0 ≤ a) : ∀ pc ∈ scrubPCs b, ∀ {h s w i u es},
    Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ a, Q a → Control.gateByte u a = Control.gateByte s a := by
  intro pc mem h s w i u es inv sf sel ip step
  simp only [scrubPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, a2, a3, a4⟩ := a_atS F inv sf sel ip
    have kk : (BitVec.ofNat 64 0).toNat = 0 := rfl
    refine keep_of_regDispQ F.w16 inv sel (ripOf ip (by have := F.small; omega)) step ?_ ?_
    · rw [gpr_eq, kk]; omega
    · intro j hj q
      rw [gpr_eq, kk] at q
      have := apart _ q
      omega
  · exact storeCQ F apart (k := 0) (by omega) (by omega) (by omega) F.w40 inv sf sel ip step
  · exact storeCQ F apart (k := 1) (by omega) (by omega) (by omega) F.w43 inv sf sel ip step
  · exact storeCQ F apart (k := 2) (by omega) (by omega) (by omega) F.w47 inv sf sel ip step
  · exact storeCQ F apart (k := 3) (by omega) (by omega) (by omega) F.w51 inv sf sel ip step
  · exact storeCQ F apart (k := 4) (by omega) (by omega) (by omega) F.w55 inv sf sel ip step
  · exact storeCQ F apart (k := 5) (by omega) (by omega) (by omega) F.w59 inv sf sel ip step
  · exact storeCQ F apart (k := 6) (by omega) (by omega) (by omega) F.w63 inv sf sel ip step
  · exact storeCQ F apart (k := 7) (by omega) (by omega) (by omega) F.w67 inv sf sel ip step

end Wipe

/-- `tailRT3`'s by-hand stores, from the source facts. -/
theorem tailRT3_hand : ∀ pc ∈ tailRT3.byHand, OwnStepKeepsS tailRT3 pc := by
  intro pc mem h s w i u es inv sf sel ip _ step a q
  have F := Sub.Kept.SlotLoops.scrub_400dcaS (SaveCalls.phaseR14Slot_src Pid1Prov.outputSpill)
  exact scrub_keepQ F (Q := tailRT3.Q) (fun a q => q4_apart q) pc
    (by simpa [tailRT3, bodyWipeStores, Sub.Kept.SlotLoops.scrubPCs] using mem) inv sf sel ip step a q

/-- A live span of the four rows: no syscall, no crypto call. -/
private theorem quiet_calls {r : Row} (ok : r.live.all (fun p => PhaseSrc.noSys p && PhaseSrc.noCrypto p) = true) :
    ∀ p ∈ r.live, CallMisses r p := by
  intro p mem
  have both := List.all_eq_true.mp ok p mem
  rw [Bool.and_eq_true] at both
  exact PhaseSrc.calls_quiet both.1 both.2

/-! ## The rows hold at a state with source facts -/

theorem tailRL_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    tailRL.Holds h s :=
  Row.holds_src tailRL tailRL_closed (by simp [tailRL]) (quiet_calls (by decide +kernel))
    readyTail_dead inv src

theorem tailRT1_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    tailRT1.Holds h s :=
  Row.holds_src tailRT1 tailRT1_closed (by simp [tailRT1]) (quiet_calls (by decide +kernel))
    resultRax_dead inv src

theorem tailRT2_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    tailRT2.Holds h s :=
  Row.holds_src tailRT2 tailRT2_closed (by simp [tailRT2]) (quiet_calls (by decide +kernel))
    (by simp [tailRT2]) inv src

theorem tailRT3_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    tailRT3.Holds h s :=
  holds_srcS tailRT3 tailRT3_closed tailRT3_hand
    (fun p mem => CallMissesP.toS ((quiet_calls (r := tailRT3) (by decide +kernel)) p mem).toP)
    (by simp [tailRT3]) inv src

end ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
