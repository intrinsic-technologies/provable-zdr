import ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxPartsBase
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRows
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSlots
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # The phase argument and the five saved RBX words from row parts -/

namespace ProvableZdr.Gate.Proof.KfSigkill.SessionRbxParts
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census Census.Prov Sub.Kept Session

set_option maxRecDepth 65536

/-- The two phase rows whose definitions in `Kept.PhaseSrc` sit above `Machine.Extra`. -/
private def memcmpRow : Row where
  anchors := [Span.at 0x40672a [0x4031bd]]
  live := [⟨0x40672b, 0x4067e7, [0x4031bd]⟩, ⟨0x406820, 0x40698e, [0x406789, 0x4031bd]⟩]
  bytes := [(0x4479a0, 0x4479a8)]

private def rdiRow : Row where
  anchors := [Span.at 0x400d32, Span.at 0x400da8, Span.at 0x400e30, Span.at 0x400e89,
    Span.at 0x400eb5, Span.at 0x400fb8]
  live := [⟨0x400d39, 0x400d48, []⟩, ⟨0x400daf, 0x400dbe, []⟩, ⟨0x400e37, 0x400e45, []⟩,
    ⟨0x400e90, 0x400e9d, []⟩, ⟨0x400ebc, 0x400eca, []⟩, ⟨0x400fbf, 0x400fce, []⟩,
    ⟨0x400014, 0x400020, []⟩, ⟨0x4011a0, 0x4011b1, []⟩]
  regs := [.rdi]

private theorem memcmp_closed : memcmpRow.closed = true := by kept_closed memcmpRow
private theorem rdi_closed : rdiRow.closed = true := by kept_closed rdiRow

/-- A `mov $0x44e040,%rdi` row. -/
private theorem rdi_of_mov (row : GateEffectSite) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc)
    (wr : ∀ st, (row.effect st).writes = [⟨(Operand.reg 7 : Operand 64), 0x44e040⟩] := by
      intro _; rfl) :
    u.regValue .rdi = 0x44e040 := by
  have w := (effectAt row inv active step pc).writes
  rw [wr] at w
  exact w

/-- `rdi = 0x44e040` at a live position of `rdiRow`. -/
private theorem rdi_at {h s w} (inv : Invariant installed h s w) (parts : Parts h s) (past : Past h) {ctx}
    (here : Here s ctx) (on : ∃ p ∈ rdiRow.live, onSpan h ctx p) : ctx.get .rdi = 0x44e040 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_of_regs rdiRow rdi_closed (by simp [rdiRow]) rfl (by simp [rdiRow])
      inv parts past ctx here on
  rw [regs .rdi (by simp [rdiRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [rdiRow, List.mem_cons, List.mem_nil_iff, or_false] at pmem
    rcases pmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rdi_of_mov F400980P1.row400d32 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400da8 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400e30 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400e89 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P1.row400eb5 inv0 sel0 step (pc_of_at rfl rfl lo hi)
    · exact rdi_of_mov F400980P2.row400fb8 inv0 sel0 step (pc_of_at rfl rfl lo hi)
  · simp [rdiRow] at pmem

theorem rdi_at_entry_mov {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Past h) (sel : Control.selected s) (ip : s.RIP = 0x4011b1) :
    s.regValue .rdi = 0x44e040 :=
  rdi_at inv parts past (here_of sel) ⟨⟨0x4011a0, 0x4011b1, []⟩, by decide,
    by show 0x4011a0 ≤ s.RIP.toNat; rw [ip]; decide,
    by show s.RIP.toNat ≤ 0x4011b1; rw [ip]; decide, List.nil_prefix⟩

/-- Each word has one closed byte row, possibly shared by several callees. -/
inductive SavedWord where
  | a0 | a8 | b0 | b8 | c0
  deriving DecidableEq

def SavedWord.addr : SavedWord → Nat
  | .a0 => 0x4479a0
  | .a8 => 0x4479a8
  | .b0 => 0x4479b0
  | .b8 => 0x4479b8
  | .c0 => 0x4479c0

def SavedWord.row : SavedWord → Row
  | .a0 => memcmpRow
  | .a8 => slot4479a8Row
  | .b0 => slot4479b0Row
  | .b8 => slot4479b8Row
  | .c0 => slot4479c0Row

theorem SavedWord.holds (word : SavedWord) {h s w} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : Past h) : word.row.Holds h s := by
  apply Row.holds_of_parts _ _ _ _ _ inv parts past
  · cases word
    · exact memcmp_closed
    · exact slot4479a8_closed
    · exact slot4479b0_closed
    · exact slot4479b8_closed
    · exact slot4479c0_closed
  · intro pc mem
    have checked : word.row.byHand.all (fun pc => ReleasePC.reached pc && chainTableOK word.row pc)
        = true := by
      cases word
      · rfl
      · rfl
      · exact slot4479b0_hand
      · exact slot4479b8_hand
      · rfl
    have ok := List.all_eq_true.mp checked pc mem
    rw [Bool.and_eq_true] at ok
    exact @ownStep_of_chainTable word.row pc ok.1 ok.2
  · intro p mem
    have quiet : word.row.live.all (fun p => noSys p && noCrypto p) = true := by
      cases word <;> decide +kernel
    have ok := List.all_eq_true.mp quiet p mem
    rw [Bool.and_eq_true] at ok
    exact calls_quiet ok.1 ok.2
  · cases word <;> exact fun _ mem => nomatch mem

end ProvableZdr.Gate.Proof.KfSigkill.SessionRbxParts
