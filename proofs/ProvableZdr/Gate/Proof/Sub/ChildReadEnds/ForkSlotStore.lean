import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitRegion
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlot
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Kept

private def storeBases : List Nat := [0x402c21,0x402c36,0x402c47,0x4033e9,0x4033f6]

private def baseRow : Row where
  anchors := storeBases.map (fun n => Span.at n)
  live := [⟨0x403400,0x403415,[]⟩, ⟨0x400220,0x400234,[0x403409]⟩,
    ⟨0x4036a8,0x4037bc,[]⟩, ⟨0x400310,0x40032a,[0x4036db]⟩, ⟨0x400200,0x400216,[0x4037a5]⟩]
  regs := [.rbx]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem base_closed : baseRow.closed = true := by kept_closed baseRow

/-- The request store uses the same SESSION base as the pipe preparation
branches. RBX is preserved across clock_gettime, fork, and the optional close. -/
theorem base_at_store {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4037bc) : s.regValue .rbx = 0x44e040 := by
  obtain ⟨pre, e, _, rest, i, cut, prior, run, on, anchor, regs, _⟩ :=
    baseRow.holds_regs_src base_closed (by simp [baseRow]) rfl (by simp [baseRow]) inv src
      _ (here_capture sel) ⟨⟨0x4036a8,0x4037bc,[]⟩, by decide,
        by change 0x4036a8 ≤ s.RIP.toNat; rw [pc]; decide,
        by change s.RIP.toNat ≤ 0x4037bc; rw [pc]; decide, List.nil_prefix⟩
  have same : s.regValue .rbx = e.after.regValue .rbx := regs .rbx (by decide)
  rw [same]
  rcases anchor with ⟨_, p, mem, lo, hi, _⟩ | ⟨_, bad, _⟩
  · obtain ⟨n, listed, rfl⟩ := List.mem_map.mp mem
    have ip : e.before.RIP.toNat = n := Nat.le_antisymm hi lo
    have checked : ∀ n ∈ storeBases, regsOK baseRow n = true ∧
        ((0x402bdf ≤ n ∧ n ≤ 0x4030d6) ∨ (0x4032c7 ≤ n ∧ n ≤ 0x4033f6)) := by decide
    obtain ⟨keeps, placed⟩ := checked _ listed
    rw [own_regs keeps prior on ip (Kept.PhaseSrc.anchor_step inv cut run) .rbx (by decide)]
    apply Session.Src.rbx_at _ (Nat.le_refl _) prior (src_prefix src cut) _ (here_capture on)
    rcases placed with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨⟨0x402bdf,0x4030d6,[]⟩, by decide,
        by change 0x402bdf ≤ e.before.RIP.toNat; omega,
        by change e.before.RIP.toNat ≤ 0x4030d6; omega, List.nil_prefix⟩
    · exact ⟨⟨0x4032c7,0x4033f6,[]⟩, by decide,
        by change 0x4032c7 ≤ e.before.RIP.toNat; omega,
        by change e.before.RIP.toNat ≤ 0x4033f6; omega, List.nil_prefix⟩
  · cases bad

/-- The eight bytes written by the positive parent at 0x4037bc. -/
theorem writes_pid_word {h s w i u es v} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    (on : Control.selected s) (pc : s.RIP = 0x4037bc) (step : Engine.step P s (.run i) = .next u es) :
    ∀ j < 8, Control.gateByte u (0x451098 + j) = some (storedByte (s.regValue .rax) j) := by
  have eq : memLoad u.external (s.regValue .rbx + 0x3058) 64 = s.regValue .rax :=
    (F4011a0P09.row4037bc.step inv.endpoint.refined.machine on pc step).1.writes
  rw [base_at_store inv src on pc] at eq
  obtain ⟨row, _⟩ := F4011a0P09.step4037bc inv on pc step
  have on' : Control.selected u := ⟨row.current.trans on.1, row.task ▸ on.2⟩
  intro j lt
  exact Receive.weights_bss_word_byte after.endpoint.refined.machine on' 0x451098 (s.regValue .rax) eq j lt
    (by change 0x408000 ≤ 0x451098 + j; omega) (by change 0x451098 + j < 0x554728; omega)

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlot
