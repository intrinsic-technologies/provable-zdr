import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Cases
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400220

/-! # Boot ledger walk: the `close` wrapper 0x400220 (marker and heartbeat socket) -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

private theorem pcs : ∀ k < 21, ReleasePC.reached (0x400220 + k) = true →
    0x400220 + k ∈ [0x400220, 0x400222, 0x400224, 0x400227, 0x40022a, 0x40022d, 0x400232, 0x400234] := by
  decide +kernel

theorem walk_close {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (hc : callers h = [0x400a6c, 0x40000a] ∨
      callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (row : wrapperRow (callers h) .running h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have chain : callers h ∈ markerChains ∨ callers h ∈ socketChains := by
    rcases hc with hc | hc <;> rw [hc] <;> decide
  have range : 0x400220 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x400234 := by
    rcases hc with hc | hc <;> rw [hc] at row <;> simp only [wrapperRow, capture_RIP] at row <;> omega
  have reached := reached_of_gate inv.endpoint.refined.machine active (by omega) (by omega)
  have mem := pcs (s.RIP.toNat - 0x400220) (by omega) (by rw [Nat.add_sub_cancel' range.1]; exact reached)
  rw [Nat.add_sub_cancel' range.1] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with pc | pc | pc | pc | pc | pc | pc | pc
  · refine ord_case inv parts.machine active step (b := (0x400232, Census.Prov.Wrappers.pre400232))
      (op := ⟨0x400220, 0x400222, .rsi, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W400220.write400220 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x400232, Census.Prov.Wrappers.pre400232))
      (op := ⟨0x400222, 0x400224, .rdx, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W400220.write400222 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x400232, Census.Prov.Wrappers.pre400232))
      (op := ⟨0x400224, 0x400227, .r10, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W400220.write400224 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x400232, Census.Prov.Wrappers.pre400232))
      (op := ⟨0x400227, 0x40022a, .r8, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W400220.write400227 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x400232, Census.Prov.Wrappers.pre400232))
      (op := ⟨0x40022a, 0x40022d, .r9, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W400220.write40022a chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x400232, Census.Prov.Wrappers.pre400232))
      (op := ⟨0x40022d, 0x400232, .rax, .immediate 0x3⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W400220.write40022d chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · exact sys_case inv parts.machine active step (by
      have : s.RIP = 0x400232 := BitVec.toNat_inj.mp (by rw [pc]; rfl)
      rw [this]; decide) chain row
  · have lo : 0x400000 ≤ s.RIP.toNat := by omega
    have hi : s.RIP.toNat < 0x407000 := by omega
    have op : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
      rw [pc]; decide +kernel
    rcases hc with hc | hc
    · obtain ⟨sel, cs, rip, rsp, regs, mv⟩ := ret_step inv parts active step lo hi op hc
        (by decide +kernel) (by decide)
      refine Pid1Positions.of_selected sel ?_
      rw [hc] at row
      simp only [wrapperRow, reg, reg32] at row
      have erax := regs .rax (by decide)
      have erbx := regs .rbx (by decide)
      have erbp := regs .rbp (by decide)
      have er14 := regs .r14 (by decide)
      unfold bootRow; rw [cs]
      obtain ⟨_, _, fresh, marker, _⟩ := row
      simp only [mainRow, rip]
      simp
      exact ⟨mv.stage _ fresh, marker.moved mv⟩
    · obtain ⟨sel, cs, rip, rsp, regs, mv⟩ := ret_step inv parts active step lo hi op hc
        (by decide +kernel) (by decide)
      refine Pid1Positions.of_selected sel ?_
      rw [hc] at row
      simp only [wrapperRow, reg, reg32] at row
      have erax := regs .rax (by decide)
      have erbx := regs .rbx (by decide)
      have erbp := regs .rbp (by decide)
      have er14 := regs .r14 (by decide)
      unfold bootRow; rw [cs]
      obtain ⟨_, _, _, back⟩ := row
      simp only [heartbeatRow, rip, erax]
      simp
      exact fun e => mv.stage _ (back (by simpa only [capture_RIP] using pc) e)

end ProvableZdr.Gate.Proof.Boot
