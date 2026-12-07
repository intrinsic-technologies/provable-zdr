import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Cases
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400370

/-! # Boot ledger walk: the marker `open_once` 0x400370 -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

private theorem pcs : ∀ k < 25, ReleasePC.reached (0x400370 + k) = true →
    0x400370 + k ∈ [0x400370, 0x400377, 0x40037c, 0x400381, 0x400386, 0x400388] := by
  decide +kernel

theorem walk_open {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (hc : callers h = [0x400990, 0x40000a])
    (row : wrapperRow (callers h) .running h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have chain : callers h ∈ markerChains ∨ callers h ∈ socketChains := by
    rw [hc] <;> decide
  have range : 0x400370 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x400388 := by
    rw [hc] at row <;> simp only [wrapperRow, capture_RIP] at row <;> omega
  have reached := reached_of_gate inv.endpoint.refined.machine active (by omega) (by omega)
  have mem := pcs (s.RIP.toNat - 0x400370) (by omega) (by rw [Nat.add_sub_cancel' range.1]; exact reached)
  rw [Nat.add_sub_cancel' range.1] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with pc | pc | pc | pc | pc | pc
  · refine ord_case inv parts.machine active step (b := (0x400386, Census.Prov.Wrappers.pre400386))
      (op := ⟨0x400370, 0x400377, .rdi, .immediate 0x4070f2⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W400370.write400370 chain row ?_
    intro h' u' ctx hrip hregs row'
    rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x400386, Census.Prov.Wrappers.pre400386))
      (op := ⟨0x400377, 0x40037c, .rsi, .immediate 0x80000⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W400370.write400377 chain row ?_
    intro h' u' ctx hrip hregs row'
    rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x400386, Census.Prov.Wrappers.pre400386))
      (op := ⟨0x40037c, 0x400381, .rdx, .immediate 0x0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W400370.write40037c chain row ?_
    intro h' u' ctx hrip hregs row'
    rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x400386, Census.Prov.Wrappers.pre400386))
      (op := ⟨0x400381, 0x400386, .rax, .immediate 0x2⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W400370.write400381 chain row ?_
    intro h' u' ctx hrip hregs row'
    rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · exact sys_case inv parts.machine active step (by
      have : s.RIP = 0x400386 := BitVec.toNat_inj.mp (by rw [pc]; rfl)
      rw [this]; decide) chain row
  · have lo : 0x400000 ≤ s.RIP.toNat := by omega
    have hi : s.RIP.toNat < 0x407000 := by omega
    have op : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
      rw [pc]; decide +kernel
    rcases (Or.inl hc : callers h = [0x400990, 0x40000a] ∨ False) with hc | f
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
    · exact f.elim

end ProvableZdr.Gate.Proof.Boot
