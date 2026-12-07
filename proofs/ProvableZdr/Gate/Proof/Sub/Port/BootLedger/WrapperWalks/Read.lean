import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Cases
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4000c0

/-! # Boot ledger walk: the `read` wrapper 0x4000c0

Chains: the marker read (0x4009e9), the EOF read (0x400a4b), and the heartbeat echo read
(0x4005ab). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

private theorem pcs : ∀ k < 17, ReleasePC.reached (0x4000c0 + k) = true →
    0x4000c0 + k ∈ [0x4000c0, 0x4000c3, 0x4000c6, 0x4000c9, 0x4000ce, 0x4000d0] := by
  decide +kernel

theorem walk_read {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (hc : callers h = [0x4009e9, 0x40000a] ∨ callers h = [0x400a4b, 0x40000a] ∨
      callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (row : wrapperRow (callers h) .running h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have chain : callers h ∈ markerChains ∨ callers h ∈ socketChains := by
    rcases hc with hc | hc | hc <;> rw [hc] <;> decide
  have range : 0x4000c0 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4000d0 := by
    rcases hc with hc | hc | hc <;> rw [hc] at row <;> exact ⟨row.1, row.2.1⟩
  have reached := reached_of_gate inv.endpoint.refined.machine active (by omega) (by omega)
  have mem := pcs (s.RIP.toNat - 0x4000c0) (by omega) (by rw [Nat.add_sub_cancel' range.1]; exact reached)
  rw [Nat.add_sub_cancel' range.1] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with pc | pc | pc | pc | pc | pc
  · refine ord_case inv parts.machine active step (b := (0x4000ce, Census.Prov.Wrappers.pre4000ce))
      (op := ⟨0x4000c0, 0x4000c3, .r10, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4000c0.write4000c0 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;> simp_all
  · refine ord_case inv parts.machine active step (b := (0x4000ce, Census.Prov.Wrappers.pre4000ce))
      (op := ⟨0x4000c3, 0x4000c6, .r8, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4000c0.write4000c3 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;> simp_all
  · refine ord_case inv parts.machine active step (b := (0x4000ce, Census.Prov.Wrappers.pre4000ce))
      (op := ⟨0x4000c6, 0x4000c9, .r9, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4000c0.write4000c6 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;> simp_all
  · refine ord_case inv parts.machine active step (b := (0x4000ce, Census.Prov.Wrappers.pre4000ce))
      (op := ⟨0x4000c9, 0x4000ce, .rax, .immediate 0x0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4000c0.write4000c9 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;> simp_all
  · exact sys_case inv parts.machine active step (by
      have : s.RIP = 0x4000ce := BitVec.toNat_inj.mp (by rw [pc]; rfl)
      rw [this]; decide) chain row
  · have lo : 0x400000 ≤ s.RIP.toNat := by omega
    have hi : s.RIP.toNat < 0x407000 := by omega
    have op : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
      rw [pc]; decide +kernel
    rcases hc with hc | hc | hc
    · obtain ⟨sel, cs, rip, _, _, mv⟩ := ret_step inv parts active step lo hi op hc
        (by decide +kernel) (by decide)
      refine Pid1Positions.of_selected sel ?_
      rw [hc] at row
      simp only [wrapperRow] at row
      obtain ⟨_, _, fresh, marker, _⟩ := row
      unfold bootRow; rw [cs]
      simp only [mainRow, rip]
      simp
      exact ⟨mv.stage _ fresh, marker.moved mv⟩
    · obtain ⟨sel, cs, rip, _, _, mv⟩ := ret_step inv parts active step lo hi op hc
        (by decide +kernel) (by decide)
      refine Pid1Positions.of_selected sel ?_
      rw [hc] at row
      simp only [wrapperRow] at row
      obtain ⟨_, _, fresh, marker, _⟩ := row
      unfold bootRow; rw [cs]
      simp only [mainRow, rip]
      simp
      exact ⟨mv.stage _ fresh, marker.moved mv⟩
    · obtain ⟨sel, cs, rip, rsp, regs, mv⟩ := ret_step inv parts active step lo hi op hc
        (by decide +kernel) (by decide)
      refine Pid1Positions.of_selected sel ?_
      rw [hc] at row
      simp only [wrapperRow, reg] at row
      obtain ⟨_, _, r14, _, back⟩ := row
      obtain ⟨eintrCase, oneCase⟩ := back (by simpa only [capture_RIP] using pc)
      have erax := regs .rax (by decide)
      have erbx := regs .rbx (by decide)
      have er14 := regs .r14 (by decide)
      unfold bootRow; rw [cs]
      simp only [heartbeatRow, reg, rip, erax, erbx, er14, rsp]
      simp
      refine ⟨?_, fun e => (eintrCase e).moved mv, fun e => ?_⟩
      · have lt := ((ThreadContext.capture s).get .r14).isLt
        omega
      · obtain ⟨b, hb, byte, bss⟩ := oneCase e
        exact ⟨b, hb.moved mv, (mv.mem _).trans byte, bss⟩

end ProvableZdr.Gate.Proof.Boot
