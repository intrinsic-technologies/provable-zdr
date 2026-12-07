import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WrapperWalks.Cases
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4001c0

/-! # Boot ledger walk: the `socket` wrapper 0x4001c0 (both `boot::connect` calls) -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

private theorem pcs : ∀ k < 29, ReleasePC.reached (0x4001c0 + k) = true →
    0x4001c0 + k ∈ [0x4001c0, 0x4001c5, 0x4001ca, 0x4001cc, 0x4001cf, 0x4001d2, 0x4001d5, 0x4001da, 0x4001dc] := by
  decide +kernel

theorem walk_socket {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (hc : callers h = [0x400518, 0x400aa7, 0x40000a] ∨
      callers h = [0x400518, 0x400ac9, 0x40000a])
    (row : wrapperRow (callers h) .running h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  have chain : callers h ∈ markerChains ∨ callers h ∈ socketChains := by
    rcases hc with hc | hc <;> rw [hc] <;> decide
  have range : 0x4001c0 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4001dc := by
    rcases hc with hc | hc <;> rw [hc] at row <;> simp only [wrapperRow, capture_RIP] at row <;> omega
  have reached := reached_of_gate inv.endpoint.refined.machine active (by omega) (by omega)
  have mem := pcs (s.RIP.toNat - 0x4001c0) (by omega) (by rw [Nat.add_sub_cancel' range.1]; exact reached)
  rw [Nat.add_sub_cancel' range.1] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with pc | pc | pc | pc | pc | pc | pc | pc | pc
  · refine ord_case inv parts.machine active step (b := (0x4001da, Census.Prov.Wrappers.pre4001da))
      (op := ⟨0x4001c0, 0x4001c5, .rdi, .immediate 0x28⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4001c0.write4001c0 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x4001da, Census.Prov.Wrappers.pre4001da))
      (op := ⟨0x4001c5, 0x4001ca, .rsi, .immediate 0x80001⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4001c0.write4001c5 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x4001da, Census.Prov.Wrappers.pre4001da))
      (op := ⟨0x4001ca, 0x4001cc, .rdx, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4001c0.write4001ca chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x4001da, Census.Prov.Wrappers.pre4001da))
      (op := ⟨0x4001cc, 0x4001cf, .r10, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4001c0.write4001cc chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x4001da, Census.Prov.Wrappers.pre4001da))
      (op := ⟨0x4001cf, 0x4001d2, .r8, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4001c0.write4001cf chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x4001da, Census.Prov.Wrappers.pre4001da))
      (op := ⟨0x4001d2, 0x4001d5, .r9, .immediate 0⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4001c0.write4001d2 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · refine ord_case inv parts.machine active step (b := (0x4001da, Census.Prov.Wrappers.pre4001da))
      (op := ⟨0x4001d5, 0x4001da, .rax, .immediate 0x29⟩) (by decide +kernel) (by decide +kernel) pc
      (by decide) WriteCensus.W4001c0.write4001d5 chain row ?_
    intro h' u' ctx hrip hregs row'
    rcases hc with hc | hc <;> rw [hc] at row' ⊢ <;>
      simp only [wrapperRow, reg, reg32, hregs, hrip, capture_RIP, pc, RegisterSource.value] at row' ⊢ <;>
      simp_all
  · exact sys_case inv parts.machine active step (by
      have : s.RIP = 0x4001da := BitVec.toNat_inj.mp (by rw [pc]; rfl)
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
      obtain ⟨_, _, _, rbp, _, back⟩ := row
      simp only [connectRow, reg, reg32, rip, erax, erbp]
      simp at rbp back ⊢
      refine ⟨rbp, fun e => ?_⟩
      obtain ⟨id, a, b, fresh⟩ := back (by simpa only [capture_RIP] using pc) e
      exact ⟨id, mv.stage _ a, b.moved mv, fresh.transport mv.socks⟩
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
      obtain ⟨_, _, _, rbp, _, back⟩ := row
      simp only [connectRow, reg, reg32, rip, erax, erbp]
      simp at rbp back ⊢
      refine ⟨rbp, fun e => ?_⟩
      obtain ⟨id, a, b, fresh⟩ := back (by simpa only [capture_RIP] using pc) e
      exact ⟨id, mv.stage _ a, b.moved mv, fresh.transport mv.socks⟩

end ProvableZdr.Gate.Proof.Boot
