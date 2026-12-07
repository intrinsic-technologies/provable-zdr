import ProvableZdr.Gate.Census.Prov.ClockConfig
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Rows.F4011a0P06

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup X86 X86Proofs X86.UserProcess

/-- The initialization instruction writes the fixed reply offset into CONFIG. -/
theorem configuredReply_at_store {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x400b15) (step : Engine.step P s (.run i) = .next u es) :
    memLoad u.external 0x44e038 64 = 500200 := by
  obtain ⟨row,_⟩ := F400980P0.row400b15.step inv.endpoint.refined.machine on pc step
  have word := row.writes
  exact word

/-- Request preparation saves its incoming CONFIG argument at the same physical
word consumed by the deadline calculation. -/
theorem configPointer_at_store {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x402bdf) (step : Engine.step P s (.run i) = .next u es) :
    configPointer u = s.regValue .rsi := by
  obtain ⟨row,_,_⟩ := F4011a0P06.row402bdf.step inv.endpoint.refined.machine on pc step
  have rsp : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (inv.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext on.1 on.2) (.inl (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [pc]; decide)))
  have word : memLoad u.external (s.regValue .rsp + 0xc8) 64 = s.regValue .rsi := row.writes
  rw [rsp] at word
  exact word

end ProvableZdr.Gate.Proof.Census.Prov
