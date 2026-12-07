import ProvableZdr.Gate.Contracts.CallSetup.GcmEntryFrame

namespace ProvableZdr.Gate.Proof.CallSetup
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Spec Spec.Gate LinuxUser Crypto AesGcm.Spec.Program

/-- The remaining caller-side cut for the three decrypt instructions.
REQ and END choose their respective AAD constants at the shared site. -/
def GcmOpenCallers : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP.toNat ∈ openOp.sites → ∃ site : GcmSite, s.RIP.toNat = site.pc ∧ GcmRegisters site s

theorem callSetup_gcmOpen_at {h} (callers : ∀ {s w}, Invariant installed h s w → Control.selected s →
    s.RIP.toNat ∈ openOp.sites → ∃ site : GcmSite, s.RIP.toNat = site.pc ∧ GcmRegisters site s) :
    SetupAt openOp h := by
  intro e ret w _ inv src call ip
  obtain ⟨site,pc,caller⟩ := callers inv (active call) src
  have m := inv.endpoint.refined.machine
  have regs := caller.pushed m call
  have decrypt : site.tagBytes = 0 ∧ site.returnBytes = 8 := by
    rw [pc] at src
    cases site <;> first | exact ⟨rfl,rfl⟩ | contradiction | exact False.elim ((by decide) src)
  refine ⟨trivial,gcm_observed m call regs,?_⟩
  intro a obs
  have rip : e.after.RIP.toNat = 0x30001240 := ip
  have tag : (if e.after.RIP.toNat = 0x30001380 then 16 else 0) = site.tagBytes := by
    rw [rip,decrypt.1]; decide
  obtain ⟨r,v,ready,foot,layout,_⟩ := gcm_entry_frame site m call pc regs aes128gcmDecryptInPlace
    rfl tag a obs
  rw [decrypt.1, decrypt.2, Nat.add_zero] at layout
  exact ⟨r,v,ready,gcmOpenEntryAt v rip obs layout,foot⟩

theorem callSetup_gcmOpen_of_callers (callers : GcmOpenCallers) : Setup openOp :=
  fun {_} => callSetup_gcmOpen_at (fun inv => callers inv)

end ProvableZdr.Gate.Proof.CallSetup
