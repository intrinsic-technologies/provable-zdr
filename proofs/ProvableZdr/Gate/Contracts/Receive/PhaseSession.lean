import ProvableZdr.Gate.Contracts.Receive.PhasePrologueProgress
import ProvableZdr.Gate.Contracts.Receive.LoadSession
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntryRdi

/-! `GatePhaseSession` from `gate_phase_entry_rdi_or_hidden` (RDI = 0x44e040 at
gate_phase's entry 0x4011a0, unless an unrecorded edge entered 0x4011a0 or record_phase) and the
seven prologue instructions (six PUSHes and SUB RSP), which keep RDI up to MOV RBX,RDI. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86Proofs.Lift CallSetup CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Residual of `gate_phase_entry_rdi_or_hidden`: no unrecorded edge
made PID 1 visible at gate_phase's entry or at record_phase's. -/
def PhaseEntryVisible : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x4011a0 → ¬ hiddenPhaseEntry h

abbrev prologuePath := phaseProloguePath

theorem prologue_incoming (coverage : GateTransferCoverage) : NoExceptionalIncoming prologuePath :=
  phase_prologue_incoming coverage

set_option maxRecDepth 8192 in
theorem prologue_incoming_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) :
    ¬ ExceptionalIncoming h prologuePath :=
  transfers.noExceptional inv (p := phaseProloguePath) (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)

/-- The incoming RDI at MOV RBX,RDI comes from the actual PID 1 entry
of this invocation, before any of the six pushes or the stack allocation. -/
theorem gate_phase_session_entry_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x4011b1) :
    ∃ front x back c, h = front ++ x :: back ∧ Invariant installed front x.before c ∧
      Control.selected x.before ∧ x.before.RIP = 0x4011a0 ∧ s.regValue .rdi = x.before.regValue .rdi := by
  obtain ⟨front,x,back,i,hist,hist',split,ran,_,mx,selx,ipx,step,_,carry⟩ :=
    block_after_on inv active (prologue_incoming_on transfers inv) (by decide +kernel) (k := 7) (by decide)
      (by rw [pc]; decide +kernel) (A := []) (q := 0x4011a0)
      (B := [0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa]) (by decide +kernel) (by decide)
      (fun t => t.regValue .rdi) (fun m sel run site => gate_phase_prologue_registers m sel run (List.mem_cons_of_mem _ site))
      (fun same => register_view same _)
  obtain ⟨tables,first⟩ := gate_phase_prologue_registers mx selx step (by rw [ipx]; exact List.mem_cons_self)
  obtain ⟨cursor,atX⟩ := inv.prefix front.length x (by simp [split])
  have invX : Invariant installed front x.before cursor := by rw [split] at atX; simpa using atX
  exact ⟨front,x,back,cursor,split,invX,selx,ipx,((carry tables).2).trans first⟩

theorem gate_phase_session_entry (coverage : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x4011b1) :
    ∃ front x back c, h = front ++ x :: back ∧ Invariant installed front x.before c ∧
      Control.selected x.before ∧ x.before.RIP = 0x4011a0 ∧ s.regValue .rdi = x.before.regValue .rdi :=
  gate_phase_session_entry_on (coverage.prior inv) inv active pc

/-- `GatePhaseSession` from the entry result and its named residual. -/
theorem gate_phase_session (coverage : GateTransferCoverage) (visible : PhaseEntryVisible) :
    GatePhaseSession := by
  intro h s w inv active pc
  obtain ⟨_,x,_,_,_,src,selx,ipx,same⟩ := gate_phase_session_entry coverage inv active pc
  rcases gate_phase_entry_rdi_or_hidden coverage src selx ipx with rdi | hidden
  · exact same.trans rdi
  · exact (visible src selx ipx hidden).elim

end ProvableZdr.Gate.Proof.Receive
