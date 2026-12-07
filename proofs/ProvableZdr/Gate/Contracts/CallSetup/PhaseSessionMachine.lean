import ProvableZdr.Gate.Contracts.Receive.PhaseSession
import ProvableZdr.Gate.Contracts.Receive.LoadArrival
import ProvableZdr.Gate.Proof.Machine.ParentFrame

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser CallSetup

/-- The two phase entry addresses are outside the measured return continuations.
An edge entering either boundary for the first time must record a PID-1 instruction. -/
theorem phaseEntryVisible_of_machine
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s) : PhaseEntryVisible := by
  intro h s w inv _ _
  have visible {pc : BitVec 64} {pcs : List (BitVec 64)}
      (entry : savedContinuation pc.toNat = false) : ¬hiddenSuffix h pc pcs := by
    rintro ⟨pre,e,tail,split,⟨arrived,quiet,changed⟩,_⟩
    subst h
    obtain ⟨v,arch⟩ := inv.prefix pre.length e (by simp)
    have before : Invariant installed pre e.before v := by simpa using arch
    exact changed (parentAt_of_peer before (rmi before) (last_segment inv.reached).1 quiet arrived entry)
  rintro (phase | record)
  · exact visible (by decide +kernel) phase
  · exact visible (by decide +kernel) record

/-- The entry visibility at one history, from the machine invariants of its earlier states. -/
theorem phaseEntryVisible_on {h s w} (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) : ¬ hiddenPhaseEntry h := by
  have visible {pc : BitVec 64} {pcs : List (BitVec 64)}
      (entry : savedContinuation pc.toNat = false) : ¬hiddenSuffix h pc pcs := by
    rintro ⟨pre,e,tail,split,⟨arrived,quiet,changed⟩,_⟩
    subst h
    obtain ⟨v,arch⟩ := inv.prefix pre.length e (by simp)
    have before : Invariant installed pre e.before v := by simpa using arch
    exact changed (parentAt_of_peer before (machine e (by simp)) (last_segment inv.reached).1 quiet arrived entry)
  rintro (phase | record)
  · exact visible (by decide +kernel) phase
  · exact visible (by decide +kernel) record

/-- RDI holds the session pointer at gate_phase's MOV RBX,RDI, from the transfers and
machine invariants of this history alone. -/
theorem gate_phase_session_on {h s w} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x4011b1) :
    s.regValue .rdi = 0x44e040 := by
  obtain ⟨front,x,back,_,split,src,selx,ipx,same⟩ := gate_phase_session_entry_on transfers inv active pc
  subst split
  rcases gate_phase_entry_rdi_or_hidden_on transfers.prefix src selx ipx with rdi | hidden
  · exact same.trans rdi
  · exact (phaseEntryVisible_on (fun y mem => machine y (List.mem_append_left _ mem)) src hidden).elim

/-- LOAD's session pointer follows from the bounded dispatch and the measured kernel context frames. -/
theorem loadSession_of_machine (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (bounded : LoadArrivalBounded) : LoadSession :=
  load_session (load_dispatch_arrival cover bounded) (gate_phase_session cover (phaseEntryVisible_of_machine rmi))

end ProvableZdr.Gate.Proof.Receive
