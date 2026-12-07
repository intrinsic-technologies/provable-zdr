import ProvableZdr.Gate.Contracts.Wire.MainStoreSteps
import ProvableZdr.Gate.Contracts.Cleanup.ScrubGuard

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- The release source PC and reached user mode determine the actual store
transition for every timestamp and page-fault input. -/
theorem MainRipStore.run (row : MainRipStore) {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = row.pc) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      u.RIP = row.pc + BitVec.ofNat 64 row.bytes.length ∧
      (row.effect (attemptState s i.bits)).Holds s u ∧
      u.external = (applyWrites s (writesAt s.RIP (attemptState s i.bits) row.location.body)).external := by
  have machine := inv.endpoint.refined.machine
  have gate := machine.gateAt active (pc ▸ (by cases row <;> decide)) (pc ▸ (by cases row <;> decide))
  have ready := gate.ready (pc ▸ (by cases row <;> decide)) i
  have textIn : ∀ x ∈ codeRange row.pc row.bytes, x ∈ Img.code := by
    apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
      (by simp [Img.sections]) (row.pc.toNat - 0x400000) row.bytes.length
    all_goals cases row <;> decide +kernel
  have fetch := machine.fetch active textIn
  have code : CodeIn (codeRange s.RIP row.bytes) s := pc ▸ fetch
  obtain ⟨atPC,low⟩ := codeAt_of_codeIn code (by cases row <;> decide) (by cases row <;> decide)
  have allow := refusal_of_codeAt s _ (by cases row <;> decide : refusalFree row.bytes = true) atPC low
  obtain ⟨loc,found,guards⟩ := gate.location
  rw [pc,row.located] at found
  cases Option.some.inj found
  have pre := row.pre_of_guards (pc ▸ guards i)
  obtain ⟨task,execution,_⟩ := machine.user active
  obtain ⟨cert,exactWrites⟩ := row.encoding i.tsc i.pageFaultPresent
  obtain ⟨u,step,next,held,frame⟩ := engineStep_of_stepExact s pid1 task i execution ready
    cert exactWrites fetch pre allow
  exact ⟨u,step,next,held.rip.trans (row.advance _),held,by rwa [row.writes,← pc] at frame⟩

/-- Every destination store has a writable whole word in the selected gate image. -/
theorem MainRipStore.writable (row : MainRipStore) {h s}
    (layout : Control.ImageLayout h s) (priv : Control.PrivateWrites s.external) (selected : Control.selected s) :
    Writable Img.code s.external row.address (row.width / 8) := by
  have bound : row.address.toNat + row.width / 8 ≤ 0x408000 + 0x14c728 := by cases row <;> decide
  have lo : 0x408000 ≤ row.address.toNat := by cases row <;> decide
  have byte (j : Nat) (hj : j < row.width / 8) :
      (row.address + BitVec.ofNat 64 j).toNat = row.address.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have one (j : Nat) (hj : j < row.width / 8) :=
    Cleanup.writable_gate_bss layout priv selected (a := row.address + BitVec.ofNat 64 j)
      (by rw [byte j hj]; omega) (by rw [byte j hj]; omega)
  refine ⟨by change _ ≤ 2^47; omega, ?_, ?_⟩
  · intro j hj
    simpa [byte j hj] using (one j hj).2.1 0 (by decide)
  · intro x hx i hi j hj cell atCode atWord
    exact (one j hj).2.2 x hx i hi 0 (by decide) cell atCode (by simpa using atWord)

end ProvableZdr.Gate.Proof.GateCase
