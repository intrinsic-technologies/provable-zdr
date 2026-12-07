import ProvableZdr.Gate.Contracts.Wire.MainStoreRun

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- Every RIP-relative initialization store through ACTIVE leaves the
session tag byte intact, including the adjacent four-byte store at 0x5510dc. -/
theorem initialization_store_tag (row : MainRipStore) (boot : row.pc.toNat ≤ 0x400b56)
    {h s w u} (inv : Invariant installed h s w) (active : gateUser s) (pc : s.RIP = row.pc)
    (i : StepInputs) (step : Engine.step P s (.run i) = .next u []) :
    memory u pid1 0x5510e0 1 = memory s pid1 0x5510e0 1 := by
  obtain ⟨v,actual,_,_,_,frame⟩ := row.run inv active pc i
  rw [step] at actual
  cases actual
  obtain ⟨value,word⟩ := row.word s (attemptState s i.bits)
  rw [pc,word] at frame
  apply memory_of_memStore_away inv active frame
  intro k hk j hj
  obtain rfl : j = 0 := by omega
  have skipped : ∀ x : Fin (row.width / 8),
      (row.address + BitVec.ofNat 64 x.val).toNat ≠ 0x5510e0 := by
    revert boot; cases row <;> decide +kernel
  exact skipped ⟨k,hk⟩

/-- Setting ACTIVE leaves the session tag untouched on the edge into readFrame. -/
theorem initial_record_tag {h s w u} (inv : Invariant installed h s w) (active : gateUser s)
    (pc : s.RIP = 0x400b56) (i : StepInputs) (step : Engine.step P s (.run i) = .next u []) :
    u.RIP = 0x400b5d ∧ memory u pid1 0x5510e0 1 = memory s pid1 0x5510e0 1 := by
  obtain ⟨v,actual,_,next,_,_⟩ := MainRipStore.at400b56.run inv active pc i
  cases (Step.Result.next.inj (actual.symm.trans step)).1
  exact ⟨next,initialization_store_tag .at400b56 (by decide) inv active pc i step⟩

theorem initial_record_memory {h s w u} (inv : Invariant installed h s w) (active : gateUser s)
    (pc : s.RIP = 0x400b56) (i : StepInputs) (step : Engine.step P s (.run i) = .next u [])
    (tag : bytesAt s 0x5510e0 (octets [0])) (phase : (monAt installed h).session.phase = .attest)
    (ready : w.ready = false) (counter : w.next = 0) :
    let hist := h ++ [Edge.mk s (.run i) u []]
    RecordMemory u (rxAt installed hist) (monAt installed hist).session.phase w.ready w.next := by
  obtain ⟨v,actual,_,_,held,_⟩ := MainRipStore.at400b56.run inv active pc i
  rw [step] at actual
  cases actual
  obtain ⟨back,frame⟩ := held.agrees.grow
  have unchanged := (Successor.run_observations (h := h) (i := i) active.1
    (show u.external.drivers.nsmRequests = s.external.drivers.nsmRequests by rw [frame])).2
  dsimp only
  rw [unchanged]
  change RecordMemory u _ (monAt installed h).session.phase _ _
  rw [phase]
  refine ⟨?_,ready,counter⟩
  change memory u pid1 0x5510e0 1 = some (octets [0])
  rw [(initial_record_tag inv active pc i step).2]
  exact tag

end ProvableZdr.Gate.Proof.GateCase
