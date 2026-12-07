import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineArithmetic
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineDecode

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Helpers X86Proofs CryptoBridge
open CallSetup Census Census.Prov Sub.Kept WriteCensus Plain

private theorem sessionRegister {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403a81 ∨ s.RIP = 0x403a88) : s.regValue .rbx = 0x44e040 := by
  apply sessionBase_of_table (ctx := ThreadContext.capture s)
  · change s.RIP.toNat ∈ sessionBlock
    rcases pc with a|a <;> rw [a] <;> decide
  · apply (parts_of_inv inv).table.1 sel
    change (gateTable s.RIP.toNat).isSome
    rcases pc with a|a <;> rw [a] <;> decide +kernel

private theorem secondsStored (source : ReachedSource) (spill : SlotCalls.OutputSpill) :
    AtStage 7 (fun n s => s.regValue .r12 = nanos n ∧ WordAt s 0x4510b0 (seconds n).toNat) := by
  apply nextStage (j := ⟨6,by decide⟩) (timespecRegisters source spill)
  intro h s w i u es t n inv on pc run view bound f
  have eff := fastStepExactBacking F4011a0P10.row403a81 inv.endpoint.refined.machine on pc run
  have k := kept_of_effect (d := .rax) eff.1 rfl
  have store : memLoad u.external (s.regValue .rbx + 0x3070) 64 = s.regValue .rbp := eff.1.writes
  rw [sessionRegister inv on (.inl pc),f.2] at store
  have word := WordAt.of_bss_load (addr := 0x4510b0) (val := seconds n) inv.endpoint.refined.machine on
    (by rw [eff.2]) (by decide) (by decide) store
  have v := view k.tables
  exact ⟨(Receive.register_view v _).trans ((k.regs _ (by decide)).trans f.1),
    word.1,word.2.1,fun j small => (Receive.byte_view v _).trans (word.2.2 j small)⟩

/-- The two little-endian stores decode to the sampled reply deadline, independently of the
monitor phase at the store. -/
theorem valueAtStore (source : ReachedSource) (spill : SlotCalls.OutputSpill) {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x403a88)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ due, SampledReply h due ∧ timespec u 0x4510b0 = some due := by
  obtain ⟨n,sample,bound,rem,sec⟩ := secondsStored source spill inv sel pc
  have base := sessionRegister inv sel (.inr pc)
  have eff := fastStepExactBacking F4011a0P10.row403a88 inv.endpoint.refined.machine sel pc step
  have store : memLoad u.external (s.regValue .rbx + 0x3078) 64 = s.regValue .r12 := eff.1.writes
  rw [base,rem] at store
  have word := WordAt.of_bss_load (addr := 0x4510b8) (val := nanos n) inv.endpoint.refined.machine sel
    (by rw [eff.2]) (by decide) (by decide) store
  refine ⟨n,sample,timespec_of_words bound ⟨sec.1,sec.2.1,?_⟩ word⟩
  intro j small
  apply Eq.trans _ (sec.2.2 j small)
  apply keep_outside W4011a0P10.write403a88 inv sel pc step (lo := 0x4510b8) _ (by decide) _ (.inl (by omega))
  change (s.regValue .rbx).toNat + (0x3078 : BitVec 64).toNat = 0x4510b8
  rw [base]
  rfl

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
