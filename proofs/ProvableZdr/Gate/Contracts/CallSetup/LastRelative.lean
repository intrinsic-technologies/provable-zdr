import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs

/-- Invert the last actual arrival at an arbitrary ordinary gate destination.
The direct case reports the source CPU's real RIP even if the coverage
constructor does not identify the acting thread or the decision. -/
theorem last_relative_arrival_on {h s w} {target : BitVec 64} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (lo : 0x400000 < target.toNat) (hi : target.toNat < 0x407000)
    (single : target.toNat ∉ ReleasePC.repeatString) (table : target.toNat ∉ indirectTargets)
    (saved : savedContinuation target.toNat = false) (crypto : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ target.toNat)
    (seen : parentAt s target) :
    ∃ pre e idle cursor, h = pre ++ e :: idle ∧ Invariant installed pre e.before cursor ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ parentAt e.after target ∧
      ¬ (parentInstruction e = none ∧ parentAt e.before target) ∧ (∀ x ∈ idle, idleAt x target) ∧
      ((∃ pc, parentInstruction e = some pc ∧ parentAt e.before pc ∧ previousStart target.toNat = some pc.toNat) ∨
       e.before.RIP.toNat ∈ gateDirectSources target.toNat) := by
  have away : target ≠ 0x400000 := by rintro rfl; exact (Nat.lt_irrefl 0x400000 lo)
  obtain ⟨pre,e,idle,cursor,split,src,step,arrived,changed,quiet,_⟩ := last_arrival inv away seen
  refine ⟨pre,e,idle,cursor,split,src,step,arrived,changed,quiet,?_⟩
  have here : GateTransferAt pre e := transfers split
  cases e with
  | mk k d u es =>
    by_cases live : Control.LiveCrypto pre k
    · rcases live_gate_arrival live step arrived (Nat.le_of_lt lo) hi with no | ⟨_,_,_,_,_,call⟩
      · exact (changed no).elim
      · exact (crypto _ call.call rfl).elim
    by_cases net : ∃ id a, d = .network id a
    · obtain ⟨id,a,rfl⟩ := net
      have same := congrArg Control.scrubContext (congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step))
      change Control.scrubContext u = Control.scrubContext k at same
      obtain ⟨ctx,found,ip⟩ := arrived
      exact (changed ⟨rfl,ctx,same ▸ found,ip⟩).elim
    by_cases timer : ∃ file a, d = .trigger file a
    · obtain ⟨file,a,rfl⟩ := timer
      rcases VM.engine_trigger_every P k file a with rejected | ⟨_,_,_,_,_,_,_,ran,_⟩
      · rw [rejected] at step; contradiction
      · obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans ran)
        exact (changed ⟨rfl,arrived⟩).elim
    have transfer := here live (fun id a eq => net ⟨id,a,eq⟩) (fun file a eq => timer ⟨file,a,eq⟩) lo hi arrived
    cases transfer with
    | idle no atPC => exact (changed ⟨no,atPC⟩).elim
    | next pc ran atPC adj => exact .inl ⟨pc,ran,atPC,adj⟩
    | direct low high branch => exact .inr (relative_source_listed low high (Nat.le_of_lt lo) hi branch)
    | repeated site => exact (single site).elim
    | indirect site => exact (table site).elim
    | continuation word => exact Bool.noConfusion (word.symm.trans saved)

theorem last_relative_arrival (coverage : GateTransferCoverage) {h s w} {target : BitVec 64}
    (inv : Invariant installed h s w) (lo : 0x400000 < target.toNat) (hi : target.toNat < 0x407000)
    (single : target.toNat ∉ ReleasePC.repeatString) (table : target.toNat ∉ indirectTargets)
    (saved : savedContinuation target.toNat = false) (crypto : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ target.toNat)
    (seen : parentAt s target) :
    ∃ pre e idle cursor, h = pre ++ e :: idle ∧ Invariant installed pre e.before cursor ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ parentAt e.after target ∧
      ¬ (parentInstruction e = none ∧ parentAt e.before target) ∧ (∀ x ∈ idle, idleAt x target) ∧
      ((∃ pc, parentInstruction e = some pc ∧ parentAt e.before pc ∧ previousStart target.toNat = some pc.toNat) ∨
       e.before.RIP.toNat ∈ gateDirectSources target.toNat) :=
  last_relative_arrival_on (coverage.prior inv) inv lo hi single table saved crypto seen

set_option maxRecDepth 8192 in
/-- From a reached gate_phase entry alone, recover the last non-idle edge,
the actual source CPU PC 0x400020, and the exact idle suffix at entry. -/
theorem last_gate_phase_source_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (seen : parentAt s 0x4011a0) :
    ∃ pre e idle cursor, h = pre ++ e :: idle ∧ Invariant installed pre e.before cursor ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ parentAt e.after 0x4011a0 ∧
      ¬ (parentInstruction e = none ∧ parentAt e.before 0x4011a0) ∧ (∀ x ∈ idle, idleAt x 0x4011a0) ∧
      e.before.RIP = 0x400020 := by
  obtain ⟨pre,e,idle,c,eq,src,step,pos,changed,quiet,source⟩ := last_relative_arrival_on transfers inv
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) seen
  refine ⟨pre,e,idle,c,eq,src,step,pos,changed,quiet,?_⟩
  rcases source with ⟨pc,_,_,adj⟩ | direct
  · change previousStart 0x4011a0 = some pc.toNat at adj
    rw [show previousStart 0x4011a0 = none by decide +kernel] at adj
    contradiction
  · change e.before.RIP.toNat ∈ gateDirectSources 0x4011a0 at direct
    rw [show gateDirectSources 0x4011a0 = [0x400020] by decide +kernel] at direct
    exact BitVec.toNat_inj.mp (List.mem_singleton.mp direct)

set_option maxRecDepth 8192 in
/-- Recover the true source CPU PC at record_phase without first assuming a
recorded PID-1 instruction. The possible sequential predecessor is excluded
by the semantics of the JMP at 0x40000f. -/
theorem last_record_phase_source_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (seen : parentAt s 0x400014) :
    ∃ pre e idle cursor, h = pre ++ e :: idle ∧ Invariant installed pre e.before cursor ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ parentAt e.after 0x400014 ∧
      ¬ (parentInstruction e = none ∧ parentAt e.before 0x400014) ∧ (∀ x ∈ idle, idleAt x 0x400014) ∧
      e.before.RIP.toNat ∈ [0x400d48,0x400dbe,0x400e45,0x400e9d,0x400eca,0x400fce] := by
  obtain ⟨pre,e,idle,c,eq,src,step,pos,changed,quiet,source⟩ := last_relative_arrival_on transfers inv
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) seen
  refine ⟨pre,e,idle,c,eq,src,step,pos,changed,quiet,?_⟩
  rcases source with ⟨pc,record,_,adj⟩ | direct
  · obtain ⟨i,choice,sel,ip⟩ := parentInstruction_source record
    have prev : previousStart 0x400014 = some 0x40000f := by decide +kernel
    have atJump : e.before.RIP = 0x40000f := ip.trans (BitVec.toNat_inj.mp (Option.some.inj (adj.symm.trans prev)))
    rw [choice] at step
    exact (start_jump_skips_record src.endpoint.refined.machine sel atJump step pos).elim
  · change e.before.RIP.toNat ∈ gateDirectSources 0x400014 at direct
    rw [show gateDirectSources 0x400014 = [0x400d48,0x400dbe,0x400e45,0x400e9d,0x400eca,0x400fce] by decide +kernel] at direct
    exact direct

end ProvableZdr.Gate.Proof.CallSetup
