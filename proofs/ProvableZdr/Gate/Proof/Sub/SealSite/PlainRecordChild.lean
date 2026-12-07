import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRecordStores
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRecordOperands
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuterCalls

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Sub.Kept Pid1Entries.Phase

private theorem record_call_bounds (source : ReachedSource) {h s w task en p}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some task)
    (saved : Pid1OpenSites.Launch.Saved task.phase en) (member : p ∈ RecA.live)
    (on : onSpan h (Pid1Prov.savedIssueContext en) p) : Extra.CallWriteBounds RecA.Q s en := by
  have src := source inv
  have carries : Coverage.Carries task.phase en := saved.elim Or.inl (fun b => .inr (.inl b))
  have row := saved_row src.machine found carries
  let pc := (Pid1Prov.savedIssueContext en).RIP.toNat
  let nr := (Engine.syscallNumber en.context).toNat
  have table : ∀ p ∈ RecA.live, ∀ q ∈ Coverage.syscallRows, p.has q.1 = true →
      q.2 = 3 ∨ q.2 = 57 ∨ q.2 = 62 ∨
      (q = (0x4000ce,0) ∧ (p.chain = [0x4038d7] ∨ p.chain = [0x403954])) ∨
      (q = (0x400270,61) ∧ p.chain = [0x403895]) ∨ (q = (0x400349,230) ∧ p.chain = [0x403849]) := by
    decide +kernel
  have inside : p.has pc = true := Bool.and_eq_true_iff.mpr ⟨decide_eq_true on.1,decide_eq_true on.2.1⟩
  have cases := table p member (pc,nr) row inside
  obtain ⟨pre,t,v,ia,sel,ip,stack,args⟩ := savedIssueForRow inv src ⟨task,found,saved⟩
  have chain : p.chain <+: callSites pre := stack ▸ on.2.2
  unfold Extra.CallWriteBounds AvoidRel.SyscallWriteDisjoint
  dsimp only [nr] at cases
  rcases cases with close | fork | kill | ⟨read,ch⟩ | ⟨wait,ch⟩ | ⟨sleep,ch⟩
  · rw [close]; trivial
  · rw [fork]
    intro all
    have := record_start (r := RecA) rfl (all 0); omega
  · rw [kill]; trivial
  · obtain ⟨site,num⟩ := Prod.mk.inj read
    have where_ := ip.trans (BitVec.eq_of_toNat_eq site : (Pid1Prov.savedIssueContext en).RIP = 0x4000ce)
    have operands := scratchReadOperands ia (source ia) sel where_ (ch.elim (fun a => .inl (a ▸ chain)) (fun b => .inr (b ▸ chain)))
    rw [num,args]
    change _ + min _ _ ≤ 2^64 ∧ ∀ i < _, ¬ RecA.Q (_ + i)
    rw [operands.1]
    have bound := operands.2
    constructor
    · have := Nat.min_le_left (Engine.syscallArguments (ThreadContext.capture t)).arg3.toNat Syscalls.Files.maxRwCount
      change 0x447bb0 + _ ≤ 2^64; omega
    · intro i small q
      have := record_start (r := RecA) rfl q
      change 0x5510f1 ≤ 0x447bb0 + i at this; omega
  · obtain ⟨site,num⟩ := Prod.mk.inj wait
    have where_ := ip.trans (BitVec.eq_of_toNat_eq site : (Pid1Prov.savedIssueContext en).RIP = 0x400270)
    have arg := childWaitOperand ia (source ia) sel where_ (ch ▸ chain)
    have regs := (Sub.Pid1Stack.measured_of_carries src.machine found carries).choose_spec.2.1
    have usage := (regs.wait num).2
    rw [num]
    refine ⟨.inr ?_,.inl usage⟩
    intro i small q
    rw [args,arg] at q
    have := record_start (r := RecA) rfl q
    change 0x5510f1 ≤ 0x447bb0 + i at this; omega
  · obtain ⟨site,num⟩ := Prod.mk.inj sleep
    have where_ := ip.trans (BitVec.eq_of_toNat_eq site : (Pid1Prov.savedIssueContext en).RIP = 0x400349)
    rw [num]
    exact Or.inr (.inl (args ▸ childSleepRemainder ia (source ia) sel where_ (ch ▸ chain)))

/-- All saved calls from the child preparation and marker drain miss the plaintext record. -/
theorem recA_calls (source : ReachedSource) : ∀ p ∈ RecA.live, CallMisses RecA p := by
  intro p member
  have crypto : RecA.live.all noCrypto = true := by decide +kernel
  refine ⟨?_,?_,fun _ _ call on => (crypto_off (List.all_eq_true.mp crypto p member) call on).elim⟩
  · intro h s w inv parts call on
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact record_call_bounds source inv found (.inl phase) member on
  · intro h s w inv parts task en wait found phase on
    exact parts.stop.pid1_blocked_write_disjoint found phase
      (record_call_bounds source inv found (.inr ⟨wait,phase⟩) member on)

/-- The unstarted plaintext remains in memory until Path B starts, and all the way
through EOF on the marker arm. -/
theorem recA_holds (source : ReachedSource) : RowHolds RecA := fun inv =>
  Row.holds_src RecA RecA_closed (recA_stores source) (recA_calls source) (by simp [RecA]) inv (source inv)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
