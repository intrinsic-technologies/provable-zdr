import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Contracts.CallSetup.LastProtected

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser CallSetup

/-- At an ordinary gate destination, recover the last actual PID-1 instruction,
including through parked contexts. That source is either adjacent or a measured
relative branch. Only the earlier transfers of this execution are needed. -/
theorem lastBranch {h s w} {target : BitVec 64} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (lo : 0x400000 < target.toNat) (hi : target.toNat < 0x407000) (saved : savedContinuation target.toNat = false)
    (single : target.toNat ∉ ReleasePC.repeatString) (table : target.toNat ∉ indirectTargets)
    (crypto : ∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ target.toNat) (here : parentAt s target) :
    ∃ pre e idle v i, h = pre ++ e :: idle ∧ Invariant installed pre e.before v ∧ e.decision = .run i ∧
      Control.selected e.before ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧ parentAt e.after target ∧
      (∀ x ∈ idle, idleAt x target) ∧
      (previousStart target.toNat = some e.before.RIP.toNat ∨ e.before.RIP.toNat ∈ gateDirectSources target.toNat) := by
  have away : target ≠ 0x400000 := fun eq => by rw [eq] at lo; exact (Nat.lt_irrefl _ lo)
  obtain ⟨pre,e,idle,v,split,before,step,dst,changed,quiet,_⟩ := last_arrival inv away here
  cases seen : parentInstruction e with
  | none =>
    have atSrc := (privconst% ProvableZdr.Gate.Proof.MeasuredWrapperEntry ProvableZdr.Gate.Proof.wrapper_idle)
      before (machines e (by simp [split])) step seen saved dst
    exact (changed ⟨seen,atSrc⟩).elim
  | some pred =>
    obtain ⟨i,run,sel,ip⟩ := parentInstruction_source seen
    refine ⟨pre,e,idle,v,i,split,before,run,sel,run ▸ step,dst,quiet,?_⟩
    by_cases live : Control.LiveCrypto pre e.before
    · rcases live_gate_arrival live step dst (Nat.le_of_lt lo) hi with same | ⟨_,_,_,_,_,call⟩
      · rw [same.1] at seen; contradiction
      · exact (crypto _ call.call rfl).elim
    have arrived := past split live (fun _ _ eq => by rw [run] at eq; cases eq)
      (fun _ _ eq => by rw [run] at eq; cases eq) lo hi dst
    cases arrived with
    | idle none _ => rw [none] at seen; contradiction
    | next pc logged _ next _ =>
      have loc := ip.trans (Option.some.inj (seen.symm.trans logged))
      exact .inl (loc ▸ next)
    | direct low high branch => exact .inr (relative_source_listed low high (Nat.le_of_lt lo) hi branch)
    | repeated mem => exact (single mem).elim
    | indirect mem => exact (table mem).elim
    | continuation word => exact Bool.noConfusion (word.symm.trans saved)

end ProvableZdr.Gate.Proof.Census.Prov
