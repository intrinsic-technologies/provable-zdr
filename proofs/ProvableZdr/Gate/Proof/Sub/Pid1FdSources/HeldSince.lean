import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Agree
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Effects

/-! # A ledger slot stays occupied until PID 1 closes that descriptor -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open Sub.Pid1OpenSites Sub.Kept

private theorem same_held {L L' : Ledger} {S : Nat → Prop} {n : Nat}
    (same : Same S L L') (outside : ¬ S n) (old : (L n).isSome = true) : (L' n).isSome = true := by
  obtain ⟨f,slot⟩ := Option.isSome_iff_exists.mp old
  obtain ⟨g,newSlot,_⟩ := (same n outside).2 f slot
  exact Option.isSome_of_eq_some newSlot

private theorem allocated_held {L L' : Ledger} {P v n} (alloc : Allocated P v L L')
    (old : (L n).isSome = true) : (L' n).isSome = true := by
  rcases alloc with ⟨_,_,same⟩ | ⟨fd,_,_,vacant,_,_,_,same⟩
  · exact same_held same not_false old
  · exact same_held same (by rintro rfl; simp [vacant] at old) old

private theorem Effect.held {L L' : Ledger} {nr raw v n} (eff : Effect nr raw v L L')
    (number : nr ∈ [2,3,41,293]) (apart : nr = 3 → (raw.arg1.setWidth 32).toNat ≠ n)
    (old : (L n).isSome = true) : (L' n).isSome = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at number
  rcases number with rfl | rfl | rfl | rfl
  · exact allocated_held (eff.opened rfl) old
  · rcases eff.closed rfl with ⟨_,_,same⟩ | ⟨_,_,same⟩
    · exact same_held same not_false old
    · exact same_held same (Ne.symm (apart rfl)) old
  · exact allocated_held (eff.socketed rfl) old
  · rcases eff.piped rfl with ⟨_,same⟩ | ⟨_,rd,wr,_,_,_,_,r,_,w,_,_,_,_,_,_,_,same⟩
    · exact same_held same not_false old
    · exact same_held same (by rintro (rfl | rfl) <;> simp_all) old

/-- Occupancy survives each reply unless it closes this very slot. -/
theorem held_step_of_agreement (agree : SourceAgreement) {h s w d u es n} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (avoid : ∀ call : KernelData.PendingSyscall s.external pid1,
      Engine.syscallNumber call.entry.context = 3 → ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat ≠ n)
    (old : (pid1FdLedger h n).isSome = true) :
    (pid1FdLedger (h ++ [⟨s,d,u,es⟩]) n).isSome = true := by
  cases hit : fdReply ⟨s,d,u,es⟩ with
  | none => rwa [pid1FdLedger_snoc_other hit]
  | some pair =>
    obtain ⟨ref,_,_,_,_,_,_,_,eff⟩ := fdReply_effect inv src.machine step hit (agree inv src)
    obtain ⟨⟨a,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
    simp only [fdReply] at hit
    split at hit <;> try contradiction
    obtain ⟨call,_,listed⟩ := Option.bind_eq_some_iff.mp hit
    split at listed <;> try contradiction
    have eq := Task.Phase.syscall.inj ((Cleanup.phase_of_pending ref).symm.trans (Cleanup.phase_of_pending call))
    exact eff.held (by rw [eq]; assumption) (fun num => avoid ref (BitVec.eq_of_toNat_eq num)) old

/-- Apply the single-step fact to an arbitrary suffix of a reached history. -/
theorem held_since_of_agreement (agree : SourceAgreement) {base rest : List Edge} {s w n}
    (inv : Invariant installed (base ++ rest) s w) (src : SourceFacts (base ++ rest) s)
    (old : (pid1FdLedger base n).isSome = true)
    (avoid : ∀ pre x post, rest = pre ++ x :: post → ∀ call : KernelData.PendingSyscall x.before.external pid1,
      Engine.syscallNumber call.entry.context = 3 → ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat ≠ n) :
    (pid1FdLedger (base ++ rest) n).isSome = true := by
  induction rest generalizing base with
  | nil => simpa using old
  | cons x tail ih =>
    obtain ⟨v,before⟩ := inv_at inv (pre := base) (x := x) (tail := tail) rfl
    have source := src_at src (pre := base) (x := x) (tail := tail) rfl
    have step := step_at inv (pre := base) (x := x) (tail := tail) rfl
    have next := held_step_of_agreement agree before source step (avoid [] x tail rfl) old
    have split : base ++ x :: tail = (base ++ [x]) ++ tail := by simp
    rw [split] at inv src ⊢
    exact ih inv src next (fun pre y post split => avoid (x :: pre) y post (by simp [split]))

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
