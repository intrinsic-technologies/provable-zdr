import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputSlotReply
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseConsumption

/-! # The live allocation behind a pipe in descriptor 2 -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Pid1OpenSites Sub.Kept

/-- The successful input-pair reply that took slot 2 and wrote its reader word. -/
def InputTwoStart (g : List Edge) (e : Edge) : Prop :=
  ∃ a, ∃ call : KernelData.PendingSyscall e.before.external pid1,
    e.decision = .reply a ∧ e.before.external.pendingSyscall? pid1 = some call ∧
    Engine.syscallNumber call.entry.context = 293 ∧
    (Engine.syscallArguments call.entry.context).arg1 = 0x451080 ∧ [0x402c16] <+: callSites g ∧
    pid1FdLedger g 2 = none ∧ e.after.regValue .rax = 0 ∧ WordAt e.after 0x451080 2

/-- PID 1 completed close with the descriptor number 2. -/
def ClosesTwo (e : Edge) : Prop :=
  ∃ a, ∃ call : KernelData.PendingSyscall e.before.external pid1,
    e.decision = .reply a ∧ e.before.external.pendingSyscall? pid1 = some call ∧
    Engine.syscallNumber call.entry.context = 3 ∧
    ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = 2

private theorem new_input_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) («slots» : Pid1FdsSlots u)
    (step : Engine.step P s d = .next u es) (old : ModelOpen.NoPipeAt (pid1FdLedger h) 2)
    (live : ¬ ModelOpen.NoPipeAt (pid1FdLedger (h ++ [⟨s,d,u,es⟩])) 2) : InputTwoStart h ⟨s,d,u,es⟩ := by
  cases hit : fdReply ⟨s,d,u,es⟩ with
  | none => rw [pid1FdLedger_snoc_other hit] at live; exact (live old).elim
  | some pair =>
    obtain ⟨⟨a,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
    simp only [fdReply] at hit
    split at hit <;> try contradiction
    obtain ⟨call,pending,known⟩ := Option.bind_eq_some_iff.mp hit
    split at known <;> try contradiction
    rename_i member
    by_cases nr : Engine.syscallNumber call.entry.context = 293
    · rcases pipe2_input_two_of_agreement agree bss inv src «slots» step pending nr old with free | first
      · exact (live free).elim
      · exact ⟨a,call,rfl,pending,nr,first⟩
    · apply False.elim
      apply live
      apply ModelOpen.noPipeAt_reply inv src step pending _ (agree inv src) old
      have ne : (Engine.syscallNumber call.entry.context).toNat ≠ 293 :=
        fun eq => nr (BitVec.eq_of_toNat_eq eq)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
      omega

private theorem not_closed_of_agreement (agree : SourceAgreement) {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (live : ¬ ModelOpen.NoPipeAt (pid1FdLedger (h ++ [⟨s,d,u,es⟩])) 2) : ¬ ClosesTwo ⟨s,d,u,es⟩ := by
  rintro ⟨_,call,rfl,pending,nr,operand⟩
  have free := close_consumed_of_agreement agree inv src step pending nr
  change ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = 2 at operand
  rw [operand] at free
  exact live (fun f _ hit => by rw [free] at hit; cases hit)

/-- Every current pipe in descriptor 2 comes from an input allocation that
wrote 2 to the first word. No later reply closed descriptor 2. -/
theorem input_two_origin_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (live : ¬ ModelOpen.NoPipeAt (pid1FdLedger h) 2) :
    ∃ pre e tail, h = pre ++ e :: tail ∧ InputTwoStart pre e ∧ ∀ x ∈ tail, ¬ ClosesTwo x := by
  let X := fun g (t : KernelState) => Pid1FdsSlots t → ¬ ModelOpen.NoPipeAt (pid1FdLedger g) 2 →
    ∃ pre e tail, g = pre ++ e :: tail ∧ InputTwoStart pre e ∧ ∀ x ∈ tail, ¬ ClosesTwo x
  refine SourceFacts.carried (X := X) ?_ ?_ inv src src.machine.fds.1 live
  · intro _ _ _ _ _ alive
    exact (alive (fun _ _ hit => nomatch hit)).elim
  · intro g t v d u es prior old ih step «slots» pending
    let y : Edge := ⟨t,d,u,es⟩
    by_cases was : ModelOpen.NoPipeAt (pid1FdLedger g) 2
    · exact ⟨g,y,[],rfl,new_input_of_agreement agree bss prior old «slots» step was pending,fun _ no => nomatch no⟩
    · obtain ⟨pre,e,tail,cut,start,held⟩ := ih old.machine.fds.1 was
      refine ⟨pre,e,tail ++ [y],by simp [cut,y],start,?_⟩
      intro x mem
      rcases List.mem_append.mp mem with earlier | last
      · exact held x earlier
      · obtain rfl := List.mem_singleton.mp last
        exact not_closed_of_agreement agree prior old step pending

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
