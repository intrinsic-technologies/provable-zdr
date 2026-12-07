import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadInputs
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadCursor

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept CallSetup

private def returnToCreate : Row where
  anchors := [.at 0x4057f5 [0x400020,0x400fce]]
  live := [⟨0x400fd3,0x400fe5,[]⟩,⟨0x400047,0x400082,[0x40003e,0x400fce]⟩,
    ⟨0x400025,0x400046,[0x400fce]⟩,⟨0x4003b0,0x4003c8,[0x400fdc]⟩]
  bytes := [(0x451060,0x451080),(0x4510a0,0x4510b0)]

set_option maxRecDepth 65536 in
private theorem closed : returnToCreate.closed = true := by kept_closed returnToCreate

private theorem calls (p : Span) (member : p ∈ returnToCreate.live) : CallMisses returnToCreate p := by
  have only {s task entry} {h : List Edge} (mi : MachineInv s) (found : s.external.task? pid1 = some task)
      (held : Coverage.Carries task.phase entry) (live : onSpan h (Pid1Prov.savedIssueContext entry) p) :
      (Engine.syscallNumber entry.context).toNat = 2 := by
    have rows : returnToCreate.live.all (fun q => Coverage.syscallRows.all (fun r =>
        !q.has r.1 || decide (r.2 = 2))) = true := by decide +kernel
    have check := List.all_eq_true.mp (List.all_eq_true.mp rows _ member) _ (PhaseSrc.saved_row mi found held)
    rw [Bool.or_eq_true] at check
    rcases check with off | hit
    · exact (PhaseSrc.not_has (by simpa only [Bool.not_eq_true'] using off) live.1 live.2.1).elim
    · exact of_decide_eq_true hit
  exact {
    pending := fun _ parts call on => by
      obtain ⟨_,found,ph⟩ := pendingSyscall_lookup call
      simp [AvoidRel.SyscallWriteDisjoint,only parts.machine found (.inl ph) on]
    blocked := fun _ parts t en wt found ph on => parts.stop.pid1_blocked_write_disjoint found ph (by
      simp [AvoidRel.SyscallWriteDisjoint,only parts.machine found (.inr (.inl ⟨wt,ph⟩)) on])
    crypto := fun _ _ call on => (PhaseSrc.crypto_off
      (List.all_eq_true.mp (show returnToCreate.live.all PhaseSrc.noCrypto = true by decide +kernel) p member) call on).elim }

/-- The record teardown and a possible creating-open retry preserve all 48 output bytes from
the LOAD arm's return in gate_phase to its creating CALL in gate_main. -/
theorem key_return_at_call {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400fdc) :
    ∃ pre e tail v, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧ Control.selected e.before ∧
      e.before.RIP = 0x4057f5 ∧ [0x400020,0x400fce] <+: callSites pre ∧
      (∀ a, (0x451060 ≤ a ∧ a < 0x451080 ∨ 0x4510a0 ≤ a ∧ a < 0x4510b0) →
        Control.gateByte s a = Control.gateByte e.before a) ∧
      ∀ x ∈ tail, Control.selected x.before → x.before.RIP ≠ 0x400fb8 := by
  obtain ⟨pre,e,_,tail,i,cut,prior,dec,on,anchor,_,bytes,stay,_⟩ := Row.holds_of_parts returnToCreate closed
    (by simp [returnToCreate]) calls (by simp [returnToCreate]) inv (parts_of_src src) (past_of_src src) _ (here_capture sel)
    ⟨⟨0x400fd3,0x400fe5,[]⟩,by decide,by change 0x400fd3 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400fe5; rw [pc]; decide,List.nil_prefix⟩
  rcases anchor with ⟨_,a,mem,lo,hi,chain⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x4057f5 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have ext := (gate_ret_step prior.endpoint.refined.machine on (by rw [ip]; decide) (by rw [ip]; decide)
      (by rw [ip]; decide +kernel) (PhaseSrc.anchor_step inv cut dec)).2.2
    refine ⟨pre,e,tail,_,cut,prior,on,ip,chain,?_,?_⟩
    · intro a zone
      have range : returnToCreate.Q a := by
        rcases zone with z | z
        · exact ⟨(0x451060,0x451080),by decide,z⟩
        · exact ⟨(0x4510a0,0x4510b0),by decide,z⟩
      exact (bytes a range).trans (by simp only [Control.gateByte,ext])
    · intro x member active marker
      obtain ⟨before,after,eq⟩ := List.append_of_mem member
      have actual := stay before x after eq _ (here_capture active) (by change ReleasePC.reached x.before.RIP.toNat = true; rw [marker]; decide +kernel)
      exact not_on_of_all (L := returnToCreate.live ++ returnToCreate.anchors) (pc := 0x400fb8)
        (by decide) (congrArg BitVec.toNat marker) actual
  · simp [returnToCreate] at bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
