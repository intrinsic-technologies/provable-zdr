import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitKindsCore
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Close

/-! # The numbers a launch retry can carry: per-state form

`RetryNumbers.lean` with the per-state inputs of `blocked_induction_when` (`BlockedQ`), and its
source-facts instances `close_kill_not_blocked_src` and `retry_numbers_src`. `RetryNumbers.lean`
keeps the main proof's statements. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts

/-- Neither close nor kill can park its caller. In particular a retry cannot have inherited
one of these entries from an earlier launch or cleanup edge. Per-state inputs from `BlockedQ Q`. -/
theorem close_kill_not_blocked_when {Q : List Edge → KernelState → Prop} (facts : BlockedQ Q)
    {h s w t en wait n} (number : n = (3 : BitVec 64) ∨ n = 62)
    (inv : Invariant installed h s w) (q : Q h s) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked en wait) (nr : Engine.syscallNumber en.context = n) : False := by
  apply blocked_induction_when (property := fun _ => False) facts _ _ inv q found phase nr
  · intro h s w a u es t en wait _ src mi current step found phase nr
    obtain ⟨old,hit,pending | ⟨_,prior⟩ | ⟨_,intr⟩⟩ := Wire.carried_before_block (Pid1Phase.reply src mi step) found phase
    · obtain ⟨p,atCall,_,eq⟩ := pendingSyscall?_of current hit pending
      obtain ⟨r,dispatch,finish⟩ := Attempt.reply_exec atCall (mi.seccomp _ _ (Attempt.ref_task p).1) step
      have init := (Fields.Pid1.replyHandler src mi p atCall dispatch).1
      have returns : ∃ v, r.outcome = .returns v := by
        have num := (congrArg (fun entry : SyscallEntry => Engine.syscallNumber entry.context) eq).trans nr
        rcases number with close | kill
        · rw [num,close] at dispatch
          have route : catalog.lookup 3 = some (Handler.returning fun raw => LinuxUser.Syscalls.Files.Close.execute (.decode raw)) := rfl
          obtain ⟨v,_,_,ret,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.HandlerWalks.Close ProvableZdr.Gate.Proof.Sub.HandlerWalks.returning_body) route dispatch
          exact ⟨v,ret⟩
        · have k := num.trans kill
          rw [k] at dispatch
          have route : catalog.lookup 62 = some Kill.execute := rfl
          obtain ⟨last,body,_,_⟩ := Cleanup.OpenEvents.dispatch_outcome_frame route dispatch
          exact (Nsm.kill_body src p (congrArg BitVec.toNat k) body).1
      obtain ⟨_,ret⟩ := returns
      have user := (Cleanup.completed_reply_value ret (fun _ h => init.quiet.not_pending h) finish).1
      simp [found,phase] at user
    · obtain ⟨_,procs⟩ := mi.procs
      exact Procs.blocked_off_current procs.tasks hit prior current
    · exact mi.pid1Ctx.not_interrupted hit intr
  · intro h s w a u es t en wait _ src mi step found phase ih
    obtain ⟨old,hit,held⟩ := Wire.carried_before_block (Pid1Phase.resume src mi step) found phase
    have was : ∃ e reason, old.phase = .blocked e reason := by
      apply Classical.byContradiction
      intro absent
      rw [VM.engine_resume_notBlocked pid1 a (fun task row en reason parked => by
        cases Option.some.inj (row.symm.trans hit)
        exact absent ⟨en,reason,parked⟩)] at step
      contradiction
    obtain ⟨_,_,parked⟩ := was
    rcases held with p | ⟨reason,p⟩ | ⟨_,p⟩
    · rw [parked] at p; contradiction
    · exact ih hit p
    · rw [parked] at p; contradiction

/-- Of the six post-fork numbers, only scalar read, wait4 and clock_nanosleep can retry. -/
theorem retry_numbers_when {Q : List Edge → KernelState → Prop} (facts : BlockedQ Q)
    {h s w d u es c} (inv : Invariant installed h s w) (q : Q h s)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (numbers : c.nr ∈ [0,3,57,61,62,230]) :
    ∀ tid a, d = .resume tid a → c.nr ∈ [0,61,230] := by
  intro tid a dec
  obtain ⟨id,t,en,wait,found,phase,num,_,_⟩ := Attempt.call_resume dec call
  cases id.symm.trans who
  simp only [List.mem_cons,List.not_mem_nil,or_false] at numbers ⊢
  rcases numbers with n | n | n | n | n | n
  · exact .inl n
  · exact (close_kill_not_blocked_when facts (.inl rfl) inv q found phase (BitVec.eq_of_toNat_eq (num.symm.trans n))).elim
  · exact ((facts.machine q).pid1Ctx.blocked_number found phase (num.symm.trans n)).elim
  · exact .inr (.inl n)
  · exact (close_kill_not_blocked_when facts (.inr rfl) inv q found phase (BitVec.eq_of_toNat_eq (num.symm.trans n))).elim
  · exact .inr (.inr n)

/-- `retry_numbers` at a state with source facts. -/
theorem retry_numbers_src {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (numbers : c.nr ∈ [0,3,57,61,62,230]) :
    ∀ tid a, d = .resume tid a → c.nr ∈ [0,61,230] :=
  retry_numbers_when BlockedQ.src inv src call who numbers

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
