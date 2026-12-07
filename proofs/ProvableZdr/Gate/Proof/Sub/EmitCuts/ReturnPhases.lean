import ProvableZdr.Gate.Proof.Sub.EmitCuts.FirstOpen
import ProvableZdr.Gate.Proof.Sub.EmitCuts.PhaseWindow
import ProvableZdr.Gate.Proof.Sub.EmitCuts.OpenResultPhase
import ProvableZdr.Gate.Proof.Sub.EmitCuts.TimerResultPhase

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine Contracts.Attempt Kept Census

/-- The two loop states at the saved system calls. A first open has its own boot row. -/
structure AtCalls (h : List Edge) (s : KernelState) : Prop where
  sleep : ∀ ctx, Here s ctx → ctx.RIP.toNat = 0x400349 → [0x400951] <+: callSites h →
    (monAt installed h).session.phase = .retryTruncate
  reopen : ∀ ctx, Here s ctx → ctx.RIP.toNat = 0x4003e6 → [0x400900] <+: callSites h →
    (monAt installed h).session.phase = .truncating

def Earlier (h : List Edge) : Prop := ∀ {g s w}, g.length < h.length →
  Invariant installed g s w → SourceFacts g s → AtCalls g s

theorem Earlier.prefix {h g a rest} (old : Earlier h) (cut : h = g ++ a :: rest) : Earlier g := by
  intro u s w smaller
  exact old (Nat.lt_trans smaller (by simp [cut]))

theorem failed_return {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : Earlier h) (sel : Control.selected s) (pc : s.RIP.toNat = 0x4003e8)
    (stack : [0x4008c9] <+: callSites h ∨ [0x400900] <+: callSites h)
    (neg : (s.regValue .rax).toInt < 0) (notMissing : (s.regValue .rax).toInt ≠ -2) :
    (monAt installed h).session.phase = .retryTruncate := by
  obtain ⟨g,e,rest,c,t,en,cut,found,carry,addr,seen,who,res,chain,quiet⟩ :=
    returning_call inv src sel (by rw [pc]; decide +kernel)
  obtain ⟨_,prior⟩ := inv_split inv cut
  have facts := src_prefix src cut
  have here : Here e.before (Pid1Prov.savedIssueContext en) := .inr ⟨_,_,found,carry,rfl⟩
  have issue : (Pid1Prov.savedIssueContext en).RIP.toNat = 0x4003e6 := by omega
  rw [chain] at stack
  have phase : (monAt installed g).session.phase ≠ .retryTruncate ∧ (monAt installed g).session.phase ≠ .paused := by
    rcases stack with first | again
    · exact first_open_phase prior facts here issue first
    · have ph := (old (by simp [cut]) prior facts).reopen _ here issue again
      simp [ph]
  have after := failed_open_phase prior facts here issue (PhaseSrc.reached_link inv.reached cut).2.2 seen who res
    neg notMissing phase
  simpa [cut] using keep_phase after (Or.inr (Or.inl rfl)) rest quiet

theorem timer_return {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : Earlier h) (sel : Control.selected s) (pc : s.RIP.toNat = 0x40034b)
    (stack : [0x400951] <+: callSites h) :
    (monAt installed h).session.phase = if (s.regValue .rax).toInt = 0 then .truncating else .retryTruncate := by
  obtain ⟨g,e,rest,c,t,en,cut,found,carry,addr,seen,who,res,chain,quiet⟩ :=
    returning_call inv src sel (by rw [pc]; decide +kernel)
  obtain ⟨_,prior⟩ := inv_split inv cut
  have facts := src_prefix src cut
  have here : Here e.before (Pid1Prov.savedIssueContext en) := .inr ⟨_,_,found,carry,rfl⟩
  have issue : (Pid1Prov.savedIssueContext en).RIP.toNat = 0x400349 := by omega
  rw [chain] at stack
  have initial := (old (by simp [cut]) prior facts).sleep _ here issue stack
  have after := timer_result_phase prior facts here issue stack (PhaseSrc.reached_link inv.reached cut).2.2
    seen who res initial
  have terminal : TermKeep.Term (if (s.regValue .rax).toInt = 0 then .truncating else .retryTruncate) := by
    split <;> simp [TermKeep.Term]
  simpa [cut] using keep_phase after terminal rest quiet

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
