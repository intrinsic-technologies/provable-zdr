import ProvableZdr.Gate.Proof.Sub.EmitCuts.LoopWindow
import ProvableZdr.Gate.Proof.Sub.EmitCuts.TerminalKeep
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Back

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine Contracts.Attempt Kept Census

theorem keep_phase {g : List Edge} {q : Phase} (phase : (monAt installed g).session.phase = q)
    (term : TermKeep.Term q) (rest : List Edge) (quiet : ∀ x ∈ rest, TermKeep.NoPid1Result x) :
    (monAt installed (g ++ rest)).session.phase = q := by
  induction rest generalizing g with
  | nil => simpa using phase
  | cons e tail ih =>
    have kept := TermKeep.observe_keep (model := installed) (a := monAt installed g)
      (phase ▸ term) (quiet e List.mem_cons_self)
    have next : (monAt installed (g ++ [e])).session.phase = q := by
      rw [monAt_snoc_observe]
      exact kept.2.1.trans phase
    simpa using ih next (fun x hit => quiet x (List.mem_cons_of_mem _ hit))

/-- A completed syscall would have both its issue address and its return address on the row. -/
def quietRange (r : Row) : Bool :=
  Coverage.syscallRows.all fun a => !(r.live ++ r.anchors).any (·.has a.1) ||
    !(r.live ++ r.anchors).any (·.has (a.1 + 2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem window_quiet {r : Row} (check : quietRange r = true)
    {h s w ctx g a rest} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (inside : ∃ p ∈ r.live, onSpan h ctx p) (split : h = g ++ a :: rest)
    (stay : ∀ B y C, rest = B ++ y :: C → ∀ other, Here y.before other →
      ReleasePC.reached other.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (g ++ a :: B) other p) :
    ∀ x ∈ rest, TermKeep.NoPid1Result x := by
  intro x mem c seen who
  cases res : c.result with
  | none => rfl
  | some n =>
    exfalso
    obtain ⟨pre,post,mid⟩ := List.append_of_mem mem
    have whole : h = (g ++ a :: pre) ++ x :: post := by simp [split,mid]
    obtain ⟨_,atX⟩ := inv_split inv whole
    obtain ⟨before,after,issued,vis,_,row,addr⟩ := completed_positions atX (src_prefix src whole)
      (PhaseSrc.reached_link inv.reached whole).2.2 seen who res
    obtain ⟨p,pm,lo,hi,_⟩ := stay pre x post mid _ issued (syscall_fn row).1
    have ret : ∀ a ∈ Coverage.syscallRows, ReleasePC.reached (a.1 + 2) = true := by decide +kernel
    have reached : ReleasePC.reached after.RIP.toNat = true := by
      rw [addr]; exact ret (before.RIP.toNat,c.nr) row
    obtain ⟨t,tm,tlo,thi,_⟩ := after_in_window inv here inside split stay mid (.inl vis) reached
    rw [addr] at tlo thi
    unfold quietRange at check
    have one := List.all_eq_true.mp check (before.RIP.toNat,c.nr) row
    have hit1 : (r.live ++ r.anchors).any (·.has before.RIP.toNat) = true := List.any_eq_true.mpr ⟨p,pm,show p.has before.RIP.toNat = true by simp [Span.has,lo,hi]⟩
    have hit2 : (r.live ++ r.anchors).any (·.has (before.RIP.toNat + 2)) = true := List.any_eq_true.mpr ⟨t,tm,show t.has (before.RIP.toNat+2) = true by simp [Span.has,tlo,thi]⟩
    simp only [Prod.fst,hit1,hit2] at one
    contradiction

/-- The recorded call that supplied RAX at a syscall return instruction. -/
theorem returning_call {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (check : Pid1FdSources.incomingOnly s.RIP.toNat [] = true) :
    ∃ g e rest c task entry, h = g ++ e :: rest ∧
      e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat ∧
      e.call = some c ∧ c.tid = pid1 ∧ c.result = some (s.regValue .rax).toInt ∧
      callSites h = callSites g ∧ ∀ x ∈ rest, TermKeep.NoPid1Result x := by
  obtain ⟨g,e,rest,t,en,v,cut,quiet,found,carry,ctx,shown,idle⟩ :=
    Pid1FdSources.setter_return inv src sel check
  obtain ⟨_,prior⟩ := inv_split inv cut
  have facts := src_prefix src cut
  have addr := (Pid1FdSources.complete_row facts.machine found carry v).2
  rw [← ctx] at addr
  obtain ⟨c,call,who⟩ : ∃ c, e.call = some c ∧ c.tid = pid1 := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨_,hit,held⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryReturn
      ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn.quiet_carries) prior facts
      (PhaseSrc.reached_link inv.reached cut).2.2 found carry (fun c eq who => absent ⟨c,eq,who⟩)
    exact Pid1OpenSites.Kill.not_carries shown hit held
  refine ⟨g,e,rest,c,t,en,cut,found,carry,addr.symm,call,who,Pid1Entries.result_of_visible call who shown,
    cut ▸ Pid1FdSources.callSites_quiet (fun x hx => ?_),?_⟩
  · rcases List.mem_cons.mp hx with rfl | mem
    · exact quiet
    · exact (idle _ mem).2
  · intro x mem other obs parent
    obtain ⟨_,_,hit,held,_⟩ := MTruncate.pid1_record_entry obs parent
    exact (Pid1OpenSites.Kill.not_carries (idle x mem).1 hit held).elim

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
