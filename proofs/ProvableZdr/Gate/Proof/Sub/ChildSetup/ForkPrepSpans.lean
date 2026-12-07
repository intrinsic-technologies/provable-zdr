import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPrepPath
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Since

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Sub.Kept Pid1FdSources

/-- The measured context is on one of these intervals. The register and stack
parts of the row have already identified the enclosing launch. -/
def PrepOnSpans (spans : List Span) (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true →
    ∃ p ∈ spans, p.has ctx.RIP.toNat = true

private theorem after_all {Q : KernelState → Prop} {s t tail} (path : DispatcherPath s tail t)
    (sources : ∀ e ∈ tail, Q e.before) (last : Q t) : ∀ e ∈ tail, Q e.after := by
  induction path with
  | nil => simp
  | @cons s d u es rest t step allowed path ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · cases path with | nil => exact last | cons => exact sources _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact ih (fun e m => sources e (List.mem_cons_of_mem _ m)) last x later

def PrepSpansQuiet (spans : List Span) : Prop :=
  (∀ p ∈ spans, ∀ row ∈ Coverage.syscallRows, p.has row.1 = false) ∨
  (∀ p ∈ spans, ∀ n ∈ [0x400117,0x400170,0x400234], p.has n = false)

private def prepExitPCs : List Nat := [0x405df7,0x405e01,0x4036db]

/-- A span list that excludes syscall issues or returns, and excludes exits, retains the exact pipe
observations across the corresponding preparation interval. -/
theorem prepKeeps_on_spans {spans : List Span} {h s w g t tail}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = g ++ tail) (path : DispatcherPath t tail s) (stage : Launch.PrepStage g t)
    (quiet : PrepSpansQuiet spans)
    (offExit : ∀ p ∈ spans, ∀ n ∈ [0x405df7,0x405e01,0x4036db], p.has n = false)
    (sources : ∀ e ∈ tail, PrepOnSpans spans e.before) (last : PrepOnSpans spans s) :
    PrepKeeps g h t s := by
  have next := after_all path sources last
  apply prepKeeps_along inv src path cut stage
  · intro e mem sel pc
    have sites : e.after.RIP.toNat ∈ prepExitPCs := by
      simpa [prepExitPCs] using List.mem_map_of_mem (f := BitVec.toNat) pc
    have reaches := (by decide +kernel : ∀ n ∈ prepExitPCs, ReleasePC.reached n = true) _ sites
    obtain ⟨p,on,hit⟩ := next e mem _ (here_capture sel) reaches
    exact Bool.noConfusion ((offExit p on _ sites).symm.trans hit)
  · intro e mem
    rcases quiet with offSys | offRet
    · left
      intro c
      obtain ⟨mid,rest,split⟩ := List.append_of_mem mem
      have full : h = (g ++ mid) ++ e :: rest := by simp [cut,split]
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup c
      have row := PhaseSrc.saved_row (src.past full).1.1 found (.inl phase)
      have reaches := (by decide +kernel : ∀ r ∈ Coverage.syscallRows, ReleasePC.reached r.1 = true) _ row
      obtain ⟨p,on,hit⟩ := sources e mem _ (here_pending c) reaches
      exact Bool.noConfusion ((offSys p on _ row).symm.trans hit)
    · right
      intro sel pc
      let rets : List Nat := [0x400117,0x400170,0x400234]
      have sites : e.after.RIP.toNat ∈ rets := by
        simpa [rets] using List.mem_map_of_mem (f := BitVec.toNat) pc
      have reaches := (by decide +kernel : ∀ n ∈ [0x400117,0x400170,0x400234], ReleasePC.reached n = true) _ sites
      obtain ⟨p,on,hit⟩ := next e mem _ (here_capture sel) reaches
      exact Bool.noConfusion ((offRet p on _ sites).symm.trans hit)

end ProvableZdr.Gate.Proof.Sub.ChildSetup
