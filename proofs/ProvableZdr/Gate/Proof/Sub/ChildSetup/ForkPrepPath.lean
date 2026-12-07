import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPrepQuiet

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CryptoBridge CallSetup Launch

private theorem solo_unless_pending {h s} (stage : PrepStage h s)
    (absent : ∀ _ : KernelData.PendingSyscall s.external pid1, False) : Solo pid1 s := by
  have no {P : KernelData.PendingSyscall s.external pid1 → Prop} (call : ∃ c, P c) : Solo pid1 s := by
    obtain ⟨c,_⟩ := call
    exact (absent c).elim
  cases stage with
  | pipes p =>
    cases p <;> first | assumption | skip
    case inPipe2Pending _ _ pending _ => exact no pending.call
  | inWritePending _ data =>
    obtain ⟨_,_,_,_,pending⟩ := data
    exact no pending.call
  | inClosePending _ data =>
    obtain ⟨_,_,_,pending⟩ := data
    exact no pending.call
  | format st => cases st with | f1 st => exact st.solo | f2 st => exact st.solo
  | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact st.solo
  | _ => assumption

/-- The preparation monitor and every pipe description and queue are retained
on a path with no completed preparation syscall. The source census can exclude
a pending syscall or the successor census can exclude the wrapper returns. -/
theorem prepKeeps_along {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    {pre s tail} (path : DispatcherPath s tail t) (cut : h = pre ++ tail)
    (stage : PrepStage pre s)
    (inside : ∀ e ∈ tail, Control.selected e.after →
      e.after.RIP ∉ ([0x405df7,0x405e01,0x4036db] : List (BitVec 64)))
    (quiet : ∀ e ∈ tail, (∀ _ : KernelData.PendingSyscall e.before.external pid1, False) ∨
      (Control.selected e.after → e.after.RIP ∉ ([0x400117,0x400170,0x400234] : List (BitVec 64)))) :
    PrepKeeps pre h s t := by
  induction path generalizing pre with
  | nil => simpa [cut] using PrepKeeps.refl pre _
  | @cons s d u es rest t step _ path ih =>
    let e : Edge := ⟨s,d,u,es⟩
    have split : h = pre ++ e :: rest := cut
    obtain ⟨_,before⟩ := Pid1FdSources.inv_at inv split
    have source := Pid1FdSources.src_at src split
    obtain ⟨_,after,atNext⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src split
    have keep : PrepKeeps pre (pre ++ [e]) s u := by
      rcases quiet e List.mem_cons_self with absent | off
      · exact PrepKeeps.solo before source.machine after (solo_unless_pending stage absent) step
      · exact prepKeeps_of_no_return before source.machine after atNext.machine stage step off
    have next : PrepStage (pre ++ [e]) u := by
      rcases prepStage_step before source.machine after atNext.machine stage step with next | ⟨_,sel,exit⟩ | ⟨solo,_,pc,_⟩
      · exact next
      · rcases List.mem_cons.mp exit with one | two
        · exact (inside e List.mem_cons_self sel (by change u.RIP ∈ _; rw [one]; decide)).elim
        · have pc := List.mem_singleton.mp two
          exact (inside e List.mem_cons_self sel (by change u.RIP ∈ _; rw [pc]; decide)).elim
      · exact (inside e List.mem_cons_self (selected_of_solo_prep solo) (by change u.RIP ∈ _; rw [pc]; decide)).elim
    have tailCut : h = (pre ++ [e]) ++ rest := by simpa [List.append_assoc] using split
    exact keep.trans (ih inv src tailCut next (fun x m => inside x (List.mem_cons_of_mem _ m))
      (fun x m => quiet x (List.mem_cons_of_mem _ m)))

end ProvableZdr.Gate.Proof.Sub.ChildSetup
