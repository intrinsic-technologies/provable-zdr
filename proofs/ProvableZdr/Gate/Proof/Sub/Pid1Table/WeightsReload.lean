import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
import ProvableZdr.Gate.Proof.Sub.Pid1Table.StateStoreCensus
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsModelReturn

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census
open Sub.Kept Sub.Pid1FdSources Sub.Pid1OpenSites Pid1Entries.State

/-- Between a known non-two state byte and a later two, LOAD must have executed its store.
The terminal wipe cannot occur in a prefix which subsequently runs outside the pause loop. -/
private theorem load_after_non_two
    (spill : SlotCalls.OutputSpill) (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc))
    {base rest t s w} (iv : Invariant installed (base ++ rest) s w) (src : SourceFacts (base ++ rest) s)
    (walk : DispatcherPath t rest s) (initial : Control.gateByte t stateAddr ≠ some 2)
    (final : Control.gateByte s stateAddr = some 2) (noWipe : ¬ Sub.MTruncate.Wiped (base ++ rest)) :
    ∃ e ∈ rest, OwnRun e ∧ e.before.RIP = 0x400ff9 := by
  induction walk generalizing base with
  | nil => exact (initial final).elim
  | @cons t d u es rest s step allowed following ih =>
    let e : Edge := ⟨t,d,u,es⟩
    by_cases store : OwnRun e ∧ t.RIP = 0x400ff9
    · exact ⟨e,List.mem_cons_self,store⟩
    obtain ⟨_,first⟩ := inv_at iv (pre := base) (tail := rest) rfl
    have facts := src_at src (pre := base) (tail := rest) rfl
    have after : Control.gateByte u stateAddr ≠ some 2 := by
      by_cases gate : ∃ i, d = .run i ∧ Control.selected t ∧ ReleasePC.reached t.RIP.toNat = true
      · obtain ⟨i,rfl,on,reached⟩ := gate
        apply state_two_gate rep first facts on reached _ step initial
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨fun ip => store ⟨⟨i,rfl,on⟩,BitVec.eq_of_toNat_eq ip⟩,
          fun ip => noWipe ⟨e,List.mem_append_right _ List.mem_cons_self,⟨i,rfl⟩,on,BitVec.eq_of_toNat_eq ip⟩⟩
      · exact state_kept_of_gate_steps spill first facts step
          (fun i eq on reached => (gate ⟨i,eq,on,reached⟩).elim) ▸ initial
    obtain ⟨y,mem,hit⟩ := ih (base := base ++ [e]) (by simpa [e] using iv) (by simpa [e] using src)
      after final (by simpa [e] using noWipe)
    exact ⟨y,List.mem_cons_of_mem _ mem,hit⟩

/-- A successful close of fd 2 followed by another WEIGHTS descriptor load forces
the LOAD success instruction to occur after that specific close. -/
theorem load_after_weights_close_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) (spill : SlotCalls.OutputSpill)
    (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc))
    {h s w pre x tail} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x4031cb) (cut : h = pre ++ x :: tail) (close : ClosedSlot 2 x) :
    ∃ e ∈ tail, OwnRun e ∧ e.before.RIP = 0x400ff9 := by
  have site := close_two_before_weights_model_site_of_agreement agree bss spill inv src sel pc cut close
  obtain ⟨g,read,suffix,v,i,split,iv,sf,dec,on,⟨ip,two⟩,quiet⟩ := weights_state_origin inv src sel pc
  rcases compare_history_cuts (cut.symm.trans split) with ⟨m,tailEq,gEq⟩ | ⟨_,same,_⟩ | ⟨m,restEq,_⟩
  · obtain ⟨writer,mem,own,wrPC⟩ := state_store_before_leaving_model_close iv sf on (by rw [ip]; decide) gEq close site
    obtain ⟨a,b,meq⟩ := List.append_of_mem mem
    have wrCut : g = (pre ++ x :: a) ++ writer :: b := by simp [gEq,meq]
    obtain ⟨_,before⟩ := inv_at iv wrCut
    obtain ⟨j,wrDec,active⟩ := own
    have st := step_at iv wrCut
    have walk := (last_segment (wrCut ▸ iv.reached)).2
    have eq : g = ((pre ++ x :: a) ++ [writer]) ++ b := by simpa using wrCut
    obtain ⟨_,after,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) iv sf wrCut
    have three := model_state_three before (src_at sf wrCut) active wrPC (wrDec ▸ st) after.endpoint.refined.machine
    have off := before_wipe iv sf on (by rw [ip]; decide +kernel)
    obtain ⟨e,inside,hit⟩ := load_after_non_two spill rep (eq ▸ iv) (eq ▸ sf) walk (by rw [three]; decide) two (eq ▸ off)
    exact ⟨e,tailEq ▸ List.mem_append_left _ (meq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ inside)),hit⟩
  · subst same
    obtain ⟨_,seen,_⟩ := close
    simp [Edge.call,dec] at seen
  · have mem : x ∈ suffix := restEq ▸ List.mem_append_right _ List.mem_cons_self
    exact (quiet x mem 2 close).elim

end ProvableZdr.Gate.Proof.Sub.Pid1Table
