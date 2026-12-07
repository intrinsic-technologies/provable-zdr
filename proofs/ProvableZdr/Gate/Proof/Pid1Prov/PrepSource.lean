import ProvableZdr.Gate.Proof.Pid1Prov.PrepEntryEdges
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Proof.Pid1Prov.PrepCloseGuard

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser CryptoBridge CallSetup Census Launch

private theorem sourceStep {h s w d u w' es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w') (machine : MachineInv u)
    (step : Engine.step P s d = .next u es) (prior : PrepInv h s) : PrepInv (h ++ [⟨s,d,u,es⟩]) u := by
  cases prior with
  | withChild tid child nf absent =>
    exact prepIngress_of_source inv src next step nf absent (fun none => by rw [child] at none; cases none)
  | outside child nf absent =>
    exact prepIngress_of_source inv src next step nf (fun ctx vis pc =>
      absent ctx vis ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
        ProvableZdr.Gate.Proof.Launch.mem_allTracked_of_bodyTracked) pc)) (fun _ => absent)
  | inRbxPre child solo nf pre =>
    by_cases run : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := run
      obtain ⟨on,rfl,push,pre' | body⟩ := rbxPre_run_step inv next (selected_of_solo_prep solo) pre step
      all_goals have clean := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
        ProvableZdr.Gate.Proof.Launch.noPrepFrames_of_push_check) nf push
      · have noChild : outstandingChild (h ++ [⟨s,.run i,u,[]⟩]) = none := by rw [outstandingChild_snoc,child]; rfl
        exact .inRbxPre noChild ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
          ProvableZdr.Gate.Proof.Launch.solo_of_selected_noChild) next noChild on) clean pre'
      · exact .inRbxBody clean body
    · obtain ⟨view,nc,keep⟩ := nonrun_solo_silent_prep src.machine solo (fun i eq => run ⟨i,eq⟩) step
      exact .inRbxPre (by rw [outstandingChild_snoc,child]; simp [childAfter,nc]) (solo_of_quietView view solo)
        (nf.of_keep keep) (view.view.cpu ▸ pre)
  | inRbxBody nf body =>
    by_cases run : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := run
      obtain ⟨solo,keep,rfl,body' | ⟨pc,base,sp⟩ | exit₁ | exit₂⟩ := rbxBody_run_step inv body step
      · exact .inRbxBody (nf.of_keep keep) body'
      · exact .inPrep (.of_entry solo (nf.of_keep keep) pc base sp)
      all_goals apply prepOutsideSelected (nf.of_keep keep) (selected_of_solo_prep solo)
      · rw [exit₁]; decide +kernel
      · rw [exit₂]; decide +kernel
    · obtain ⟨view,_,keep⟩ := nonrun_solo_silent_prep src.machine body.solo (fun i eq => run ⟨i,eq⟩) step
      exact .inRbxBody (nf.of_keep keep) (body.of_quietView view)
  | inPrep stage =>
    rcases prepStage_step inv src.machine next machine stage step with st | ⟨clean,on,err⟩ | ⟨solo,clean,pc,cut⟩
    · exact .inPrep st
    · apply prepOutsideSelected clean on
      exact (by decide +kernel : ∀ n ∈ [0x405df7,0x405e01], n ∉ allTrackedPCs) _ (List.mem_map_of_mem (f := BitVec.toNat) err)
    · exact .atClockEntry solo clean pc cut
  | atClockEntry solo nf pc cut =>
    by_cases run : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := run
      obtain ⟨row,_,dst,_⟩ := F4011a0P09.step4036db inv (selected_of_solo_prep solo) pc step
      have active := selected_of_solo_prep solo
      have sel : Control.selected u := ⟨row.current.trans active.1,row.task ▸ active.2⟩
      have clean : NoPrepFrames (h ++ [⟨s,.run i,u,es⟩]) := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
        ProvableZdr.Gate.Proof.Launch.noPrepFrames_of_not_prepCall) nf (fun _ site =>
          (by decide : (0x4036db : BitVec 64).toNat ∉ Launch.prepCallPCs) (pc ▸ site))
      exact prepOutsideSelected clean sel (by change u.RIP = 0x400310 at dst; rw [dst]; decide +kernel)
    · obtain ⟨view,nc,keep⟩ := nonrun_solo_silent_prep src.machine solo (fun i eq => run ⟨i,eq⟩) step
      exact .atClockEntry (solo_of_quietView view solo) (nf.of_keep keep) (view.view.cpu ▸ pc)
        ⟨view.view.cpu ▸ cut.rdi,fun _ found => noNotify_of_machineInv machine found,StartingPost.of_silent next nc view.nsm cut.starting⟩

/-- Induct on this execution. Dispatch and RET use the extra facts archived at
each source. The target machine comes from the next source or the supplied endpoint. -/
theorem prepInv_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : PrepInv h s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => exact (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry ProvableZdr.Gate.Proof.Launch.prepInv_boot) inv
  | @snoc pre t d u es _ step ih =>
    let e : Edge := ⟨t,d,u,es⟩
    obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [e])
    have old : Invariant installed pre t v := by simpa using archive
    obtain ⟨⟨mi,extra⟩,_⟩ := src.past (pre := pre) (x := e) (tail := []) rfl
    have prior : SourceFacts pre t := ⟨mi,extra,fun {p x tail} part =>
      src.past (pre := p) (tail := tail ++ [e]) (by simp [part,e])⟩
    exact sourceStep old prior inv src.machine step (ih old prior)

theorem preparationHistory_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    PreparationHistory h := by
  intro pre e tail cut
  obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [cut])
  have old : Invariant installed pre e.before v := by simpa [cut] using archive
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past cut
  exact prepInv_of_source old ⟨mi,extra,fun {p x rest} split =>
    src.past (pre := p) (tail := rest ++ e :: tail) (by simp [cut,split])⟩

/-- At the actual clock CALL the same history's monitor is starting this attempt. -/
theorem prepClockEntry_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP = 0x4036db) : Launch.DeadlinesEntryCut h s := by
  have ctx := Control.activeContext sel.1 sel.2
  cases prepInv_of_source inv src with
  | withChild _ _ _ none =>
    exact (none _ ctx (by change s.RIP.toNat ∈ Launch.bodyTrackedPCs; rw [ip]; exact List.mem_cons_self)).elim
  | outside _ _ none =>
    exact (none _ ctx (by change s.RIP.toNat ∈ Launch.allTrackedPCs; rw [ip]; exact List.mem_cons_self)).elim
  | inRbxPre _ _ _ facts =>
    have member : s.RIP.toNat ∈ Launch.rbxPrePCs := facts.1
    rw [ip] at member
    exact ((by decide +kernel : (0x4036db : Nat) ∉ Launch.rbxPrePCs) member).elim
  | inRbxBody _ body =>
    have member := body.inPCs
    rw [ip] at member
    exact ((by decide +kernel : (0x4036db : Nat) ∉ Launch.rbxBodyPCs) member).elim
  | inPrep st => exact (st.ne_clock sel ip).elim
  | atClockEntry _ _ _ cut => exact cut

end ProvableZdr.Gate.Proof.Pid1Prov
