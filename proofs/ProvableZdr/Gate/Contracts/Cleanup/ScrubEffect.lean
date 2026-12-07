import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Contracts.Cleanup.ScrubMachine
import ProvableZdr.Gate.Contracts.Cleanup.ScrubEdge
import ProvableZdr.Gate.Contracts.Cleanup.ScrubCuts

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Control

private theorem site_after {h s u} (d : Decision) (es : List Event)
    (active : selected u) (here : u.RIP = 0x4000a7 ∨ u.RIP = 0x4000a9) :
    siteAt (h ++ [⟨s,d,u,es⟩]) u = siteAt h s := by
  have none : enterSite u = none := by
    rcases here with pc | pc <;> simp only [enterSite,active.1,active.2,pc] <;> rfl
  simp only [siteAt,none,Option.getD_none,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem wire_at_scrub {h u w} (site : siteAt h u = .cleanup)
    (here : u.RIP = 0x4000a7 ∨ u.RIP = 0x4000a9) : WireRefinement installed h u w := by
  have readSite : siteAt h u ≠ .readFrame := by simp [site]
  have writeSite : ¬ (siteAt h u).writes := by simp [site,Site.writes]
  constructor
  · intro header _ pos
    cases header <;> rcases here with pc | pc <;> rw [pc] at pos <;>
      exact (of_decide_eq_false (by decide) pos).elim
  · intro _ _ _ _ _ read
    exact (readSite read).elim
  · intro _ pos
    rcases here with pc | pc <;> rw [pc] at pos <;>
      exact (of_decide_eq_false (by decide) pos).elim
  · intro _ _ _ _ _ send
    exact (writeSite send).elim
  · intro _ read; exact (readSite read).elim
  · intro _ send; exact (writeSite send).elim
  · intro _ read; exact (readSite read).elim
  · intro _ send; exact (writeSite send).elim
  · intro _ lo _
    rcases here with pc | pc <;> rw [pc] at lo <;> exact (of_decide_eq_false (by decide) lo).elim
  · intro _ atSite
    rw [site] at atSite
    exact (of_decide_eq_false (by decide) atSite).elim

/-- A terminal REP iteration preserves the attempt history using its actual
byte-store frame. Both successor PCs satisfy the child lifetime bound. The
wire plan is unchanged and the gate appends no NSM request. -/
theorem terminal_scrub_effect {h s w u} (inv : Invariant installed h s w)
    (active : selected s) (pc : s.RIP = 0x4000a7) (site : siteAt h s = .cleanup) (i : StepInputs)
    (step : Engine.step P s (.run i) = .next u []) :
    let e := Edge.mk s (.run i) u []
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  intro e
  obtain ⟨n,v,_,_,run,ip,_,_,_,_,_,store,_⟩ := terminal_scrub_iteration inv active pc i
  cases (Step.Result.next.inj (run.symm.trans step)).1
  obtain ⟨v,edgeStep,edge,log⟩ := terminal_scrub_edge inv active pc i
  cases (Step.Result.next.inj (edgeStep.symm.trans step)).1
  have cuts := terminal_scrub_cuts inv active pc i step
  have machine := terminal_scrub_machine inv active pc i step
  have sites : u.RIP = 0x4000a7 ∨ u.RIP = 0x4000a9 := by rw [ip]; split <;> simp
  rw [Memory.writeByte_eq] at store
  have user : selected u := ⟨by rw [store]; exact active.1,by rw [store]; exact active.2⟩
  have wire : WireRefinement installed (h ++ [e]) u w :=
    wire_at_scrub ((site_after _ _ user sites).trans site) sites
  have attempts := Successor.attempts_run_backing (i := i) inv active.1 store
  have lifetime : ChildLifetime (h ++ [e]) u := by
    apply inv.endpoint.refined.lifetime.advance (e := e) rfl
    · intro t ht; change t ∈ u.external.tasks at ht; rwa [store] at ht
    · intro p hp; change p ∈ u.external.processes at hp; rwa [store] at hp
    · intro _ _ _ _
      change ChildWindow u.RIP.toNat
      rcases sites with pc | pc <;> rw [pc] <;> decide
  have refined : Refinement installed (h ++ [e]) u w :=
    ⟨fun _ => wire,attempts,machine,cuts.2.1,lifetime⟩
  have silent := nsm_silent (e := e) log
  have empty : e.events = [] := rfl
  have call : e.call = none := rfl
  have observed (a : Monitor) : observe installed a e = a := by
    simp [observe,call,empty,silent,Id.run,bind,pure,forIn]; rfl
  have valid : (monAt installed (h ++ [e])).valid = true := by
    simpa [monAt,monitor,List.foldl_append,observed] using inv.endpoint.monitor
  have quiet : Pid1SignalsQuiet u.external := inv.endpoint.pid1Quiet.of_tables (by rw [store]) (by rw [store])
  have parent := inv.endpoint.pid1Process.of_tables (k := s.external) (u := u.external)
    (by rw [store]) (by rw [store]) (by rw [store]) (by rw [store])
  have safe : VM.NoKvm u.external := by rw [store]; exact ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩
  have facts : ChildFacts h w e := ⟨.other rfl log,by simp [call],edge,valid,cuts.1,cuts.2.2,
    refined,quiet,parent,safe⟩
  refine ⟨child_effect inv facts,?_,congrArg Prod.fst silent⟩
  simp [planned,framesAt,sessionFrames,vsockOut,empty]

/-- Every input at the measured REP instruction accepts one empty-event step,
including the last store that falls through to the pause sequence. -/
theorem terminal_scrub_run_effect {h s w} (inv : Invariant installed h s w)
    (active : selected s) (pc : s.RIP = 0x4000a7) (site : siteAt h s = .cleanup) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  obtain ⟨_,u,_,_,step,_⟩ := terminal_scrub_iteration inv active pc i
  exact ⟨u,step,terminal_scrub_effect inv active pc site i step⟩

end ProvableZdr.Gate.Proof.Cleanup
