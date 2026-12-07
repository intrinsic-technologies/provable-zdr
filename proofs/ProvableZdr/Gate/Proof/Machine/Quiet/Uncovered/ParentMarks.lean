import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadReturn
import ProvableZdr.Gate.Contracts.Wire.ChallengeBoundary

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude Pid1Entries Sub.Kept

/-- The read-section walk at an actual successor requires only its source and archive. -/
theorem read_walk_next {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) : Walk (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨sk,walk,waits⟩ := read_trace inv src
  refine ((privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameTrace
    ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary.trace_step) inv (parts_of_src src) src.extra.session
    ?_ sk walk waits step).2.1
  intro pre e tail split
  have atSource := src_prefix src split
  exact ⟨parts_of_src atSource, atSource.extra.session⟩

/-- At a site marker outside the wire instructions, the attestation is the only live wire field. -/
theorem mark_only {h s w} (on : Control.selected s) (pc : s.RIP.toNat ∈
    [ReleasePC.readFrame,ReleasePC.attest,ReleasePC.document] ++ ReleasePC.failHeaders)
    (held : ∀ key, siteAt h s ∈ Successor.keySites →
      ((monAt installed h).session.phase = .load key ∨
        ∃ f, (monAt installed h).session.phase = .sending f (.load key)) →
      AttestedKey installed h s key) : WireRefinement installed h s w := by
  have ⟨hd,bd,fw,rd,wr,ret,send,record⟩ := (show ∀ n ∈ [ReleasePC.readFrame,ReleasePC.attest,
    ReleasePC.document] ++ ReleasePC.failHeaders, n ∉ [ReleasePC.headerLoop,ReleasePC.headerRead] ∧
    n ∉ [ReleasePC.bodyLoop, ReleasePC.bodyRead] ∧ n ∉ ReleasePC.frameWrites ∧
    n ∉ ReleasePC.readWrapper ∧ n ∉ ReleasePC.writeWrapper ∧ n ∉ ReleasePC.readRet :: ReleasePC.readChecks ∧
    n ∉ ReleasePC.writeRet :: ReleasePC.writeChecks ∧ ¬(ReleasePC.recordScrub ≤ n ∧ n ≤ ReleasePC.recordBack)
    by decide) _ pc
  constructor
  · intro header _ cut; cases header
    · exact (bd cut).elim
    · exact (hd cut).elim
  · intro d v ev c _ _ called pid; exact (Successor.user_no_call on called pid).elim
  · exact fun _ cut => (fw cut).elim
  · intro d v ev c _ _ called pid; exact (Successor.user_no_call on called pid).elim
  · exact fun _ _ cut => (rd cut).elim
  · exact fun _ _ cut => (wr cut).elim
  · exact fun _ _ cut => (ret cut).elim
  · exact fun _ _ cut => (send cut).elim
  · exact fun _ lo hi => (record ⟨lo,hi⟩).elim
  · exact held

/-- The ATTEST marker begins the first draw for the challenge in the completed header. -/
theorem attest_drawing {h s} (walk : Walk h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400d32) :
    ∃ body, (monAt installed h).session.phase = .drawing body 0 := by
  have vis := walk.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat _ _ _ at vis
  rw [pc] at vis
  change ArrivalAt 1 0 _ _ _ ∧ _ at vis
  obtain ⟨h0,s0,w0,body,since,valid,session,_,_,state⟩ := vis.1
  have state0 : Control.gateByte s0 0x5510e0 = some 0 :=
    (since.static _ (.inr ⟨by decide,by decide⟩)).symm.trans state
  have start : (monAt installed h0).session.phase = .attest := by
    have stored := since.record
    cases ph : (monAt installed h0).session.phase <;> rw [ph] at stored <;> simp only [RecordMemory] at stored
    case load => exact absurd ((stateByte stored.1).symm.trans state0) (by decide)
    case weights => exact absurd ((stateByte stored.1).symm.trans state0) (by decide)
    case ready => exact absurd ((stateByte stored.1).symm.trans state0) (by decide)
  have size : body.size = 32 := by rw [start] at valid; simpa [lengthOk] using valid
  exact ⟨body, by rw [session.1]; exact (Contracts.Wire.complete_challenge start size).2⟩

/-- Consuming a valid challenge in state zero enters the draw phase at ATTEST. -/
theorem attest_entry {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (run : Engine.step P s (.run i) = .next u es) (on : Control.selected u) (pc : u.RIP = 0x400d32) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  apply mark_only on (by rw [pc]; decide)
  intro key _ phase
  obtain ⟨_,draw⟩ := attest_drawing (read_walk_next inv src run) on pc
  rw [draw] at phase
  rcases phase with bad | ⟨_,bad⟩ <;> cases bad

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
