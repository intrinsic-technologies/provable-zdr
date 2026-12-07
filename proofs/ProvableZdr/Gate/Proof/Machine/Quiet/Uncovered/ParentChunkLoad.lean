import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentChunkStep
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentPhaseScalar

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUserPrelude Pid1Entries Sub.Kept Contracts.Reply

/-- The unique increment lies outside the ATTEST path. Its other callers have all
passed the last record point at which the monitor can still request LOAD. -/
theorem past_load_at_increment {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x403216) : PastLoad h := by
  have later {n : Nat} (chain : [0x400020,n] <+: callSites h) (done : afterLoadPC n = true) : PastLoad h :=
    past_load_under_main inv src (chain.subset (by simp)) done
  rcases Transfer.chain_of_phase inv src sel (by rw [pc]; decide +kernel) (by rw [pc]; decide) with ⟨k,chain⟩ | chain
  · have alternatives : ∀ k : Fin 5, (Transfer.leg k).2.2 = 0x400d48 ∨ afterLoadPC (Transfer.leg k).2.2 = true := by decide
    rcases alternatives k with matchPC | done
    · rw [matchPC] at chain
      apply False.elim
      apply Attest.arms_row_never inv (parts_of_src src) (past_of_src src) (.inl (Control.activeContext sel.1 sel.2))
      exact ⟨⟨0x4030e0,0x40398b,[0x400020,0x400d48]⟩,by decide,
        by change 0x4030e0 ≤ s.RIP.toNat; rw [pc]; decide,
        by change s.RIP.toNat ≤ 0x40398b; rw [pc]; decide,chain⟩
    · exact later chain done
  · exact later chain (by decide)

/-- A LOAD record point still has the initial index. Its source facts are needed only
at earlier edges, which lets an arm use the archived record point from the read walk. -/
theorem zero_at_load {h s w key a} (inv : Invariant installed h s w)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → SourceFacts pre x.before)
    (phase : (monAt installed h).session.phase = .load key) (addr : IndexByte a) :
    Control.gateByte s a = some 0 := by
  refine zero_before_increment_of_past inv past ?_ addr
  intro e mem i decision sel inc
  obtain ⟨pre,tail,split⟩ := List.append_of_mem mem
  obtain ⟨_,prior⟩ := inv.prefix pre.length e (by simp [split])
  rw [split,List.take_left] at prior
  have ended := past_load_at_increment prior (past split) sel inc
  apply ended (e :: tail) key
  rw [← split]
  change keyOf (monAt installed h).session.phase = some key
  rw [phase]; rfl

/-- The read walk carries all four zero bytes through the read of the LOAD record. -/
theorem load_marker_zero {h s w a} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400fb8) (addr : IndexByte a) : Control.gateByte s a = some 0 := by
  have vis := (read_trace inv src).2.1.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat h s _ at vis
  rw [pc] at vis
  change ArrivalAt 4 1 _ _ _ ∧ _ at vis
  obtain ⟨h0,s0,w0,body,since,_,_,_,_,state⟩ := vis.1
  obtain ⟨key,phase,_⟩ := record_load since.record ((since.static _ (.inr ⟨by decide,by decide⟩)).symm.trans state)
  obtain ⟨rest,split,_⟩ := since.tail
  rw [since.static _ (.inr (by unfold IndexByte at addr; omega))]
  apply zero_at_load since.inv0 _ phase addr
  intro pre x tail eq
  exact src_prefix src (tail := tail ++ rest) (by simp [split,eq])

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
