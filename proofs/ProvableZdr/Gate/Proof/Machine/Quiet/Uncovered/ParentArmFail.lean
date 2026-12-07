import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentArmCalm
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFailTail
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadSyscallRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.Never
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtReply
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameBoundarySource
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

/-! # The FAIL CALL `0x40116a` pauses

The second FAIL header `0x40114b` is entered from the LOAD arm (`0x400fd6`: the LOAD frame did not
open; `0x400fed`: creating the model file failed) and from the WEIGHTS arm (`0x400e1d`: the chunk
did not open or was not written). Rows:
* `armTail`: from those three jumps to the CALL;
* LOAD: `Chunk.scrubRow`, from the LOAD marker `0x400fb8` through `record_phase`, `gate_phase` under
  `[0x400020, 0x400fce]` and the open wrapper to the jumps;
* WEIGHTS: `weightsFail` (`beforeReady` and `readyTail` joined at the state-3 store `0x4032bb`),
  from the WEIGHTS marker `0x400da8` through `gate_phase` under `[0x400020, 0x400dbe]`, the chunk
  write and main's body wipe to the jump.

At the marker the walk gives the session after the frame's dispatch: creating or writing, or
FAIL with continuation `.paused`; with less than a header buffered (`SendPendingCut`), it is `Calm`.
From the marker to the CALL no edge carries session read data (`no_wire_since`): PID 1 stays on
the rows, whose only read-wrapper positions are under the three pipe-read CALLs
(`ArmReadFilesOn`). So the session stays `Calm` (`calm_append`) and the pending FAIL pauses
(`calm_fail`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Pid1Entries Sub.Kept
open Contracts.Reply (rxc)

/-! ## Rows -/

/-- From the three jumps into the second FAIL header to the instruction before its CALL. -/
def armTail : Row where
  anchors := [.at 0x400e1d, .at 0x400fd6, .at 0x400fed]
  live := [⟨0x40114b, 0x401163, []⟩]

set_option maxRecDepth 100000 in
theorem armTail_closed : armTail.closed = true := by kept_closed armTail

/-- WEIGHTS: `beforeReady` and `readyTail` joined at the state-3 store `0x4032bb`. -/
def weightsFail : Row where
  anchors := [.at 0x400da8]
  live := Weights.beforeReady.live ++ .at 0x4032bb Weights.chain :: Weights.readyTail.live
  dead := Weights.beforeReady.dead ++ Weights.readyTail.dead

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weightsFail_closed : weightsFail.closed = true := by kept_closed weightsFail

theorem weightsFail_dead : ∀ p ∈ weightsFail.dead, Never p := by
  intro p mem
  rcases List.mem_append.mp mem with before | tail
  · exact WeightsSrc.beforeReady_dead p before
  · exact WeightsSrc.readyTail_dead p tail

/-! ## No session read data after a row's anchor -/

/-- The read-wrapper positions of a row are under the three pipe-read CALLs. -/
def PipeReadsOnly (r : Row) : Prop :=
  ∀ p ∈ r.live ++ r.anchors, p.lo ≤ 0x4000ce → 0x4000ce ≤ p.hi →
    p.chain.head? = some 0x4038d7 ∨ p.chain.head? = some 0x403954 ∨ p.chain.head? = some 0x405781

private theorem read_pc : ∀ row ∈ Coverage.syscallRows, row.2 = 0 → row.1 = 0x4000ce := by decide

/-- The pipe reads use non-session files. -/
theorem arm_files {h s} (src : SourceFacts h s) : FrameBoundary.ArmReadFilesOn h := by
  have bss : Sub.Pid1FdSources.BssFdStepSrc :=
    SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  intro pre e tail cut v c f source parts past call who nr got site
  have prior := src_prefix src cut
  apply Sub.HandlerWalks.armReadFiles_of_prefixLookups ?_ ?_ source parts past call who nr got site
  · intro h0 x rest w0 split before on atLoad
    exact Sub.Pid1FdSources.markerReader_at_load_of_history bss before (src_prefix prior split) on
      atLoad
  · intro h0 x rest w0 split before on atLoad
    exact Sub.Pid1FdSources.outputReader_at_load_of_history bss before (src_prefix prior split) on
      atLoad

private theorem head_prefix {chain : List Nat} {c : Nat} (head : chain.head? = some c) :
    [c] <+: chain := by
  cases chain with
  | nil => cases head
  | cons x xs =>
    cases head
    exact ⟨xs, rfl⟩

/-- From a row's anchor step on, no edge carries session read data. -/
theorem no_wire_since {r : Row} (pipes : PipeReadsOnly r) {h s w h0 e0 rest i}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (split : h = h0 ++ e0 :: rest)
    (run : e0.decision = .run i)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ e ∈ e0 :: rest, (rxc installed e).getD .empty = .empty := by
  have files : FrameBoundary.ArmReadFilesOn h := arm_files src
  intro x member
  rcases List.mem_cons.mp member with first | member
  · have nc : e0.call = none := by simp [Edge.call, run]
    rw [first]
    simp [rxc, nc]
  obtain ⟨pre, post, restEq⟩ := List.append_of_mem member
  have decomp : h = (h0 ++ e0 :: pre) ++ x :: post := by simp [split, restEq]
  obtain ⟨_, source⟩ := Receive.inv_step_source inv decomp
  have prior := src_prefix src decomp
  have m := parts_of_src prior
  apply Contracts.Reply.rxc_empty_of
  intro c call pid nr f file peer bs _
  obtain ⟨_, entry, a, _, _, _, measured, here, atPc⟩ :=
    Sub.SealSite.call_site_of_machine m.machine call pid
  have ip := (congrArg BitVec.toNat atPc).trans (read_pc _ measured nr)
  obtain ⟨p, pm, lo, hi, chain⟩ := stay pre x post restEq _ here (by rw [ip]; decide +kernel)
  rw [ip] at lo hi
  have caller : ∃ c ∈ [0x4038d7, 0x403954, 0x405781], [c] <+: callSites (h0 ++ e0 :: pre) := by
    rcases pipes p pm lo hi with hd | hd | hd
    · exact ⟨_, by simp, (head_prefix hd).trans chain⟩
    · exact ⟨_, by simp, (head_prefix hd).trans chain⟩
    · exact ⟨_, by simp, (head_prefix hd).trans chain⟩
  exact (files decomp source m (past_of_src prior) call pid nr file caller peer).elim

/-! ## The session at the markers -/

private theorem load_calm {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400fb8) : Calm (monAt installed h).session := by
  have vis := (read_trace inv src).2.1.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat h s _ at vis
  rw [pc] at vis
  change ArrivalAt 4 1 _ _ _ ∧ _ at vis
  obtain ⟨h0, s0, w0, body, since, valid, fed, _, _, state⟩ := vis.1
  obtain ⟨key, phase, _⟩ := record_load since.record
    ((since.static _ (.inr ⟨by decide, by decide⟩)).symm.trans state)
  have size : body.size = 97 := by rw [phase] at valid; simpa [lengthOk] using valid
  have now := congrArg Session.phase fed.1
  rw [Receive.step_load_frame _ key body phase size] at now
  have cut := inv.endpoint.memory.sendPending
  cases opened : openLoad key body with
  | none =>
    rw [opened] at now
    have now' : (monAt installed h).session.phase = .sending fail .paused := now
    exact ⟨cut.sending now', by rw [now']; simp [CalmPhase, SendFree]⟩
  | some pair =>
    obtain ⟨kw, keys⟩ := pair
    rw [opened] at now
    have now' : (monAt installed h).session.phase = .creating kw keys := now
    exact ⟨cut.creating now', by rw [now']; simp [CalmPhase]⟩

private theorem weights_calm {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400da8) :
    Calm (monAt installed h).session := by
  have vis := (read_trace inv src).2.1.visible _ (Control.activeContext sel.1 sel.2)
  change Vis s.RIP.toNat h s _ at vis
  rw [pc] at vis
  change ArrivalAt 3 2 _ _ _ ∧ _ at vis
  obtain ⟨h0, s0, w0, chunk, since, valid, fed, _, _, state⟩ := vis.1
  obtain ⟨kw0, keys0, j0, phase0, _⟩ := record_weights since.record
    ((since.static _ (.inr ⟨by decide, by decide⟩)).symm.trans state)
  have size : chunk.size = chunkSize j0 + 16 := by
    rw [phase0] at valid
    simpa [lengthOk] using valid
  have cut := inv.endpoint.memory.sendPending
  rcases FileAt.frame_phase _ phase0 size with writing | refused
  · have now : (monAt installed h).session.phase = .writing kw0 keys0 j0 := by rw [fed.1]; exact writing
    exact ⟨cut.writing now, by rw [now]; simp [CalmPhase]⟩
  · have now : (monAt installed h).session.phase = .sending fail .paused := by rw [fed.1]; exact refused
    exact ⟨cut.sending now, by rw [now]; simp [CalmPhase, SendFree]⟩

/-! ## The marker before a jump into the header -/

private theorem anchor_pc {r : Row} {h0 : List Edge} {e0 : Edge} {pcs : List Nat}
    (shape : ∀ q ∈ r.anchors, q.lo = q.hi ∧ q.lo ∈ pcs) (noReturns : r.returns = [])
    (anch : r.Anchored h0 e0) : e0.before.RIP.toNat ∈ pcs := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · have eq : e0.before.RIP.toNat = p.lo := Nat.le_antisymm ((shape p mem).1 ▸ hi) lo
    rw [eq]
    exact (shape p mem).2
  · rw [noReturns] at mem
    cases mem

/-- At a jump into the second FAIL header, a `Calm` session at the arm's marker, and no session
read data since. -/
private theorem marker_before {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat ∈ [0x400e1d, 0x400fd6, 0x400fed]) :
    ∃ hM rest, h = hM ++ rest ∧ Calm (monAt installed hM).session ∧
      ∀ e ∈ rest, (rxc installed e).getD .empty = .empty := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with weights | load | load
  · have live : ∃ p ∈ weightsFail.live, onSpan h (Machine.ThreadContext.capture s) p :=
      ⟨⟨0x400dc3, 0x400e2a, []⟩, by simp [weightsFail, Weights.readyTail],
        by change 0x400dc3 ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x400e2a; omega,
        List.nil_prefix⟩
    obtain ⟨hM, eM, wM, rest, iM, split, invM, dec, selM, anch, _, _, stay, _⟩ :=
      Row.holds_regs_src weightsFail weightsFail_closed (fun _ m => by simp [weightsFail] at m) rfl
        weightsFail_dead inv src _ (here_capture sel) live
    have pcM := anchor_pc (r := weightsFail) (pcs := [0x400da8])
      (by decide) rfl anch
    exact ⟨hM, eM :: rest, split,
      weights_calm invM (src_prefix src split) selM (List.mem_singleton.mp pcM),
      no_wire_since (r := weightsFail) (by unfold PipeReadsOnly; decide +kernel) inv src split dec stay⟩
  all_goals
    have live : ∃ p ∈ Chunk.scrubRow.live, onSpan h (Machine.ThreadContext.capture s) p := by
      first
      | exact ⟨⟨0x400fbf, 0x400fe5, []⟩, by simp [Chunk.scrubRow, Chunk.loadCreateRow],
          by change 0x400fbf ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x400fe5; omega,
          List.nil_prefix⟩
      | exact ⟨⟨0x400fe7, 0x401000, []⟩, by simp [Chunk.scrubRow],
          by change 0x400fe7 ≤ s.RIP.toNat; omega, by change s.RIP.toNat ≤ 0x401000; omega,
          List.nil_prefix⟩
    obtain ⟨hM, eM, wM, rest, iM, split, invM, dec, selM, anch, _, _, stay, _⟩ :=
      Row.holds_regs_src Chunk.scrubRow Chunk.scrubRow_closed
        (fun _ m => by simp [Chunk.scrubRow, Chunk.loadCreateRow] at m) rfl
        (fun _ m => by simp [Chunk.scrubRow, Chunk.loadCreateRow] at m) inv src _ (here_capture sel)
        live
    have pcM := anchor_pc (r := Chunk.scrubRow) (pcs := [0x400fb8])
      (by decide) rfl anch
    exact ⟨hM, eM :: rest, split,
      load_calm invM (src_prefix src split) selM (List.mem_singleton.mp pcM),
      no_wire_since (r := Chunk.scrubRow) (by unfold PipeReadsOnly; decide +kernel) inv src split dec stay⟩

/-! ## Path (3) -/

/-- **Path (3).** The FAIL sent at the CALL `0x40116a` pauses. -/
theorem arm_fail_paused : ArmFailPaused := by
  intro h s w i u es next inv src sel run on pc phase
  have fromPC := gate_sources [0x401163] [0x40116a] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) inv src sel run on (by rw [pc]; decide)
  have ip : s.RIP.toNat = 0x401163 := List.mem_singleton.mp fromPC
  have live : ∃ p ∈ armTail.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change 0x40114b ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x401163; omega, List.nil_prefix⟩
  obtain ⟨hJ, eJ, wJ, restT, iJ, splitT, invJ, decJ, selJ, anchJ, _, _, stayT, _⟩ :=
    Row.holds_regs_src armTail armTail_closed (fun _ m => by simp [armTail] at m) rfl
      (fun _ m => by simp [armTail] at m) inv src _ (here_capture sel) live
  have wiresT := no_wire_since (r := armTail) (by unfold PipeReadsOnly; decide +kernel) inv src splitT decJ stayT
  have pcJ := anchor_pc (r := armTail) (pcs := [0x400e1d, 0x400fd6, 0x400fed]) (by decide) rfl anchJ
  obtain ⟨hM, restM, splitM, calmM, wiresM⟩ :=
    marker_before invJ (src_prefix src splitT) selJ pcJ
  have whole : h = hM ++ (restM ++ eJ :: restT) := by rw [splitT, splitM, List.append_assoc]
  have calm := calm_append calmM (fun e m => by
    rcases List.mem_append.mp m with old | new
    · exact wiresM e old
    · exact wiresT e new)
  rw [← whole] at calm
  exact calm_fail calm phase

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
