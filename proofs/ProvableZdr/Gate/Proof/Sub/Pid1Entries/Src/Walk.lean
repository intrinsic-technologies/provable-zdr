import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRunCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkOther
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkArrive
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Carrier
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.Skel

/-! # The read-section walk from the source facts

`Walk` (`WalkDef.lean`) at one state of one history, from `SourceFacts` at that state, by the
step lemmas `Walk.run_of` and `Walk.other_of` with their stack facts read from the source facts
at the source of each edge. The read edge is the per-edge `ReadEdgeAt`, supplied from the source
facts (`ReadEdgeSrc`).

* `walk_of_src`: `Walk h s`.
* `loadArrival_src`: a LOAD frame arrives at `0x400fb8` in state 1.
* `loadEntryKey_src`: the conclusion of `LoadEntryKey` (`Receive.LoadEntry`) at that state. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census
open Contracts.Wire Contracts.Reply

/-- The read edge of one edge, from the source facts at its source. -/
def ReadEdgeSrc : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s d = .next u es → ReadEdgeAt h s d u es

/-- A selected PID-1 instruction that lands on one of the walk's PCs starts at one of its
sources (`into_walk` from the source facts). -/
theorem into_walk_src {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ walkPCs) : s.RIP.toNat ∈ sourcePCs := by
  rcases lands_from_or_read_return sourcePCs walkPCs
      (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel
        ProvableZdr.Gate.Proof.Pid1Entries.allEntries_intoWalk)
      (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel
        ProvableZdr.Gate.Proof.Pid1Entries.allEntries_callWalk)
      (fun _ mem => (walk_reached mem).1) inv active step
      (src.extra.stack.toSS.switch.bound active) (retTop_of_src inv src active) selU target with
    member | ⟨f, tail, head, call, _⟩
  · exact member
  · have rc : ReadCaller h := readCaller_iff.mpr ⟨f, by rw [head]; rfl, call⟩
    exact wrapper_source ((skel_of_src inv src).inWrapper rc _ (Control.activeContext active.1 active.2))

/-- One selected PID-1 instruction keeps the walk (`Walk.run` from the source facts). -/
theorem walk_run_src {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (walk : Walk h s) : Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  apply Walk.run_of inv src.machine active step walk (skel_of_src inv src) src.extra.session ?_
    (src.extra.stack.toSS.switch.bound active) (retTop_of_src inv src active)
    (into_walk_src inv src active step)
  intro mem
  apply main_rsp_src inv src active
  rcases List.mem_append.mp mem with main | special
  · exact main_body (List.all_eq_true.mp mainPCs_checked _ main)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at special
    rcases special with pc | pc | pc <;> rw [pc] <;> exact ⟨by decide, by decide, by decide⟩

/-- One edge of the walk, from the source facts at its source and its read edge. -/
theorem walk_step_src {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (read : ReadEdgeAt h s d u es) (step : Engine.step P s d = .next u es) (walk : Walk h s) :
    Walk (h ++ [⟨s, d, u, es⟩]) u := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    exact walk_run_src inv src active step walk
  · exact Walk.other_of idleFrame inv src.machine (skel_of_src inv src) read step
      (fun i eq sel => own ⟨i, eq, sel⟩) walk

/-- The walk at a state with source facts. -/
theorem walk_of_src (read : ReadEdgeSrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : Walk h s := by
  refine (History.historyOfInvariant (A := fun h s => SourceFacts h s → Walk h s)
    (fun _ loaded _ => Walk.boot loaded) ?_ inv).1 src
  intro h e held _ w source step src'
  have srcPrev : SourceFacts h e.before :=
    Sub.Pid1FdSources.src_at src' (pre := h) (x := e) (tail := []) rfl
  obtain ⟨s, d, u, es⟩ := e
  exact walk_step_src source srcPrev (read source srcPrev step) step (held srcPrev)

/-- A LOAD frame arrives at `0x400fb8` in state 1 (`loadArrival_of_walk` at one state). -/
theorem loadArrival_src (read : ReadEdgeSrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (pc : s.RIP = 0x400fb8) :
    Arrival 4 1 h s := by
  have vis := (walk_of_src read inv src).live active
  have at_ : s.RIP.toNat = 0x400fb8 := by rw [pc]; rfl
  rw [at_] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400fb8 = some .load from by decide] at vis
  exact vis.1.live

/-- The LOAD entry's key facts at one state (`loadEntryKey_of_arrival` at one state). -/
theorem loadEntryKey_src (read : ReadEdgeSrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = 0x400fb8) :
    ∃ key body, key.size = 32 ∧ body.size = 97 ∧ bytesAt s 0x451040 key ∧ bytesAt s 0x4510c0 body ∧
      (monAt installed h).session.phase =
        (match openLoad key body with
         | some (kw, keys) => .creating kw keys
         | none => .sending fail .paused) ∧
      (∀ k, Receive.HistKey installed h k → sk (rxAt installed h) = some k) ∧
      (∃ raw d, (rxAt installed h).nsm.head? = some raw ∧ document raw = some d) ∧
      w.ready = false ∧ w.next = 0 ∧ sk (rxAt installed h) = some key := by
  obtain ⟨h0, s0, w0, body, since, valid, session, bodyAt, _, state⟩ :=
    loadArrival_src read inv src sel pc
  have state0 : Control.gateByte s0 0x5510e0 = some 1 :=
    (since.static 0x5510e0 (.inr ⟨by omega, by omega⟩)).symm.trans state
  obtain ⟨key, phase0, derived, keySize, keyAt0, ready0, _⟩ := record_load since.record state0
  obtain ⟨rest, split, quiet⟩ := since.tail
  subst split
  have size : body.size = 97 := by
    rw [phase0] at valid
    simpa [lengthOk] using valid
  have keyAt : bytesAt s 0x451040 key :=
    since.bytes keyAt0 (by omega) fun i hi => .inl ⟨by omega, by omega⟩
  obtain ⟨hist, doc⟩ := Receive.loadKey_of_record inv phase0 derived
  obtain ⟨ready, next⟩ := Receive.cursor_zero_of_quiet_suffix since.inv0 inv ready0 quiet
  refine ⟨key, body, keySize, size, keyAt, bodyAt, ?_, hist, doc, ready, next,
    sk_extends (received_prefix installed h0 rest).2.1 derived⟩
  rw [session]
  exact Receive.step_load_frame _ key body phase0 size

end ProvableZdr.Gate.Proof.Pid1Entries
