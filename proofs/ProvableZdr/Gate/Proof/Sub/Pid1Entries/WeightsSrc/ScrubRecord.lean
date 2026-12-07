import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.MidRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.Entry
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFirstScrubRest
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadQuiet
import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix
import ProvableZdr.Gate.Proof.Pid1Prov.ReturnFrames
import ProvableZdr.Gate.Proof.Crypto.AtCall

/-! # The record at the WEIGHTS arm's `jne` into the scrub, from source facts

`weightsScrubRecord_of` proves `FirstScrub.WeightsScrubRecord`. At a selected `0x400e2a` whose
`jne` is taken to `0x40108a`:

* `tail_lane` walks back to `gate_phase`'s not-last exit at `0x403221` (taken to `0x402bd8`), with
  the keys, the wrapping key, the chunk index and the state byte (`Q4`) unchanged since then, and no
  PID 1 call on the way;
* `mid_marker` walks back from that exit to PID 1's step at the WEIGHTS marker `0x400da8`, with no
  site entry after it and the keys, wrapping key and state byte (`midRow.Q`) unchanged since that
  step, which itself stores nothing;
* `entry_at_marker` gives the marker's record point (`Since`) and the carrier's entry facts there;
* `Receive.weightsNotLastIndex_with` gives the next chunk's phase and index at the exit, and
  `Receive.weightsQuiet_with` gives no vsock output from the marker to the exit;
* `Create.quiet_suffix` keeps the session from the exit to `0x400e2a`.

The bytes come from the record point through those three walks, the received keys extend from
the record point (`loadKeys_extends`), and the cursor is unchanged since the record point
(`cursor_zero_of_quiet_suffix`).

Inputs: the model file at the record point (`WeightsFileAtRecordSrc`), main's stack at the marker
(`MainStackSrc`), and the GCM-open wrapper's halves (`Crypto.AtCall Crypto.openOp`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Sub.Kept Pid1Entries.Weights

/-- The carrier's step facts from source facts and the GCM-open wrapper on each history. -/
theorem stepFacts_of_open
    (openOn : ∀ {g t v}, Invariant installed g t v → SourceFacts g t → Crypto.AtCallOn g Crypto.openOp) :
    Receive.WeightsStepFacts (fun g t => SourceFacts g t) :=
  fun inv src => ⟨src.extra.liveFrames, fun sel => Pid1Prov.retAligned_of_source inv src sel,
    src.machine, openOn inv src⟩

/-- The keys, the wrapping key and the state byte lie in all three kept ranges. -/
theorem record_ranges {a : Nat}
    (r : (0x451060 ≤ a ∧ a < 0x451080) ∨ (0x4510a0 ≤ a ∧ a < 0x4510b0) ∨
      (0x5510e0 ≤ a ∧ a < 0x5510e1)) :
    Q4a a ∧ midRow.Q a ∧ Static a := by
  rcases r with ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact ⟨⟨(0x451060, 0x451080), by simp [Q4], lo, hi⟩,
      ⟨(0x451060, 0x451080), by simp [midRow], lo, hi⟩, .inl ⟨by omega, by omega⟩⟩
  · exact ⟨⟨(0x4510a0, 0x4510b0), by simp [Q4], lo, hi⟩,
      ⟨(0x4510a0, 0x4510b0), by simp [midRow], lo, hi⟩, .inl ⟨by omega, by omega⟩⟩
  · exact ⟨⟨(0x5510e0, 0x5510e1), by simp [Q4], lo, hi⟩,
      ⟨(0x5510e0, 0x5510e1), by simp [midRow], lo, hi⟩, .inr ⟨by omega, by omega⟩⟩

/-- The WEIGHTS marker's state names the WEIGHTS site. -/
theorem enterSite_weights {s : KernelState} (sel : Control.selected s) (pc : s.RIP = 0x400da8) :
    enterSite s = some .weights := by
  simp [enterSite, sel.1, sel.2, pc]

/-- The not-last exit names no site. -/
theorem enterSite_403221 {s : KernelState} (pc : s.RIP = 0x403221) : enterSite s = none :=
  Classical.byContradiction fun found => by
    have site := (QuietPid1.enterSite_some found).2
    rw [pc] at site
    exact absurd site (by decide +kernel)

/-- `WeightsScrubRecord` from the carrier's step facts, the model file at the record point and
main's stack at the marker. -/
theorem weightsScrubRecord_with (facts : Receive.WeightsStepFacts (fun g t => SourceFacts g t))
    (file : WeightsFileAtRecordSrc) (stack : MainStackSrc) :
    QuietRest.ParentWire.FirstScrub.WeightsScrubRecord := by
  intro h s w i u es inv src _ sel pc step taken
  -- Back to the not-last exit at `0x403221`.
  obtain ⟨hd, ed, tl, wd, _, split, invD, _, selD, ipD, stepD, takenD, chD, bytesD, noCallD⟩ :=
    tail_lane inv src sel pc step taken
  have srcD : SourceFacts hd ed.before := src_prefix src split
  -- Back to PID 1's step at the WEIGHTS marker.
  obtain ⟨pre, first, tail, _, _, splitM, invM, _, selM, ipM, stepM, tailClear, bytesM⟩ :=
    mid_marker invD srcD selD ipD chD
  have srcM : SourceFacts pre first.before := src_prefix srcD splitM
  obtain ⟨kw, keys, j, ⟨⟨h0, s0, w0, since, phase0⟩, entry⟩⟩ :=
    entry_at_marker file stack invM srcM selM ipM
  subst splitM
  -- The carrier from the marker to the exit.
  have mark := enterSite_weights selM ipM
  have endClear := enterSite_403221 ipD
  obtain ⟨jlt, phaseD, idxD⟩ := Receive.weightsNotLastIndex_with (Q := fun g t => SourceFacts g t)
    facts invD srcD (fun cut => src_prefix srcD cut) mark endClear tailClear entry selD ipD stepD
    takenD
  have quietW := Receive.weightsQuiet_with (Q := fun g t => SourceFacts g t)
    facts invD srcD (fun cut => src_prefix srcD cut) mark endClear tailClear entry
  -- From the exit to `0x400e2a`: the session stays.
  have early : ¬ Files.PostLaunch (monAt installed (pre ++ first :: tail)).session.phase := by
    rw [phaseD]; intro post; exact post
  obtain ⟨sess, quietD⟩ := QuietRest.ParentWire.Create.quiet_suffix inv src split early noCallD
  have phase : (monAt installed h).session.phase = .weights kw keys (j + 1) := by
    rw [sess, phaseD]
  -- The record at the record point.
  have record := since.record
  rw [phase0] at record
  simp only [RecordMemory] at record
  obtain ⟨state0, ⟨rest0, loaded⟩, ⟨reqSize, repSize, req0, rep0⟩, kw0, kwSize, _, _, ready0, _⟩ :=
    record
  obtain ⟨restM, splitPre, quietM⟩ := since.tail
  have full : h = h0 ++ (restM ++ (first :: tail ++ ed :: tl)) := by
    rw [split, splitPre]; simp only [List.append_assoc, List.cons_append]
  -- The received keys extend from the record point.
  obtain ⟨⟨extra, frames⟩, draws, nsm⟩ :=
    Contracts.Reply.received_prefix installed h0 (restM ++ (first :: tail ++ ed :: tl))
  have loadedNow := Contracts.Reply.loadKeys_extends loaded frames.symm draws nsm
  rw [← full] at loadedNow
  -- No vsock output since the record point: the cursor stays at zero.
  have quietAll : ∀ e ∈ restM ++ (first :: tail ++ ed :: tl),
      e.events.filterMap installed.vsock.output = [] := by
    intro e mem
    simp only [List.mem_append] at mem
    rcases mem with m | m | m
    · exact quietM e m
    · exact quietW e m
    · exact quietD e m
  obtain ⟨readyN, nextN⟩ :=
    Receive.cursor_zero_of_quiet_suffix since.inv0 (by rw [← full]; exact inv) ready0 quietAll
  -- The bytes, from the record point through the three walks.
  have extM : first.after.external = first.before.external :=
    (plain F400980P1.row400da8 invM.endpoint.refined.machine selM ipM stepM (fun _ => rfl)).2
  have keep : ∀ a, ((0x451060 ≤ a ∧ a < 0x451080) ∨ (0x4510a0 ≤ a ∧ a < 0x4510b0) ∨
      (0x5510e0 ≤ a ∧ a < 0x5510e1)) → Control.gateByte s a = Control.gateByte s0 a := by
    intro a r
    obtain ⟨q4, qm, st⟩ := record_ranges r
    rw [bytesD a q4, bytesM a qm, gateByte_ext extM a, since.static a st]
  have one : (octets [(2 : UInt8)]).size = 1 := rfl
  have stateS : bytesAt s 0x5510e0 (octets [2]) :=
    Receive.bytesAt_of_gateByte_eq state0 (by omega) fun k hk =>
      keep _ (.inr (.inr ⟨by omega, by omega⟩))
  have reqS : bytesAt s 0x451060 keys.req :=
    Receive.bytesAt_of_gateByte_eq req0 (by omega) fun k hk => keep _ (.inl ⟨by omega, by omega⟩)
  have repS : bytesAt s 0x451070 keys.rep :=
    Receive.bytesAt_of_gateByte_eq rep0 (by omega) fun k hk => keep _ (.inl ⟨by omega, by omega⟩)
  have kwS : bytesAt s 0x4510a0 kw :=
    Receive.bytesAt_of_gateByte_eq kw0 (by omega) fun k hk =>
      keep _ (.inr (.inl ⟨by omega, by omega⟩))
  have idxSize := Receive.littleBytes4_size (j + 1)
  have idxS : bytesAt s 0x5510d8 (littleBytes 4 (j + 1)) :=
    Receive.bytesAt_of_gateByte_eq idxD (by omega) fun k hk =>
      bytesD _ ⟨(0x5510d8, 0x5510dc), by simp [Q4], by omega, by omega⟩
  rw [phase]
  simp only [RecordMemory]
  exact ⟨stateS, ⟨rest0 ++ extra, loadedNow⟩, ⟨reqSize, repSize, reqS, repS⟩, kwS, kwSize, jlt,
    idxS, readyN, nextN⟩

end ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
