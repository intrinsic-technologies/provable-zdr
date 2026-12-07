import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadyCarry
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFirstScrubRestSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.ExitLane
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.ScrubRecord
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.FileAtRecord

/-! # The record at the WEIGHTS arm's return test

`weightsRecordReturn` proves `Ready.WeightsRecordReturn` from source facts. At a selected
`0x400e23`:

* The `exit_lane` walks back to `gate_phase`'s chunk test at `0x403221` (either outcome),
  keeping the session keys `0x451060..0x451080`;
* The `mid_marker` walks back from there to PID 1's step at the WEIGHTS marker `0x400da8`,
  which stores nothing, keeping `midRow`'s bytes (the keys among them);
* `entry_at_marker` (inputs `FileAt.weightsFileAtRecordSrc`, `WeightsSrc.mainStackSrc`) gives the
  marker's record point (`Since`) in the phase `.weights kw keys j`, whose record holds the
  received keys in their slots, and `Since.static` keeps the slots to the marker.

The received keys extend from the record point (`hasKeys_suffix`) and the session keeps using
them (`keysOnSuffix`). With this, `ready_carry_of weightsRecordReturn` closes the READY carry's
claim. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Ready
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept

/-- **The record at `0x400e23`**: the slots hold keys the session received and still uses. -/
theorem weightsRecordReturn : WeightsRecordReturn := by
  intro h s w inv src sel pc
  -- Back to the chunk test at `0x403221`.
  obtain ⟨hd, ed, tl, wd, _, split, invD, _, selD, ipD, _, chD, keysD⟩ :=
    Pid1Entries.WeightsSrc.exit_lane inv src sel pc
  have srcD : SourceFacts hd ed.before := src_prefix src split
  -- Back to PID 1's step at the WEIGHTS marker.
  obtain ⟨pre, first, tail, _, _, splitM, invM, _, selM, ipM, stepM, _, bytesM⟩ :=
    Pid1Entries.WeightsSrc.mid_marker invD srcD selD ipD chD
  have srcM : SourceFacts pre first.before := src_prefix srcD splitM
  obtain ⟨_, keys, _, ⟨⟨h0, s0, _, since, phase0⟩, _⟩⟩ :=
    Pid1Entries.WeightsSrc.entry_at_marker Pid1Entries.FileAt.weightsFileAtRecordSrc
      Pid1Entries.WeightsSrc.mainStackSrc invM srcM selM ipM
  -- The record at the record point.
  have record := since.record
  rw [phase0] at record
  simp only [RecordMemory] at record
  obtain ⟨_, ⟨rest0, loaded⟩, ⟨reqSize, repSize, req0, rep0⟩, _⟩ := record
  obtain ⟨restM, splitPre, _⟩ := since.tail
  have full : h = h0 ++ (restM ++ (first :: tail ++ ed :: tl)) := by
    rw [split, splitM, splitPre]; simp only [List.append_assoc, List.cons_append]
  -- The marker's step stores nothing.
  have extM : first.after.external = first.before.external :=
    (Pid1Entries.plain Census.F400980P1.row400da8 invM.endpoint.refined.machine selM ipM stepM
      (fun _ => rfl)).2
  have keep : ∀ a, 0x451060 ≤ a → a < 0x451080 → Control.gateByte s a = Control.gateByte s0 a := by
    intro a lo hi
    obtain ⟨_, qm, st⟩ := Pid1Entries.WeightsSrc.record_ranges (a := a) (.inl ⟨lo, hi⟩)
    rw [keysD a lo hi, bytesM a qm, Pid1Entries.gateByte_ext extM a, since.static a st]
  refine ⟨keys, ?_, ⟨reqSize, repSize, ?_, ?_⟩, ?_⟩
  · have held := hasKeys_suffix (restM ++ (first :: tail ++ ed :: tl)) ⟨_, rest0, loaded⟩
    rwa [← full] at held
  · exact Receive.bytesAt_of_gateByte_eq req0 (by omega) (fun j lt => keep _ (by omega) (by omega))
  · exact Receive.bytesAt_of_gateByte_eq rep0 (by omega) (fun j lt => keep _ (by omega) (by omega))
  · have uses : SessionKeys keys (Contracts.Reply.cls (monAt installed h0).session.phase) := by
      rw [phase0]; exact rfl
    have now := keysOnSuffix uses (restM ++ (first :: tail ++ ed :: tl))
    rwa [← full] at now

/-- The READY carry (`ready_carry_of`) with the record proved. -/
theorem ready_carry_src {h s w i u es f keys}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (on : Control.selected u)
    (pc : u.RIP.toNat = ReleasePC.readyWrite)
    (phase : (monAt installed h).session.phase = .sending f (.ready keys 0)) :
    bytesAt u 0x5510e0 (octets [3]) ∧ HasKeys (rxAt installed h) keys ∧ keysAt u keys :=
  ready_carry_of weightsRecordReturn inv src sel run on pc phase

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Ready
