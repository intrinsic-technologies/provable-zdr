import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsOutcomes
import ProvableZdr.Gate.Contracts.Reply.SessionMonitor

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate
open Contracts.Reply (Cls cls ClsStep advance_cls dispatch_weights dispatch_ready step_cases)

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- A session which has loaded these keys either uses them or has finished. -/
def HasSessionKeys (k : Keys) : Cls → Prop
  | .creating _ keys | .writing _ keys _ | .weights _ keys _ | .ready keys _ | .serving keys _ => keys = k
  | .done => True
  | _ => False

private theorem afterAdvance {k a b} (old : HasSessionKeys k a) (next : ClsStep a b) : HasSessionKeys k b := by
  cases next <;> simp_all [HasSessionKeys]

private theorem afterDispatch {k t} (old : HasSessionKeys k (cls t.phase)) (rd : Reading t.phase = true)
    (f : Frame) : HasSessionKeys k (cls (Dispatch t f).phase) := by
  cases pc : t.phase with
  | weights =>
    rw [pc] at old
    rw [dispatch_weights pc]
    split
    · split <;> simp_all [cls, HasSessionKeys]
    · exact old
  | ready =>
    rw [pc] at old
    rw [dispatch_ready pc]
    split
    · split <;> simp_all [cls, HasSessionKeys]
    · split <;> simp_all [cls, HasSessionKeys]
  | attest | load => simp [pc, cls, HasSessionKeys] at old
  | _ => rw [pc] at rd; contradiction

private theorem afterInput {k s} (old : HasSessionKeys k (cls s.phase)) (input : Input) :
    HasSessionKeys k (cls (step s input).phase) := by
  have adv := afterAdvance old (advance_cls s input)
  rcases step_cases s input with eq | eq | ⟨f, rest, rd, eq⟩
  · rwa [eq]
  · rw [eq]; trivial
  · rw [eq]
    exact afterDispatch (t := {Advance s input with pending := rest}) adv rd f

/-- The session cannot switch to a different pair of keys after the WEIGHTS marker, including
across a short write, a completed chunk, and the final close. -/
theorem keysOnSuffix {h k} (old : HasSessionKeys k (cls (monAt installed h).session.phase)) (tail : List Edge) :
    HasSessionKeys k (cls (monAt installed (h ++ tail)).session.phase) := by
  have fold (inputs : List Input) (s : Session) (good : HasSessionKeys k (cls s.phase)) :
      HasSessionKeys k (cls (inputs.foldl step s).phase) := by
    induction inputs generalizing s with
    | nil => exact good
    | cons input more keep => exact keep _ (afterInput good input)
  induction tail generalizing h with
  | nil => simpa using old
  | cons e tail ih =>
    rw [← List.singleton_append, ← List.append_assoc]
    apply ih
    have obs := (Contracts.Reply.monAt_snoc h e).1
    obtain ⟨inputs, eq, _⟩ := Contracts.Reply.observe_shape (monAt installed h) e
    change HasSessionKeys k (cls (Contracts.Reply.cutMon (h ++ [e])).session.phase)
    rw [obs, eq]
    exact fold inputs _ old

/-- The marker itself supplies both the key bytes and the permanently fixed session identity. -/
theorem markerKeys {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400da8) :
    ∃ k, keysAt s k ∧ HasSessionKeys k (cls (monAt installed h).session.phase) := by
  obtain ⟨kw, k, j, chunk, keys, _, _, _, _, _, eq⟩ := weightsMarkerOutcome inv sel pc
  refine ⟨k, keys, ?_⟩
  rw [eq]
  cases openChunk kw j chunk <;> simp [cls, HasSessionKeys]

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
