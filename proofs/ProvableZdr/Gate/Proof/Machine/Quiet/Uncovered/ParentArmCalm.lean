import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameBoundary

/-! # A pending FAIL that pauses stays one without wire bytes

`Calm s`: the session buffers less than one header, a pending FAIL pauses, the continuation of a
pending send is not itself a send, and a reply waiting to be sent is a REP. Every input that carries
no wire bytes keeps it (`calm_step`), so it holds along any stretch of edges without session read
data (`calm_append`). At such a stretch's end, a pending FAIL pauses (`calm_fail`).

The phases that can start a send without wire bytes all keep it: `rejectLoad` sends FAIL with
continuation `.paused`; the NSM document (`0x81`), READY (`sealReady`, `0x85`) and REP
(`sealRep`, `0x82`) are not FAIL. A send's completion moves to its continuation, which is not a
send. With fewer than eight bytes buffered, `drain` does nothing.

Used by `ParentArmFail.lean` for the FAIL CALL `0x40116a`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser
open Contracts.Reply (wireOf rxc)
open Contracts.Attempt (advance_def emit_def pause_def noChild_def sealBeforeSleep_def sendFrame_def
  sealRep_kind)

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

/-- A phase that is neither a send nor a reply waiting to be sent. -/
def SendFree : Phase → Prop
  | .sending .. => False
  | .waitingToReply .. => False
  | _ => True

/-- A pending FAIL pauses; a send continues in a phase that is not a send; a waiting reply is a
REP. -/
def CalmPhase : Phase → Prop
  | .sending f next => (f.kind = 0x84 → next = .paused) ∧ SendFree next
  | .waitingToReply _ _ _ f => f.kind = 0x82
  | _ => True

def Calm (s : Session) : Prop := s.pending.size < 8 ∧ CalmPhase s.phase

/-- READY's frame is not FAIL. -/
private theorem ready_kind {k : Keys} {f : Frame} (h : sealReady k = some f) : f.kind = 0x85 := by
  change (Hpke.gcmSeal k.rep readyNonce readyAAD "READY".toUTF8).bind
    (fun ct => some ⟨0x85, ct⟩) = some f at h
  cases hseal : Hpke.gcmSeal k.rep readyNonce readyAAD "READY".toUTF8 <;>
    simp only [hseal, Option.bind_none, Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  subst f
  rfl

private theorem calmPhase_free {p : Phase} (free : SendFree p) : CalmPhase p := by
  cases p <;> simp_all [SendFree, CalmPhase]

/-- `advance` without wire bytes keeps `Calm`: each arm keeps or clears the buffer, and every send
it starts is a FAIL that pauses, or a frame of another kind continuing in a phase that is not a
send. -/
private theorem calm_advance {s : Session} {input : Input} (calm : Calm s)
    (noWire : wireOf input = .empty) : Calm (Advance s input) := by
  obtain ⟨small, ph⟩ := calm
  rw [advance_def]
  cases hp : s.phase <;> rw [hp] at ph <;>
    rcases input with b | _ | sk | raw | (_ | _) | (_ | _) | t | (_ | _) | _ | _ | (_ | _ | _) | _ |
      t | now | ⟨st, m, out⟩ | _ <;>
    (try simp only [pause_def, emit_def, sendFrame_def, Receive.rejectLoad_def, sealBeforeSleep_def,
      noChild_def])
  all_goals (repeat' split)
  all_goals (refine (show _ ∧ _ from ⟨?_, ?_⟩))
  all_goals first
    | exact small
    | exact ph
    | (rw [hp]; exact ph)
    | exact True.intro
    | (simp only [wireOf] at noWire; subst noWire; simpa [ByteArray.size_append] using small)
    | (split <;> exact small)
    | (simp [CalmPhase, SendFree, ByteArray.size_empty]; done)
    | (rename_i hr; simp [CalmPhase, SendFree, ready_kind hr]; done)
    | (rename_i hr; exact sealRep_kind hr)
    | (have k82 : _ = (0x82 : UInt8) := ph
       simp [CalmPhase, SendFree, k82]; done)
    | exact calmPhase_free (And.right ph)

/-- One session step without wire bytes keeps `Calm`: `advance` keeps it, and with fewer than
eight bytes buffered `drain` does nothing. -/
theorem calm_step {s : Session} {input : Input} (calm : Calm s) (noWire : wireOf input = .empty) :
    Calm (step s input) := by
  have adv := calm_advance calm noWire
  unfold step
  rw [Receive.drain_short _ adv.1]
  exact adv

/-- Inputs without wire bytes keep `Calm`. -/
theorem calm_inputs {s : Session} {ins : List Input} (calm : Calm s)
    (noWire : Contracts.Reply.wiresOf ins = .empty) : Calm (ins.foldl step s) := by
  induction ins generalizing s with
  | nil => exact calm
  | cons i ins ih =>
    have size := congrArg ByteArray.size noWire
    change (wireOf i ++ Contracts.Reply.wiresOf ins).size = 0 at size
    rw [ByteArray.size_append] at size
    have zero {b : ByteArray} (h : b.size = 0) : b = .empty :=
      ByteArray.ext (Array.eq_empty_of_size_eq_zero h)
    exact ih (calm_step calm (zero (by omega))) (zero (by omega))

/-- One edge without session read data keeps `Calm` of the monitor's session. -/
theorem calm_snoc {h : List Edge} {e : Edge} (calm : Calm (monAt installed h).session)
    (noWire : (rxc installed e).getD .empty = .empty) :
    Calm (monAt installed (h ++ [e])).session := by
  obtain ⟨ins, session, _, wire, _⟩ := Contracts.Reply.observe_shape (monAt installed h) e
  change Calm (monitor installed (history (h ++ [e]))).session
  simp only [monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change Calm (observe installed (monAt installed h) e).session
  rw [session]
  exact calm_inputs calm (wire.trans noWire)

/-- An edge stretch without session read data keeps `Calm` of the monitor's session. -/
theorem calm_append {h rest : List Edge} (calm : Calm (monAt installed h).session)
    (noWire : ∀ e ∈ rest, (rxc installed e).getD .empty = .empty) :
    Calm (monAt installed (h ++ rest)).session := by
  induction rest generalizing h with
  | nil => simpa using calm
  | cons e rest ih =>
    rw [← List.singleton_append, ← List.append_assoc]
    exact ih (calm_snoc calm (noWire e List.mem_cons_self)) (fun x m => noWire x (.tail _ m))

theorem calm_fail {s : Session} {next : Phase} (calm : Calm s) (phase : s.phase = .sending fail next) :
    next = .paused := by
  have c := calm.2
  rw [phase] at c
  exact c.1 rfl

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
