import ProvableZdr.Gate.Proof.BootModel
import ProvableZdr.Gate.Contracts.Attempt.Observe

/-! The frozen monitor at LOAD, as pure statements about `observe`.

`create_reply_observe` is the monitor's step on the completion of the creating open: in
`.creating` with no active attempt, the edge reaches `fileStep`, which checks the path,
flags and mode and feeds `.fileResult (n ≥ 0)`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt (feed_def fileStep_def advance_def drain_def emit_def sendFrame_def reading_def pause_def
  noChild_def sealBeforeSleep_def)

expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.rejectLoad as rejectLoad_def

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

/-- The monitor's check of the creating open's arguments. -/
def createGood (e : Edge) (c : Call) : Bool :=
  memory e.before pid1 c.args.arg1.toNat 3 == some ("/m".toUTF8.push 0) &&
    c.args.arg2 == 0x800c1 && c.args.arg3 == 0o444

/-- The completion of the creating open in `.creating`: the only change is the
`fileStep` feed of `.fileResult (n ≥ 0)`, after the argument check. -/
theorem create_reply_observe {m : Model} {a : Monitor} {e : Edge} {c : Call} {n : Int} {kw keys}
    (phase : a.session.phase = .creating kw keys) (idle : a.active = none)
    (out : e.events.filterMap m.vsock.output = []) (nsm : m.nsm.observe e = ([],[]))
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2) (flags : c.args.arg2 = 0x800c1)
    (result : c.result = some n) :
    observe m a e = Feed {a with valid := a.valid && createGood e c, fileBytes := 0}
      (.fileResult (decide (n ≥ 0))) := by
  unfold observe
  simp only [Id.run, out, nsm, call, pid, nr, flags, result]
  simp [fileStep_def, phase, nr, createGood]
  rw [idle]
  rfl

/-- A drain with less than a header buffered changes nothing. -/
theorem drain_short (fuel : Nat) {s : Session} (short : s.pending.size < 8) :
    (privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain) fuel s = s := by
  cases fuel with
  | zero => rw [drain_def]
  | succ n =>
    rw [drain_def]
    simp [Id.run, short]
    rfl

/-- The session's step on the create result from `.creating`, with less than a header buffered. -/
theorem create_step {s : Session} {kw keys} (phase : s.phase = .creating kw keys)
    (short : s.pending.size < 8) (ok : Bool) :
    step s (.fileResult ok) = if ok then {s with phase := .weights kw keys 0}
      else {s with phase := .sending fail .paused, actions := s.actions.push (.send fail)} := by
  rcases s with ⟨life,ph,pending,actions⟩
  cases phase
  unfold step
  cases ok
  · simp only [advance_def, rejectLoad_def, sendFrame_def, emit_def, Bool.false_eq_true, ↓reduceIte]
    exact drain_short _ (by exact short)
  · simp only [advance_def, ↓reduceIte]
    exact drain_short _ (by exact short)

/-- `feed` of the create result from `.creating` only replaces the session. -/
theorem create_feed {a : Monitor} {kw keys} (phase : a.session.phase = .creating kw keys)
    (short : a.session.pending.size < 8) (ok : Bool) :
    Feed a (.fileResult ok) = {a with session := step a.session (.fileResult ok)} := by
  rw [feed_def]
  have next := create_step phase short ok
  cases ok <;> simp [Id.run, phase, next] <;> rfl

/-- The monitor after the create completion, field by field. -/
theorem create_reply_fields {m : Model} {h : List Edge} {e : Edge} {c : Call} {n : Int} {kw keys}
    (phase : (monitor m ⟨h, none⟩).session.phase = .creating kw keys)
    (idle : (monitor m ⟨h, none⟩).active = none)
    (short : (monitor m ⟨h, none⟩).session.pending.size < 8)
    (out : e.events.filterMap m.vsock.output = []) (nsm : m.nsm.observe e = ([],[]))
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2) (flags : c.args.arg2 = 0x800c1)
    (result : c.result = some n) :
    let a := monitor m ⟨h, none⟩
    let b := monitor m ⟨h ++ [e], none⟩
    b.session = (if decide (n ≥ 0) then {a.session with phase := .weights kw keys 0}
      else {a.session with phase := .sending fail .paused, actions := a.session.actions.push (.send fail)}) ∧
    b.valid = (a.valid && createGood e c) ∧ b.attempts = a.attempts ∧ b.active = a.active ∧
    b.truncateAttempted = a.truncateAttempted ∧ b.pos = a.pos + 1 := by
  intro a b
  have fold : b = {observe m a e with pos := a.pos + 1} := by
    simp only [b, a, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have seen := create_reply_observe (m := m) phase idle out nsm call pid nr flags result
  have fed := create_feed (a := {a with valid := a.valid && createGood e c, fileBytes := 0})
    phase short (decide (n ≥ 0))
  rw [fold, seen, fed]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  exact create_step phase short _

/-! ### Frame parsing -/

private theorem byte_shift (a b : ByteArray) {p : Nat} (room : p < b.size) :
    (a ++ b)[a.size + p]! = b[p]! := by
  rw [getElem!_pos (a ++ b) (a.size + p) (by rw [ByteArray.size_append]; omega),
    getElem!_pos b p room, ByteArray.getElem_append_right (by omega)]
  simp

private theorem extract_shift (a b : ByteArray) (i j : Nat) :
    (a ++ b).extract (a.size + i) (a.size + j) = b.extract i j := ByteArray.extract_append_size_add

/-- Parsing the suffix of an appended array reads the same frames. -/
theorem go_shift (a b : ByteArray) (fuel p : Nat) :
    records.go (a ++ b) fuel (a.size + p) = records.go b fuel p := by
  induction fuel generalizing p with
  | zero => simp [records.go]
  | succ n ih =>
    have size : (a ++ b).size = a.size + b.size := ByteArray.size_append ..
    simp only [records.go, Id.run]
    by_cases room : p + 8 ≤ b.size
    · have magic := extract_shift a b p (p+3)
      have len := extract_shift a b (p+4) (p+8)
      have byte := byte_shift a b (p := p+3) (by omega)
      rw [show a.size + p + 3 = a.size + (p+3) by omega, magic,
        show a.size + p + 4 = a.size + (p+4) by omega, show a.size + p + 8 = a.size + (p+8) by omega, len, byte]
      generalize Hpke.fromBE (b.extract (p + 4) (p + 8)) = k
      rw [show a.size + (p+8) + k = a.size + (p+8+k) by omega, extract_shift, ih, size]
      have c1 : (a.size + (p + 8) > a.size + b.size) ↔ (p + 8 > b.size) := by omega
      have c2 : (a.size + (p + 8 + k) > a.size + b.size) ↔ (p + 8 + k > b.size) := by omega
      simp only [c1, c2]
    · have near : p + 8 > b.size := by omega
      simp [near]
      intro _
      omega

/-- Fuel beyond one step per remaining eight bytes does not change the parse. -/
theorem go_fuel (b : ByteArray) : ∀ (m k p : Nat), b.size < p + 8 * (m + 1) →
    records.go b (m + k) p = records.go b m p := by
  intro m
  induction m with
  | zero =>
    intro k p small
    cases k with
    | zero => rfl
    | succ k =>
      have far : p + 8 > b.size := by omega
      simp [records.go, Id.run, far] <;> rfl
  | succ m ih =>
    intro k p small
    rw [show m + 1 + k = (m + k) + 1 by omega]
    simp only [records.go, Id.run]
    generalize Hpke.fromBE (b.extract (p + 4) (p + 8)) = n
    rw [ih k (p + 8 + n) (by omega)]

private theorem extract_before (a b : ByteArray) (i j : Nat) (fit : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le fit,
    show b.extract (i - a.size) 0 = .empty from ByteArray.extract_eq_empty_iff.mpr (by simp),
    ByteArray.append_empty]

/-- A complete frame with a valid header parses as one record before its continuation. -/
theorem records_frame (c tail : ByteArray) (n : Nat) (size : c.size = 8 + n)
    (magic : c.extract 0 3 = "ZG1".toUTF8) (len : Hpke.fromBE (c.extract 4 8) = n) :
    records (c ++ tail) = ⟨c[3]!, c.extract 8 (8+n)⟩ :: records tail := by
  unfold records
  have total : (c ++ tail).size = 8 + n + tail.size := by rw [ByteArray.size_append, size]
  rw [total, show (8 + n + tail.size) / 8 = (n + tail.size) / 8 + 1 by omega]
  simp only [records.go, Id.run]
  have m3 := extract_before c tail 0 3 (by omega)
  have l8 := extract_before c tail 4 8 (by omega)
  have b8 := extract_before c tail 8 (8 + n) (by omega)
  have byte : (c ++ tail)[3]! = c[3]! := by
    rw [getElem!_pos (c ++ tail) 3 (by rw [total]; omega), getElem!_pos c 3 (by omega),
      ByteArray.getElem_append_left (by omega)]
  rw [show (0 : Nat) + 3 = 3 from rfl, m3, magic, show (0 : Nat) + 4 = 4 from rfl,
    show (0 : Nat) + 8 = 8 from rfl, l8, len, byte, b8, total]
  have rest : records.go (c ++ tail) ((n + tail.size) / 8) (8 + n) = records.go tail (tail.size / 8) 0 := by
    rw [show 8 + n = c.size + 0 by omega, go_shift,
      show (n + tail.size) / 8 = tail.size / 8 + ((n + tail.size) / 8 - tail.size / 8) by omega,
      go_fuel tail _ _ 0 (by omega)]
  simp only [rest]
  have h1 : ¬ (8 + n + tail.size < 8) := by omega
  have h2 : ¬ (8 + n + tail.size < 8 + n) := by omega
  simp [h1, h2]
  rfl

/-- `X` is a sequence of complete frames: it parses to `fs` before any continuation. -/
def Parses (X : ByteArray) (fs : List Frame) : Prop :=
  ∀ tail, records (X ++ tail) = fs ++ records tail

theorem Parses.empty : Parses .empty [] := by
  intro tail
  simp

theorem Parses.frame {X : ByteArray} {fs : List Frame} (p : Parses X fs) {c : ByteArray} {n : Nat}
    (size : c.size = 8 + n) (magic : c.extract 0 3 = "ZG1".toUTF8)
    (len : Hpke.fromBE (c.extract 4 8) = n) :
    Parses (X ++ c) (fs ++ [⟨c[3]!, c.extract 8 (8+n)⟩]) := by
  intro tail
  rw [ByteArray.append_assoc, p, records_frame c tail n size magic len]
  simp

/-! ### The consumed frames from ATTEST to the creating open -/

local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Pause" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch as dispatch_def

/-- The phases from ATTEST to the creating open, including frames sent from them. -/
def Fam : Phase → Prop
  | .attest | .drawing .. | .nsm _ | .load _ | .creating .. => True
  | .sending _ next => Fam next
  | _ => False

/-- The LOAD key of a phase that can reach `.creating` within one edge. -/
def LoadPhase (key : ByteArray) : Phase → Prop
  | .nsm k | .load k => k = key
  | .sending _ next => LoadPhase key next
  | _ => False

/-- Frames the monitor dispatched without leaving `p`: well formed, not of kind `tag`. -/
def Skips (p : Phase) (tag : UInt8) (fs : List Frame) : Prop :=
  ∀ f ∈ fs, lengthOk p f.kind f.body.size = true ∧ f.kind ≠ tag

/-- The frame the monitor dispatched to leave `p`. -/
def Opens (p : Phase) (tag : UInt8) (f : Frame) : Prop :=
  lengthOk p f.kind f.body.size = true ∧ f.kind = tag

/-- `lengthOk` does not read the LOAD key. -/
theorem lengthOk_load (k k' : ByteArray) (tag : UInt8) (n : Nat) :
    lengthOk (.load k) tag n = lengthOk (.load k') tag n := rfl

/-- ATTEST has been dispatched and the frames since are well formed and not LOAD. The LOAD key
does not enter `lengthOk`, so the empty key stands for it. -/
def Loading (fs : List Frame) : Prop :=
  ∃ A att L, fs = A ++ att :: L ∧ Skips .attest 1 A ∧ Opens .attest 1 att ∧ Skips (.load .empty) 4 L

/-- The consumed frames of each phase. At `.creating` the LOAD key satisfies `hist`. -/
def Shape (hist : ByteArray → Prop) : Phase → List Frame → Prop
  | .attest, fs => Skips .attest 1 fs
  | .drawing .., fs => Loading fs
  | .nsm _, fs => Loading fs
  | .load _, fs => Loading fs
  | .creating kw keys, fs => ∃ k, hist k ∧ ∃ A att L ld, fs = A ++ att :: (L ++ [ld]) ∧
      Skips .attest 1 A ∧ Opens .attest 1 att ∧ Skips (.load .empty) 4 L ∧
      Opens (.load .empty) 4 ld ∧ openLoad k ld.body = some (kw, keys)
  | .sending _ next, fs => Shape hist next fs
  | _, _ => True

/-- Received bytes `S` are the consumed frames followed by the session's pending bytes. -/
def Tracked (hist : ByteArray → Prop) (s : Session) (S : ByteArray) : Prop :=
  Fam s.phase → ∃ X fs, S = X ++ s.pending ∧ Parses X fs ∧ Shape hist s.phase fs

def wireOf : Input → ByteArray
  | .wire b => b
  | _ => .empty

theorem tracked_initial (hist : ByteArray → Prop) : Tracked hist {} .empty :=
  fun _ => ⟨.empty, [], by simp, Parses.empty, by simp [Shape, Skips]⟩

theorem drain_succ (fuel : Nat) (s : Session) :
    Drain (fuel+1) s =
      if !Reading s.phase || s.pending.size < 8 then s
      else if s.pending.extract 0 3 != "ZG1".toUTF8 ||
          !lengthOk s.phase s.pending[3]! (Hpke.fromBE (s.pending.extract 4 8)) then Pause s
      else if s.pending.size < 8 + Hpke.fromBE (s.pending.extract 4 8) then s
      else Drain fuel (Dispatch
        {s with pending := (s.pending.extract (8 + Hpke.fromBE (s.pending.extract 4 8)) s.pending.size)}
        ⟨s.pending[3]!, s.pending.extract 8 (8 + Hpke.fromBE (s.pending.extract 4 8))⟩) := by
  rw [drain_def]
  rfl

theorem pause_phase (s : Session) : (Pause s).phase = .truncating := by
  rw [pause_def]

local notation "SendFrame" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.sendFrame

theorem sendFrame_phase (s : Session) (f : Frame) (next : Phase) :
    (SendFrame s f next).phase = .sending f next := by
  rw [sendFrame_def, emit_def]

theorem sendFrame_pending (s : Session) (f : Frame) (next : Phase) :
    (SendFrame s f next).pending = s.pending := by
  rw [sendFrame_def, emit_def]

/-- Dispatch in ATTEST: the ATTEST frame starts the draw; any other frame is refused. -/
theorem dispatch_attest {s : Session} {f : Frame} (ph : s.phase = .attest) :
    (Dispatch s f).pending = s.pending ∧
    (f.kind = 1 → (Dispatch s f).phase = .drawing f.body 0) ∧
    (f.kind ≠ 1 → (Dispatch s f).phase = .sending fail .attest) := by
  refine ⟨?_, fun k => ?_, fun k => ?_⟩ <;> rw [dispatch_def] <;> split <;>
    simp_all [sendFrame_phase, sendFrame_pending, emit_def, sendFrame_def]

/-- Dispatch in LOAD: the LOAD frame either opens or is rejected; any other frame is refused. -/
theorem dispatch_load {s : Session} {f : Frame} {k : ByteArray} (ph : s.phase = .load k) :
    (Dispatch s f).pending = s.pending ∧
    (f.kind = 4 → (∃ kw keys, openLoad k f.body = some (kw, keys) ∧
        (Dispatch s f).phase = .creating kw keys) ∨ (Dispatch s f).phase = .sending fail .paused) ∧
    (f.kind ≠ 4 → (Dispatch s f).phase = .sending fail (.load k)) := by
  refine ⟨?_, fun kind => ?_, fun kind => ?_⟩ <;> rw [dispatch_def] <;> split <;>
    simp_all [sendFrame_phase, sendFrame_pending, emit_def, sendFrame_def, rejectLoad_def]
  all_goals (split <;> simp_all [emit_def, sendFrame_def, rejectLoad_def])

/-- One dispatch from ATTEST or LOAD keeps the account of consumed frames. -/
theorem dispatch_tracked {hist : ByteArray → Prop} {s : Session} {X : ByteArray} {fs : List Frame}
    {n : Nat} (fam : Fam s.phase) (rd : Reading s.phase = true) (shape : Shape hist s.phase fs)
    (parse : Parses X fs) (room : 8 + n ≤ s.pending.size)
    (magic : s.pending.extract 0 3 = "ZG1".toUTF8) (len : Hpke.fromBE (s.pending.extract 4 8) = n)
    (ok : lengthOk s.phase s.pending[3]! n = true) (keys : ∀ k, LoadPhase k s.phase → hist k) :
    Tracked hist (Dispatch {s with pending := (s.pending.extract (8+n) s.pending.size)}
      ⟨s.pending[3]!, s.pending.extract 8 (8+n)⟩) (X ++ s.pending) := by
  obtain ⟨life, phase, b, actions⟩ := s
  simp only at room magic len ok fam rd shape keys ⊢
  have csize : (b.extract 0 (8+n)).size = 8 + n := by simp; omega
  have cmagic : (b.extract 0 (8+n)).extract 0 3 = "ZG1".toUTF8 := by
    rw [ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_eq_left (by omega)]
    exact magic
  have clen : Hpke.fromBE ((b.extract 0 (8+n)).extract 4 8) = n := by
    rw [ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_eq_left (by omega)]
    exact len
  have cbyte : (b.extract 0 (8+n))[3]! = b[3]! := by
    rw [getElem!_pos (b.extract 0 (8+n)) 3 (by omega), getElem!_pos b 3 (by omega)]
    simp [ByteArray.getElem_extract]
  have cbody : (b.extract 0 (8+n)).extract 8 (8+n) = b.extract 8 (8+n) := by
    rw [ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_self]
  have split : b.extract 0 (8+n) ++ b.extract (8+n) b.size = b := by
    rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right room,
      ByteArray.extract_zero_size]
  have parse' := parse.frame csize cmagic clen
  rw [cbyte, cbody] at parse'
  have body : (b.extract 8 (8+n)).size = n := by simp; omega
  generalize hf : (⟨b[3]!, b.extract 8 (8+n)⟩ : Frame) = f at parse' ⊢
  have fkind : f.kind = b[3]! := by rw [← hf]
  have fbody : f.body.size = n := by rw [← hf]; exact body
  rw [← fkind, ← fbody] at ok
  have total : X ++ b = (X ++ b.extract 0 (8+n)) ++ b.extract (8+n) b.size := by
    rw [ByteArray.append_assoc, split]
  have which : phase = .attest ∨ ∃ k, phase = .load k := by
    cases phase <;> simp_all [Fam, reading_def]
  intro famNext
  rcases which with rfl | ⟨k, rfl⟩
  · obtain ⟨pend, one, other⟩ :=
      dispatch_attest (s := ⟨life, .attest, b.extract (8+n) b.size, actions⟩) (f := f) rfl
    refine ⟨X ++ b.extract 0 (8+n), fs ++ [f], by rw [pend]; exact total, parse', ?_⟩
    by_cases kind : f.kind = 1
    · rw [one kind]
      exact ⟨fs, f, [], by simp, shape, ⟨ok, kind⟩, by simp [Skips]⟩
    · rw [other kind]
      intro g mem
      rcases List.mem_append.mp mem with old | new
      · exact shape g old
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨ok, kind⟩
  · obtain ⟨pend, four, other⟩ :=
      dispatch_load (s := ⟨life, .load k, b.extract (8+n) b.size, actions⟩) (f := f) rfl
    obtain ⟨A, att, L, rfl, skipA, openAtt, skipL⟩ := shape
    rw [lengthOk_load k .empty] at ok
    by_cases kind : f.kind = 4
    · rcases four kind with ⟨kw, ks, opened, phaseNext⟩ | rejected
      · refine ⟨X ++ b.extract 0 (8+n), _, by rw [pend]; exact total, parse', ?_⟩
        rw [phaseNext]
        exact ⟨k, keys k rfl, A, att, L, f, by simp, skipA, openAtt, skipL, ⟨ok, kind⟩, opened⟩
      · exfalso
        rw [rejected] at famNext
        exact famNext
    · refine ⟨X ++ b.extract 0 (8+n), _, by rw [pend]; exact total, parse', ?_⟩
      rw [other kind]
      refine ⟨A, att, L ++ [f], by simp, skipA, openAtt, ?_⟩
      intro g mem
      rcases List.mem_append.mp mem with old | new
      · exact skipL g old
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨ok, kind⟩

/-- A dispatch reaches ATTEST's or LOAD's phases only from them. -/
theorem dispatch_fam (s : Session) (f : Frame) (fam : Fam (Dispatch s f).phase) : Fam s.phase := by
  revert fam
  rw [dispatch_def]
  split <;> (repeat' split) <;> intro fam <;>
    simp_all [Fam, emit_def, sendFrame_def, rejectLoad_def, pause_def]

/-- `advance` reaches ATTEST's or LOAD's phases only from them. -/
theorem advance_fam (s : Session) (i : Input) (fam : Fam (Advance s i).phase) : Fam s.phase := by
  revert fam
  rw [advance_def]
  split <;> (try simp only [noChild_def, sealBeforeSleep_def]) <;> (repeat' split) <;> intro fam <;>
    simp_all [Fam, emit_def, sendFrame_def, rejectLoad_def, pause_def]

/-- ATTEST's and LOAD's reading phases. -/
theorem reading_fam {p : Phase} (fam : Fam p) (rd : Reading p = true) : p = .attest ∨ ∃ k, p = .load k := by
  cases p <;> simp_all [Fam, reading_def]

/-- A dispatch from ATTEST or LOAD never lands in `.load`. -/
theorem dispatch_not_load {s : Session} {f : Frame} (fam : Fam s.phase) (rd : Reading s.phase = true)
    (k : ByteArray) : (Dispatch s f).phase ≠ .load k := by
  rcases reading_fam fam rd with ph | ⟨k', ph⟩
  · obtain ⟨_, one, other⟩ := dispatch_attest (f := f) ph
    by_cases kind : f.kind = 1
    · rw [one kind]; simp
    · rw [other kind]; simp
  · obtain ⟨_, four, other⟩ := dispatch_load (f := f) ph
    by_cases kind : f.kind = 4
    · rcases four kind with ⟨kw, ks, _, phaseNext⟩ | rejected
      · rw [phaseNext]; simp
      · rw [rejected]; simp
    · rw [other kind]; simp

/-- The state a drain dispatches: the first frame, of body length `n`, off the pending bytes. -/
def dispatchNext (s : Session) (n : Nat) : Session :=
  Dispatch {s with pending := (s.pending.extract (8+n) s.pending.size)}
    ⟨s.pending[3]!, s.pending.extract 8 (8+n)⟩

/-- One drain step: stop, pause, or dispatch one complete frame. -/
theorem drain_step (fuel : Nat) (s : Session) :
    Drain (fuel+1) s = s ∨ Drain (fuel+1) s = Pause s ∨
    ∃ n, Reading s.phase = true ∧ 8 + n ≤ s.pending.size ∧ s.pending.extract 0 3 = "ZG1".toUTF8 ∧
      Hpke.fromBE (s.pending.extract 4 8) = n ∧ lengthOk s.phase s.pending[3]! n = true ∧
      Drain (fuel+1) s = Drain fuel (dispatchNext s n) := by
  rw [drain_succ]
  split
  · exact .inl rfl
  · rename_i c1
    split
    · exact .inr (.inl rfl)
    · rename_i c2
      split
      · exact .inl rfl
      · rename_i c3
        right; right
        refine ⟨_, ?_, Nat.le_of_not_lt c3, ?_, rfl, ?_, rfl⟩
        · cases hr : Reading s.phase
          · rw [hr] at c1; exact absurd rfl c1
          · rfl
        · cases hb : (s.pending.extract 0 3 != "ZG1".toUTF8)
          · exact bne_eq_false_iff_eq.mp hb
          · rw [hb] at c2; exact absurd rfl c2
        · cases hl : lengthOk s.phase s.pending[3]! (Hpke.fromBE (s.pending.extract 4 8))
          · rw [hl] at c2; simp at c2
          · rfl

/-- A drain reaches ATTEST's or LOAD's phases only from them. -/
theorem drain_fam : ∀ (fuel : Nat) (s : Session), Fam (Drain fuel s).phase → Fam s.phase := by
  intro fuel
  induction fuel with
  | zero => intro s fam; rw [drain_def] at fam; exact fam
  | succ fuel ih =>
    intro s fam
    rcases drain_step fuel s with eq | eq | ⟨n, -, -, -, -, -, eq⟩
    · rw [eq] at fam; exact fam
    · rw [eq, pause_phase] at fam; simp [Fam] at fam
    · rw [eq] at fam
      exact dispatch_fam {s with pending := (s.pending.extract (8+n) s.pending.size)}
        ⟨s.pending[3]!, s.pending.extract 8 (8+n)⟩ (ih (dispatchNext s n) fam)

/-- A drain keeps the account of consumed frames; only LOAD's own phase opens LOAD. -/
theorem drain_tracked {hist : ByteArray → Prop} : ∀ (fuel : Nat) (s : Session) (S : ByteArray),
    Tracked hist s S → (∀ k, s.phase = .load k → hist k) → Tracked hist (Drain fuel s) S := by
  intro fuel
  induction fuel with
  | zero => intro s S t _; rw [drain_def]; exact t
  | succ fuel ih =>
    intro s S t keys
    rcases drain_step fuel s with eq | eq | ⟨n, rd, room, magic, len, ok, eq⟩
    · rw [eq]; exact t
    · rw [eq]; intro fam; rw [pause_phase] at fam; simp [Fam] at fam
    · rw [eq]
      by_cases fam : Fam s.phase
      · obtain ⟨X, fs, eqS, parse, shape⟩ := t fam
        have lk : ∀ k, LoadPhase k s.phase → hist k := by
          intro k lp
          rcases reading_fam fam rd with ph | ⟨k', ph⟩
          · rw [ph] at lp; simp [LoadPhase] at lp
          · rw [ph] at lp
            simp only [LoadPhase] at lp
            subst lp
            exact keys _ ph
        have next : Tracked hist (dispatchNext s n) S := by
          rw [eqS]; exact dispatch_tracked fam rd shape parse room magic len ok lk
        refine ih (dispatchNext s n) S next ?_
        intro k ph
        exact absurd ph (dispatch_not_load (s := {s with pending := (s.pending.extract (8+n) s.pending.size)})
          (f := ⟨s.pending[3]!, s.pending.extract 8 (8+n)⟩) fam rd k)
      · intro famRes
        exact absurd (dispatch_fam {s with pending := (s.pending.extract (8+n) s.pending.size)}
          ⟨s.pending[3]!, s.pending.extract 8 (8+n)⟩ (drain_fam fuel (dispatchNext s n) famRes)) fam

/-! ### One session step, and the inputs of one edge -/

local macro "advance_cases" : tactic => `(tactic|
  (rw [advance_def]
   split <;> (try simp only [noChild_def, sealBeforeSleep_def]) <;> (repeat' split)))

/-- `advance` appends the wire bytes and otherwise keeps the pending bytes. -/
theorem advance_pending (s : Session) (i : Input) (fam : Fam (Advance s i).phase) :
    (Advance s i).pending = s.pending ++ wireOf i := by
  revert fam
  advance_cases
  all_goals intro fam
  all_goals first
    | (simp_all [Fam, wireOf, emit_def, sendFrame_def, rejectLoad_def, pause_def]; done)
    | (cases i <;> simp_all [Fam, wireOf, emit_def, sendFrame_def, rejectLoad_def, pause_def])

/-- `advance` keeps the consumed frames' shape. -/
theorem advance_shape {hist : ByteArray → Prop} (s : Session) (i : Input) {fs : List Frame}
    (fam : Fam (Advance s i).phase) (shape : Shape hist s.phase fs) :
    Shape hist (Advance s i).phase fs := by
  revert fam shape
  advance_cases
  all_goals intro fam shape
  all_goals simp_all [Fam, Shape, emit_def, sendFrame_def, rejectLoad_def, pause_def]

theorem advance_tracked {hist : ByteArray → Prop} {s : Session} {S : ByteArray} (i : Input)
    (t : Tracked hist s S) : Tracked hist (Advance s i) (S ++ wireOf i) := by
  intro famRes
  obtain ⟨X, fs, eq, parse, shape⟩ := t (advance_fam s i famRes)
  refine ⟨X, fs, ?_, parse, advance_shape s i famRes shape⟩
  rw [eq, ByteArray.append_assoc, advance_pending s i famRes]

/-- `advance` lands in `.load k` only from a phase with LOAD key `k`. -/
theorem advance_load_key (s : Session) (i : Input) {k : ByteArray}
    (ph : (Advance s i).phase = .load k) : LoadPhase k s.phase := by
  revert ph
  advance_cases
  all_goals intro ph
  all_goals simp_all [LoadPhase, emit_def, sendFrame_def, rejectLoad_def, pause_def]

/-- Without a key draw, `advance` keeps the LOAD key of its phase. -/
theorem advance_loadPhase (s : Session) (i : Input) (nd : ∀ b, i ≠ .draw b) {k : ByteArray}
    (lp : LoadPhase k (Advance s i).phase) : LoadPhase k s.phase := by
  revert lp
  advance_cases
  all_goals intro lp
  all_goals simp_all [LoadPhase, emit_def, sendFrame_def, rejectLoad_def, pause_def]

theorem dispatch_loadPhase (s : Session) (f : Frame) {k : ByteArray}
    (lp : LoadPhase k (Dispatch s f).phase) : LoadPhase k s.phase := by
  revert lp
  rw [dispatch_def]
  split <;> (repeat' split) <;> intro lp <;>
    simp_all [LoadPhase, emit_def, sendFrame_def, rejectLoad_def, pause_def]

theorem drain_loadPhase {k : ByteArray} : ∀ (fuel : Nat) (s : Session),
    LoadPhase k (Drain fuel s).phase → LoadPhase k s.phase := by
  intro fuel
  induction fuel with
  | zero => intro s lp; rw [drain_def] at lp; exact lp
  | succ fuel ih =>
    intro s lp
    rcases drain_step fuel s with eq | eq | ⟨n, -, -, -, -, -, eq⟩
    · rw [eq] at lp; exact lp
    · rw [eq, pause_phase] at lp; simp [LoadPhase] at lp
    · rw [eq] at lp
      exact dispatch_loadPhase {s with pending := (s.pending.extract (8+n) s.pending.size)}
        ⟨s.pending[3]!, s.pending.extract 8 (8+n)⟩ (ih (dispatchNext s n) lp)

theorem step_loadPhase (s : Session) (i : Input) (nd : ∀ b, i ≠ .draw b) {k : ByteArray}
    (lp : LoadPhase k (step s i).phase) : LoadPhase k s.phase := by
  unfold step at lp
  exact advance_loadPhase s i nd (drain_loadPhase _ _ lp)

theorem step_tracked {hist : ByteArray → Prop} {s : Session} {S : ByteArray} (i : Input)
    (t : Tracked hist s S) (keys : ∀ k, LoadPhase k s.phase → hist k) :
    Tracked hist (step s i) (S ++ wireOf i) := by
  unfold step
  exact drain_tracked _ _ _ (advance_tracked i t) (fun k ph => keys k (advance_load_key s i ph))

def wires : List Input → ByteArray
  | [] => .empty
  | i :: is => wireOf i ++ wires is

/-- The inputs of one edge: only the last may draw a key. -/
theorem steps_tracked {hist : ByteArray → Prop} : ∀ (inputs : List Input) (s : Session) (S : ByteArray),
    Tracked hist s S → (∀ k, LoadPhase k s.phase → hist k) →
    (∀ x ∈ inputs.dropLast, ∀ b, x ≠ .draw b) →
    Tracked hist (inputs.foldl step s) (S ++ wires inputs)
  | [], s, S, t, _, _ => by simpa [wires] using t
  | [i], s, S, t, keys, _ => by
    simpa [wires] using step_tracked i t keys
  | i :: j :: rest, s, S, t, keys, nd => by
    have ni : ∀ b, i ≠ .draw b := nd i (by simp)
    have next := steps_tracked (j :: rest) (step s i) (S ++ wireOf i) (step_tracked i t keys)
      (fun k lp => keys k (step_loadPhase s i ni lp))
      (fun x mem => nd x (by simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ mem))
    simpa [wires, ByteArray.append_assoc] using next

/-! ### One edge of the monitor -/

local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

theorem feed_session (a : Monitor) (i : Input) : (Feed a i).session = step a.session i := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | rfl
    | exact Contracts.Attempt.modifyAttempt_session _ _
    | (simp_all; done)
    | (simp_all [Contracts.Attempt.modifyAttempt_session]; done)

theorem acceptBytes_session (a : Monitor) (bs : ByteArray) : (acceptBytes a bs).session = a.session := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first
    | rfl
    | exact Contracts.Attempt.modifyAttempt_session _ _
    | (simp_all [Contracts.Attempt.modifyAttempt_session]; done)

/-- Before the call of an edge: only NSM replies have been fed. -/
structure Early (a b : Monitor) : Prop where
  holds : ∃ raws : List ByteArray, b.session = (raws.map Input.nsm).foldl step a.session

/-- At the end of an edge without a session read: NSM replies, then at most one input, or
`.fatal` and a truncate result; no wire bytes. -/
structure Late (a b : Monitor) : Prop where
  holds : ∃ (raws : List ByteArray) (tail : List Input),
    b.session = (raws.map Input.nsm ++ tail).foldl step a.session ∧ wires tail = .empty ∧
    ∀ x ∈ tail.dropLast, ∀ bs, x ≠ .draw bs

/-- At the end of an edge with a session read of `bs`. -/
structure Fed (a : Monitor) (bs : ByteArray) (b : Monitor) : Prop where
  holds : ∃ raws : List ByteArray, b.session = (raws.map Input.nsm ++ [Input.wire bs]).foldl step a.session

theorem Early.self (a : Monitor) : Early a a := ⟨[], rfl⟩

theorem Early.congr {a b c : Monitor} (h : Early a b) (same : c.session = b.session) : Early a c := by
  obtain ⟨raws, eq⟩ := h.holds
  exact ⟨raws, same.trans eq⟩

theorem Early.nsm {a b : Monitor} (h : Early a b) (raw : ByteArray) : Early a (Feed b (.nsm raw)) := by
  obtain ⟨raws, eq⟩ := h.holds
  refine ⟨raws ++ [raw], ?_⟩
  rw [feed_session, eq]
  simp [List.foldl_append]

theorem Late.of_early {a b c : Monitor} (h : Early a b) (same : c.session = b.session) : Late a c := by
  obtain ⟨raws, eq⟩ := h.holds
  exact ⟨raws, [], by simpa using same.trans eq, rfl, by simp⟩

theorem Late.feed_after {a b c : Monitor} {x : Input} (h : Early a b) (same : c.session = b.session)
    (w : wireOf x = .empty) : Late a (Feed c x) := by
  obtain ⟨raws, eq⟩ := h.holds
  refine ⟨raws, [x], ?_, by simp only [wires]; rw [ByteArray.append_empty, w], by simp⟩
  rw [feed_session, same, eq]
  simp [List.foldl_append]

theorem Late.fatal_after {a b c : Monitor} {y : Input} (h : Early a b)
    (same : c.session = (Feed b .fatal).session) (w : wireOf y = .empty) : Late a (Feed c y) := by
  obtain ⟨raws, eq⟩ := h.holds
  refine ⟨raws, [.fatal, y], ?_, by simp only [wires]; rw [w, ByteArray.append_empty, ByteArray.append_empty]; rfl, ?_⟩
  · rw [feed_session, same, feed_session, eq]
    simp [List.foldl_append]
  · intro x mem bs
    simp at mem
    subst mem
    simp

theorem Fed.wire {a b c : Monitor} {bs : ByteArray} (h : Early a b) (same : c.session = b.session) :
    Fed a bs (Feed c (.wire bs)) := by
  obtain ⟨raws, eq⟩ := h.holds
  refine ⟨raws, ?_⟩
  rw [feed_session, same, eq]
  simp [List.foldl_append]

theorem wireOf_ite {p : Prop} [Decidable p] {x y : Input} (hx : wireOf x = .empty)
    (hy : wireOf y = .empty) : wireOf (if p then x else y) = .empty := by
  split <;> assumption

theorem Late.fileStep {a b : Monitor} {e : Edge} {c : Call} {n : Int} (h : Early a b) :
    Late a (FileStep b e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact Late.of_early h rfl
    | exact Late.feed_after h rfl rfl

theorem Late.requestStep {a b : Monitor} {q : Attempt} {e : Edge} {c : Call} {n : Int}
    (h : Early a b) : Late a (RequestStep b q e c n) := by
  rw [Contracts.Attempt.requestStep_def]
  generalize requestDeadlines = deadlines
  dsimp only [Id.run]
  repeat' split
  all_goals first
    | exact Late.of_early h rfl
    | exact Late.of_early h (Contracts.Attempt.modifyAttempt_session _ _)
    | exact Late.feed_after h rfl rfl
    | exact Late.feed_after h (Contracts.Attempt.modifyAttempt_session _ _) rfl
    | exact Late.feed_after h rfl (wireOf_ite rfl rfl)
    | exact Late.feed_after h (Contracts.Attempt.modifyAttempt_session _ _) (wireOf_ite rfl rfl)

theorem bind_forIn2 {P Q : Monitor → Prop} {α : Type} (L : List α) (init : Monitor)
    (body : α → Monitor → Id (ForInStep Monitor)) (k : Monitor → Id Monitor) (h0 : P init)
    (hb : ∀ x b, P b → P (ForInStep.value (body x b))) (hk : ∀ b, P b → Q (k b)) :
    Q (bind (forIn L init body) k) :=
  hk _ (Contracts.Attempt.inv_forIn L init body h0 hb)

theorem jp1_staged {P Q : Monitor → Prop} {v : PUnit → Monitor → Id Monitor}
    {body : (PUnit → Monitor → Id Monitor) → Id Monitor}
    (hv : ∀ r b, P b → Q (v r b)) (hb : ∀ J : PUnit → Monitor → Id Monitor, (∀ r b, P b → Q (J r b)) → Q (body J)) :
    Q (have J := v; body J) := hb v hv

open Lean Meta Elab Tactic in
/-- On a goal `Q (have J := v; body J)` for a join point taking the monitor, prove `J`'s
body from the stage predicate `P` instead of `Q`. -/
elab "staged_jp1 " p:term : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "staged_jp1: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "staged_jp1: not a have"
  let P ← Tactic.elabTerm p none
  let e ← mkAppOptM ``jp1_staged #[some P, some pred, some v, some body]
  let gs ← g.apply e
  replaceMainGoal gs

theorem jp0_staged {P Q : Monitor → Prop} {v : PUnit → Id Monitor}
    {body : (PUnit → Id Monitor) → Id Monitor}
    (hv : ∀ r, P (v r)) (hb : ∀ J : PUnit → Id Monitor, (∀ r, P (J r)) → Q (body J)) :
    Q (have J := v; body J) := hb v hv

open Lean Meta Elab Tactic in
/-- `inv_have_step` for the session-read edge: a join point whose body feeds no wire bytes is
proved with `P` (the no-read predicate); every other binding keeps the goal's predicate. -/
elab "fed_have_step " p:term : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "fed_have_step: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "fed_have_step: not a have"
  let vty ← whnfR (← inferType v)
  match vty with
  | .forallE _ _ (.forallE _ _ _ _) _ => throwError "fed_have_step: monitor join point"
  | .forallE _ _ _ _ =>
    let v' ← instantiateMVars v
    if (v'.find? fun x => x.isConstOf ``Input.wire).isSome then
      let e ← mkAppOptM ``ProvableZdr.Gate.Contracts.Attempt.inv_have_jp0 #[some pred, some v, some body]
      replaceMainGoal (← g.apply e)
    else
      let P ← Tactic.elabTerm p none
      let e ← mkAppOptM ``jp0_staged #[some P, some pred, some v, some body]
      replaceMainGoal (← g.apply e)
  | _ =>
    let e ← mkAppOptM ``ProvableZdr.Gate.Contracts.Attempt.inv_have #[some pred, none, some v, some body]
    replaceMainGoal (← g.apply e)

/-- A completed PID-1 session read returning `bs`, for `n > 0` bytes. -/
def ReadFeeds (m : Model) (e : Edge) (bs : ByteArray) : Prop :=
  ∃ c n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧
    (e.callFile c).bind (m.vsock.peer e.before) = some (3,5000) ∧ c.result = some n ∧ 0 < n ∧
    returnedBytes e c c.args.arg2 = some bs

/-- The read branch's facts make a session read. -/
theorem readFeeds_of {m : Model} {e : Edge} {c : Call} {k : Int} {bs : ByteArray}
    (call : e.call = some c) (tid : ¬(c.tid != pid1) = true)
    (peer : ((e.call.bind fun x => e.callFile x).bind (m.vsock.peer e.before) == some (3, 5000)) = true)
    (nr : (c.nr == 0) = true) (res : c.result = some k) (pos : ¬k ≤ 0)
    (ret : returnedBytes e c c.args.arg2 = some bs) : ReadFeeds m e bs := by
  refine ⟨c, k, call, ?_, ?_, ?_, res, by omega, ret⟩
  · simpa using tid
  · simpa using nr
  · rw [call] at peer
    simpa using peer

open Contracts.Attempt in
set_option maxHeartbeats 4000000 in
/-- Without a session read, an edge feeds NSM replies, then at most one non-wire input. -/
theorem observe_late {m : Model} {a : Monitor} {e : Edge} (unfed : ∀ bs, ¬ ReadFeeds m e bs) :
    Late a (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine bind_forIn2 (P := Early a) _ _ _ _ (Early.self a) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.congr rfl
      | exact hb.congr (acceptBytes_session _ _)
  · intro b hb
    inv_have_step
    split
    staged_jp1 (Early a)
    · intro r b hb
      refine bind_forIn2 (P := Early a) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.nsm raw
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact Late.of_early hb rfl
          | exact Late.of_early hb (Contracts.Attempt.modifyAttempt_session _ _)
          | exact Late.feed_after hb rfl rfl
          | exact Late.feed_after hb (Contracts.Attempt.modifyAttempt_session _ _) rfl
          | exact Late.fatal_after hb rfl rfl
          | exact Late.fileStep hb
          | exact Late.requestStep hb
          | exact absurd (readFeeds_of ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) (unfed _)
          | (apply_assumption; done)
          | skip
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.congr rfl)
      · exact hJ _ _ hb

theorem Fed.wire' {a b c : Monitor} {bs x : ByteArray} (h : Early a b) (same : c.session = b.session)
    (eq : x = bs) : Fed a bs (Feed c (.wire x)) := by
  subst eq
  exact Fed.wire h same

open Contracts.Attempt in
set_option maxHeartbeats 4000000 in
/-- With a session read of `bs`, an edge feeds NSM replies, then `bs`. -/
theorem observe_fed {m : Model} {a : Monitor} {e : Edge} {bs : ByteArray} (fed : ReadFeeds m e bs) :
    Fed a bs (observe m a e) := by
  obtain ⟨c, n, call, tid, nr, peer, res, pos, ret⟩ := fed
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine bind_forIn2 (P := Early a) _ _ _ _ (Early.self a) ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact hb.congr rfl
      | exact hb.congr (acceptBytes_session _ _)
  · intro b hb
    inv_have_step
    split
    staged_jp1 (Early a)
    · intro r b hb
      refine bind_forIn2 (P := Early a) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.nsm raw
      · intro b hb
        repeat' (first
          | fed_have_step (Late a)
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | (refine Fed.wire' hb rfl ?_; simp_all; done)
          | (apply_assumption; done)
          | exact Late.of_early hb rfl
          | exact Late.of_early hb (Contracts.Attempt.modifyAttempt_session _ _)
          | exact Late.feed_after hb rfl rfl
          | exact Late.feed_after hb (Contracts.Attempt.modifyAttempt_session _ _) rfl
          | exact Late.fatal_after hb rfl rfl
          | exact Late.fileStep hb
          | exact Late.requestStep hb
          | (exfalso; simp_all; done)
          | (exfalso; simp_all; omega)
          | skip
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (hb.congr rfl)
      · exact hJ _ _ hb

/-- The bytes an edge contributes to the received session stream. -/
def readFn (m : Model) (e : Edge) : Option ByteArray := do
  let c ← e.call
  guard (c.tid == pid1 && c.nr == 0)
  let f ← e.callFile c
  guard (m.vsock.peer e.before f == some (3,5000))
  returnedBytes e c c.args.arg2

def stream (m : Model) (es : List Edge) : ByteArray := (es.filterMap (readFn m)).foldl (· ++ ·) .empty

theorem received_frames (m : Model) (es : List Edge) :
    (received m ⟨es, none⟩).frames = records (stream m es) := rfl

theorem stream_snoc (m : Model) (es : List Edge) (e : Edge) :
    stream m (es ++ [e]) = stream m es ++ (readFn m e).getD .empty := by
  unfold stream
  rw [List.filterMap_append, List.foldl_append]
  cases h : readFn m e with
  | none => simp [h, ByteArray.append_empty]
  | some x => simp [h]

theorem memory_size {s : KernelState} {tid : Tid} {addr n : Nat} {x : ByteArray}
    (got : memory s tid addr n = some x) : x.size = n := by
  unfold memory at got
  cases ht : s.external.task? tid with
  | none => simp [ht] at got
  | some t =>
    cases hs : s.external.space? t.space with
    | none => simp [ht, hs] at got
    | some space =>
      simp only [ht, hs, Option.bind_eq_bind, Option.bind_some, guard] at got
      by_cases len : ((space.readPrefix s.external.backing .read addr n).bytes.length == n) = true
      · rw [if_pos len] at got
        change some (octets (space.readPrefix s.external.backing .read addr n).bytes) = some x at got
        cases got
        change (space.readPrefix s.external.backing .read addr n).bytes.toArray.size = n
        rw [List.size_toArray]
        simpa using len
      · rw [if_neg len] at got
        exact nomatch (show (none : Option ByteArray) = some x from got)

theorem readFn_fed {m : Model} {e : Edge} {bs : ByteArray} (fed : ReadFeeds m e bs) :
    readFn m e = some bs := by
  obtain ⟨c, n, call, tid, nr, peer, res, pos, ret⟩ := fed
  cases hf : e.callFile c with
  | none => simp [hf] at peer
  | some f =>
    simp only [hf, Option.bind_some] at peer
    simp [readFn, call, tid, nr, hf, peer, ret, guard]

theorem readFn_unfed {m : Model} {e : Edge} (unfed : ∀ bs, ¬ ReadFeeds m e bs) :
    (readFn m e).getD .empty = .empty := by
  cases h : readFn m e with
  | none => rfl
  | some x =>
    simp only [Option.getD_some]
    unfold readFn at h
    cases hc : e.call with
    | none => simp [hc] at h
    | some c =>
      cases hf : e.callFile c with
      | none => simp [hc, hf, guard] at h
      | some f =>
        by_cases g1 : c.tid = pid1 ∧ c.nr = 0
        · by_cases g2 : m.vsock.peer e.before f = some (3,5000)
          · have ret : returnedBytes e c c.args.arg2 = some x := by
              simpa [hc, hf, g1.1, g1.2, g2, guard, failure, Alternative.failure] using h
            cases hr : c.result with
            | none => simp [returnedBytes, hr] at ret
            | some k =>
              by_cases pos : 0 < k
              · exact (unfed x ⟨c, k, hc, g1.1, g1.2, by simp [hf, g2], hr, pos, ret⟩).elim
              · have k0 : k = 0 := by
                  by_cases nn : k ≥ 0
                  · omega
                  · simp [returnedBytes, hr, nn, guard, failure, Alternative.failure] at ret
                subst k0
                have got : memory e.after c.tid c.args.arg2.toNat 0 = some x := by
                  simpa [returnedBytes, hr, guard, failure, Alternative.failure] using ret
                exact ByteArray.size_eq_zero_iff.mp (memory_size got)
          · simp [hc, hf, g1.1, g1.2, g2, guard, failure, Alternative.failure] at h
        · by_cases g11 : c.tid = pid1
          · have g12 : c.nr ≠ 0 := fun h0 => g1 ⟨g11, h0⟩
            simp [hc, hf, g11, g12, guard, failure, Alternative.failure] at h
          · simp [hc, hf, g11, guard, failure, Alternative.failure] at h

theorem wires_nsm (raws : List ByteArray) (tail : List Input) :
    wires (raws.map Input.nsm ++ tail) = wires tail := by
  induction raws with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.cons_append, wires, ih]; exact ByteArray.empty_append

theorem dropLast_nsm {raws : List ByteArray} {tail : List Input}
    (nd : ∀ x ∈ tail.dropLast, ∀ bs, x ≠ .draw bs) :
    ∀ x ∈ (raws.map Input.nsm ++ tail).dropLast, ∀ bs, x ≠ .draw bs := by
  intro x mem bs
  by_cases t : tail = []
  · subst t
    rw [List.append_nil] at mem
    have := (List.dropLast_sublist _).subset mem
    simp only [List.mem_map] at this
    obtain ⟨r, _, rfl⟩ := this
    simp
  · rw [List.dropLast_append_of_ne_nil t] at mem
    rcases List.mem_append.mp mem with m | m
    · simp only [List.mem_map] at m
      obtain ⟨r, _, rfl⟩ := m
      simp
    · exact nd x m bs

/-- The phase holds a creating open (possibly behind frames still being sent). -/
def Creates : Phase → Prop
  | .creating .. => True
  | .sending _ next => Creates next
  | _ => False

/-- `k` is the LOAD key at the start of the edge that entered the creating open. -/
def HistKey (m : Model) (es : List Edge) (k : ByteArray) : Prop :=
  ∃ pre e post, es = pre ++ e :: post ∧ LoadPhase k (monitor m ⟨pre, none⟩).session.phase ∧
    Creates (monitor m ⟨pre ++ [e], none⟩).session.phase

theorem Shape.mono {h h' : ByteArray → Prop} (sub : ∀ k, h k → h' k) :
    ∀ {p : Phase} {fs : List Frame}, Shape h p fs → Shape h' p fs
  | .creating kw keys, fs, shape => by
    simp only [Shape] at shape ⊢
    obtain ⟨k, hk, rest⟩ := shape
    exact ⟨k, sub k hk, rest⟩
  | .sending _ next, fs, shape => by
    simp only [Shape] at shape ⊢
    exact Shape.mono sub shape
  | .attest, _, shape | .drawing .., _, shape | .nsm _, _, shape | .load _, _, shape
  | .weights .., _, shape | .writing .., _, shape | .ready .., _, shape | .starting .., _, shape
  | .forking .., _, shape | .waitingToKill .., _, shape | .collecting .., _, shape
  | .waitingToReply .., _, shape | .truncating, _, shape | .retryTruncate, _, shape
  | .paused, _, shape => by simpa only [Shape] using shape

theorem Tracked.mono {h h' : ByteArray → Prop} (sub : ∀ k, h k → h' k) {s : Session} {S : ByteArray}
    (t : Tracked h s S) : Tracked h' s S := fun fam => by
  obtain ⟨X, fs, eq, parse, shape⟩ := t fam
  exact ⟨X, fs, eq, parse, Shape.mono sub shape⟩

theorem Shape.mono_creates {h h' : ByteArray → Prop} :
    ∀ {p : Phase} {fs : List Frame}, (∀ k, h k → Creates p → h' k) → Shape h p fs → Shape h' p fs
  | .creating kw keys, fs, sub, shape => by
    simp only [Shape] at shape ⊢
    obtain ⟨k, hk, rest⟩ := shape
    exact ⟨k, sub k hk trivial, rest⟩
  | .sending _ next, fs, sub, shape => by
    simp only [Shape] at shape ⊢
    exact Shape.mono_creates (p := next) (fun k hk c => sub k hk c) shape
  | .attest, _, _, shape | .drawing .., _, _, shape | .nsm _, _, _, shape | .load _, _, _, shape
  | .weights .., _, _, shape | .writing .., _, _, shape | .ready .., _, _, shape | .starting .., _, _, shape
  | .forking .., _, _, shape | .waitingToKill .., _, _, shape | .collecting .., _, _, shape
  | .waitingToReply .., _, _, shape | .truncating, _, _, shape | .retryTruncate, _, _, shape
  | .paused, _, _, shape => by simpa only [Shape] using shape

theorem Tracked.mono_creates {h h' : ByteArray → Prop} {s : Session} {S : ByteArray}
    (sub : ∀ k, h k → Creates s.phase → h' k) (t : Tracked h s S) : Tracked h' s S := fun fam => by
  obtain ⟨X, fs, eq, parse, shape⟩ := t fam
  exact ⟨X, fs, eq, parse, Shape.mono_creates sub shape⟩

theorem monitor_snoc (m : Model) (es : List Edge) (e : Edge) :
    (monitor m ⟨es ++ [e], none⟩).session = (observe m (monitor m ⟨es, none⟩) e).session := by
  simp [monitor, List.foldl_append]

/-- The monitor's session accounts for every received session byte. -/
theorem monitor_tracked (m : Model) (es : List Edge) :
    Tracked (HistKey m es) (monitor m ⟨es, none⟩).session (stream m es) := by
  rw [← List.reverse_reverse es]
  induction es.reverse with
  | nil => exact tracked_initial _
  | cons e l ih =>
    rw [List.reverse_cons]
    let a0 := monitor m ⟨l.reverse, none⟩
    have old : Tracked (fun k => LoadPhase k a0.session.phase ∨ HistKey m (l.reverse ++ [e]) k)
        a0.session (stream m l.reverse) :=
      ih.mono (fun k ⟨pre, x, post, split, lp, cr⟩ => .inr ⟨pre, x, post ++ [e], by simp [split], lp, cr⟩)
    have keys : ∀ k, LoadPhase k a0.session.phase →
        (fun k => LoadPhase k a0.session.phase ∨ HistKey m (l.reverse ++ [e]) k) k :=
      fun k lp => .inl lp
    have next : Tracked (fun k => LoadPhase k a0.session.phase ∨ HistKey m (l.reverse ++ [e]) k)
        (observe m a0 e).session (stream m (l.reverse ++ [e])) := by
      rw [stream_snoc]
      by_cases fed : ∃ bs, ReadFeeds m e bs
      · obtain ⟨bs, fed⟩ := fed
        obtain ⟨raws, eq⟩ := (observe_fed (a := a0) fed).holds
        rw [eq, readFn_fed fed]
        have t := steps_tracked (raws.map Input.nsm ++ [Input.wire bs]) _ _ old keys
          (dropLast_nsm (by simp))
        rw [wires_nsm] at t
        simpa [wires, wireOf, ByteArray.append_empty] using t
      · have unfed : ∀ bs, ¬ ReadFeeds m e bs := fun bs h => fed ⟨bs, h⟩
        obtain ⟨raws, tail, eq, w, nd⟩ := (observe_late (a := a0) unfed).holds
        rw [eq, readFn_unfed unfed]
        have t := steps_tracked (raws.map Input.nsm ++ tail) _ _ old keys (dropLast_nsm nd)
        rw [wires_nsm, w] at t
        exact t
    rw [monitor_snoc]
    refine next.mono_creates ?_
    intro k hk cr
    rcases hk with lp | hk
    · exact ⟨l.reverse, e, [], by simp, lp, by rw [monitor_snoc]; exact cr⟩
    · exact hk

set_option quotPrecheck false in
local notation "Next" => privconst% ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame
expose_eqn ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame as nextFrame_def

/-- `nextFrame` skips well-formed frames of other kinds and takes the first of its kind. -/
theorem next_skip {p : Phase} {tag : UInt8} {A : List Frame} (skip : Skips p tag A) {f : Frame}
    (opens : Opens p tag f) (T : List Frame) : Next p tag (A ++ f :: T) = some (f, T) := by
  induction A with
  | nil =>
    obtain ⟨ok, kind⟩ := opens
    subst kind
    rw [List.nil_append, nextFrame_def]
    simp [ok]
  | cons g gs ih =>
    rw [List.cons_append, nextFrame_def]
    have hg := skip g (by simp)
    have rest := ih (fun x mem => skip x (by simp [mem]))
    simp [hg.1, hg.2, rest]

/-- In `.creating kw keys` the received frames hold ATTEST, and after it the LOAD frame that
opens to `(kw, keys)` under the key of an earlier LOAD phase of the monitor. -/
theorem creating_frames {m : Model} {es : List Edge} {kw : ByteArray} {keys : Keys}
    (phase : (monitor m ⟨es, none⟩).session.phase = .creating kw keys) :
    ∃ k, HistKey m es k ∧ ∃ att rest ld rest',
      Next .attest 1 (received m ⟨es, none⟩).frames = some (att, rest) ∧
      Next (.load k) 4 rest = some (ld, rest') ∧ openLoad k ld.body = some (kw, keys) := by
  have fam : Fam (monitor m ⟨es, none⟩).session.phase := by rw [phase]; simp [Fam]
  obtain ⟨X, fs, eq, parse, shape⟩ := monitor_tracked m es fam
  rw [phase] at shape
  simp only [Shape] at shape
  obtain ⟨k, hk, A, att, L, ld, rfl, skipA, openAtt, skipL, openLd, opened⟩ := shape
  have skipL' : Skips (.load k) 4 L := fun f mem => by
    rw [lengthOk_load k .empty]; exact skipL f mem
  have openLd' : Opens (.load k) 4 ld := by
    unfold Opens; rw [lengthOk_load k .empty]; exact openLd
  refine ⟨k, hk, att, L ++ ld :: records (monitor m ⟨es, none⟩).session.pending, ld,
    records (monitor m ⟨es, none⟩).session.pending, ?_, next_skip skipL' openLd' _, opened⟩
  rw [received_frames, eq, parse]
  simp only [List.append_assoc, List.cons_append, List.singleton_append]
  exact next_skip skipA openAtt _

/-- The spec's `loadKeys` at a creating open, given the monitor key's derivation and the
NSM document. -/
theorem loadKeys_of_creating {m : Model} {es : List Edge} {kw : ByteArray} {keys : Keys}
    (phase : (monitor m ⟨es, none⟩).session.phase = .creating kw keys)
    (secret : ∀ k, HistKey m es k → sk (received m ⟨es, none⟩) = some k)
    (doc : ∃ raw d, (received m ⟨es, none⟩).nsm.head? = some raw ∧ document raw = some d) :
    ∃ rest, loadKeys (received m ⟨es, none⟩) = some (kw, keys, rest) := by
  obtain ⟨k, hk, att, rest, ld, rest', first, second, opened⟩ := creating_frames phase
  obtain ⟨raw, d, head, decoded⟩ := doc
  refine ⟨rest', ?_⟩
  unfold loadKeys
  simp only [first, secret k hk, head, decoded, second, opened, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]

end ProvableZdr.Gate.Proof.Receive
