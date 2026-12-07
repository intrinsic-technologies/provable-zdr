import ProvableZdr.Gate.Contracts.Reply.SessionStage
import ProvableZdr.Gate.Proof.FaithfulFacts

/-! How far the statement's parsers have read, for each parser class, over
the records the session has dispatched. Each non-dispatch step and each
dispatched record keeps this relation. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Proof (RequestPath)

set_option quotPrecheck false
local notation "Next" => privconst% ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
expose_eqn ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame as nextRec_eqn
expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch as dispatch_eqn

/-- One iteration of the WEIGHTS loop in `weightsOf`. -/
def chunkStep (kw : ByteArray) (keys : Keys) (j : Nat) (st : List Frame × ByteArray) :
    Option (ForInStep (List Frame × ByteArray)) := do
  let (f, rest) ← Next (.weights kw keys j) 3 st.1
  let plain ← openChunk kw j f.body
  return .yield (rest, st.2 ++ plain)

/-- One read-and-open of chunk `j`. -/
def chunkAt (kw : ByteArray) (keys : Keys) (j : Nat) (st : List Frame × ByteArray) :
    Option (List Frame × ByteArray) := do
  let (f, rest) ← Next (.weights kw keys j) 3 st.1
  let plain ← openChunk kw j f.body
  return (rest, st.2 ++ plain)

/-- Chunks `s`, ..., `s+n-1` of the WEIGHTS loop, in order. -/
def loopFrom (kw : ByteArray) (keys : Keys) : Nat → Nat → List Frame × ByteArray → Option (List Frame × ByteArray)
  | _, 0, st => some st
  | s, n+1, st => (chunkAt kw keys s st).bind (loopFrom kw keys (s+1) n)

/-- The first `j` iterations of the WEIGHTS loop. -/
def chunkLoop (kw : ByteArray) (keys : Keys) (j : Nat) (fs : List Frame) :
    Option (List Frame × ByteArray) :=
  loopFrom kw keys 0 j (fs, ByteArray.empty)

theorem loopFrom_snoc (kw keys) : ∀ n s st,
    loopFrom kw keys s (n+1) st = (loopFrom kw keys s n st).bind (chunkAt kw keys (s+n)) := by
  intro n
  induction n with
  | zero => intro s st; simp [loopFrom]
  | succ n ih =>
    intro s st
    rw [loopFrom, loopFrom]
    cases chunkAt kw keys s st with
    | none => rfl
    | some st' =>
      simp only [Option.bind_some]
      rw [ih (s+1) st', show s + 1 + n = s + (n+1) by omega]

theorem forIn_loopFrom (kw keys) : ∀ n s st,
    forIn (List.range' s n) st (chunkStep kw keys) = loopFrom kw keys s n st := by
  intro n
  induction n with
  | zero => intro s st; rfl
  | succ n ih =>
    intro s st
    rw [List.range'_succ, List.forIn_cons, loopFrom]
    simp only [chunkStep, chunkAt]
    cases Next (.weights kw keys s) 3 st.1 with
    | none => rfl
    | some p =>
      obtain ⟨f, rest⟩ := p
      cases h : openChunk kw s f.body with
      | none => simp [h, bind, Option.bind]
      | some plain =>
        simp only [h, bind, Option.bind, pure]
        exact ih (s+1) (rest, st.2 ++ plain)

/-- The LOAD key of a phase that is about to read, or sends before reading, the LOAD record. -/
def keyOf : Phase → Option ByteArray
  | .load sk => some sk
  | .sending _ next => keyOf next
  | _ => none

/-- The phase a frame in flight returns to. -/
def base : Phase → Phase
  | .sending _ next => base next
  | p => p

theorem cls_of_keyOf : ∀ {p : Phase} {sk}, keyOf p = some sk → cls p = .load := by
  intro p
  induction p with
  | load => intro _ _; rfl
  | sending f next ih => intro sk h; exact ih h
  | _ => intro sk h; simp [keyOf] at h

/-- The LOAD record has been consumed: the attest parser stops after its
ATTEST frame, the LOAD parser after the LOAD frame, leaving `cs2`. -/
def Loaded (g : Option ByteArray) (kw : ByteArray) (keys : Keys) (cs cs2 : List Frame) : Prop :=
  ∃ a cs1 ld sk, g = some sk ∧ (∀ R, Next .attest 1 (cs ++ R) = some (a, cs1 ++ R)) ∧
    (∀ key R, Next (.load key) 4 (cs1 ++ R) = some (ld, cs2 ++ R)) ∧ openLoad sk ld.body = some (kw, keys)

/-- The parser stage, given the LOAD key `g` of the last LOAD-phase cut. -/
def Stage (g : Option ByteArray) : Cls → List Frame → Prop
  | .attest, cs => ∀ R, Next .attest 1 (cs ++ R) = Next .attest 1 R
  | .attested, cs => ∃ a, ∀ R, Next .attest 1 (cs ++ R) = some (a, R)
  | .load, cs => ∃ a cs1, (∀ R, Next .attest 1 (cs ++ R) = some (a, cs1 ++ R)) ∧
      ∀ key R, Next (.load key) 4 (cs1 ++ R) = Next (.load key) 4 R
  | .creating kw keys, cs => Loaded g kw keys cs []
  | .weights kw keys j, cs => ∃ cs2 cs3 acc, Loaded g kw keys cs cs2 ∧ j < chunkCount ∧
      (∀ R, chunkLoop kw keys j (cs2 ++ R) = some (cs3 ++ R, acc)) ∧
      ∀ R, Next (.weights kw keys j) 3 (cs3 ++ R) = Next (.weights kw keys j) 3 R
  | .writing kw keys j, cs => ∃ cs2 acc, Loaded g kw keys cs cs2 ∧ j < chunkCount ∧
      ∀ R, chunkLoop kw keys (j+1) (cs2 ++ R) = some (R, acc)
  | .ready keys n, cs => ∃ kw cs2 cs4 w, Loaded g kw keys cs cs2 ∧
      (∀ R, chunkLoop kw keys chunkCount (cs2 ++ R) = some (cs4 ++ R, w)) ∧
      ∀ wanted R req, n ≤ wanted → RequestPath keys wanted n R req → RequestPath keys wanted 0 (cs4 ++ R) req
  | .serving keys n, cs => ∃ kw cs2 cs4 w, Loaded g kw keys cs cs2 ∧
      (∀ R, chunkLoop kw keys chunkCount (cs2 ++ R) = some (cs4 ++ R, w)) ∧
      (∃ req, ∀ R, RequestPath keys n 0 (cs4 ++ R) req) ∧
      ∀ wanted R req, n < wanted → RequestPath keys wanted (n+1) R req → RequestPath keys wanted 0 (cs4 ++ R) req
  | .done, _ => True

theorem chunkLoop_zero (kw keys fs) : chunkLoop kw keys 0 fs = some (fs, .empty) := by simp [chunkLoop, loopFrom]

theorem chunkLoop_succ {kw keys j fs rest acc} (prior : chunkLoop kw keys j fs = some (rest, acc)) :
    chunkLoop kw keys (j+1) fs = chunkAt kw keys j (rest, acc) := by
  unfold chunkLoop at *
  rw [loopFrom_snoc, prior, Option.bind_some, Nat.zero_add]

theorem stage_step {g c c' cs} (step : ClsStep c c') (stage : Stage g c cs) : Stage g c' cs := by
  cases step with
  | same => exact stage
  | stop => trivial
  | toLoad =>
    obtain ⟨a, attest⟩ := stage
    exact ⟨a, [], attest, fun _ _ => rfl⟩
  | toWeights =>
    exact ⟨[], [], .empty, stage, by decide, fun R => chunkLoop_zero _ _ _, fun _ => rfl⟩
  | nextChunk more =>
    obtain ⟨cs2, acc, loaded, _, loop⟩ := stage
    exact ⟨cs2, [], acc, loaded, more, loop, fun _ => rfl⟩
  | @toReady kw keys j last =>
    obtain ⟨cs2, acc, loaded, bound, loop⟩ := stage
    have e : j + 1 = chunkCount := by omega
    rw [e] at loop
    exact ⟨kw, cs2, [], acc, loaded, loop, fun _ _ _ _ path => path⟩
  | nextRequest =>
    obtain ⟨kw, cs2, cs4, w, loaded, loop, _, later⟩ := stage
    exact ⟨kw, cs2, cs4, w, loaded, loop, fun wanted R req le path => later wanted R req (by omega) path⟩

open ProvableZdr.Gate.Contracts.Attempt (pause_def emit_def sendFrame_def) in
theorem dispatch_attest {t : Session} (h : t.phase = .attest) (f : Frame) :
    (Dispatch t f).phase = if f.kind = 1 then .drawing f.body 0 else .sending fail .attest := by
  rcases t with ⟨life,phase,pending,actions⟩
  cases h
  rcases f with ⟨tag,body⟩
  by_cases one : tag = 1
  · subst tag; rw [dispatch_eqn]; rfl
  · rw [dispatch_eqn]; simp only [one, ite_false]; split <;> simp_all <;> rfl

open ProvableZdr.Gate.Contracts.Attempt (pause_def emit_def sendFrame_def) in
theorem dispatch_load {t : Session} {sk} (h : t.phase = .load sk) (f : Frame) :
    (Dispatch t f).phase = if f.kind = 4 then
      (match openLoad sk f.body with
       | none => .sending fail .paused
       | some (kw, keys) => .creating kw keys)
    else .sending fail (.load sk) := by
  rcases t with ⟨life,phase,pending,actions⟩
  cases h
  rcases f with ⟨tag,body⟩
  by_cases four : tag = 4
  · subst tag; rw [dispatch_eqn]
    cases opened : openLoad sk body with
    | none => simp [opened]; rfl
    | some p => obtain ⟨kw, keys⟩ := p; simp [opened]; rfl
  · rw [dispatch_eqn]; simp only [four, ite_false]; split <;> simp_all <;> rfl

open ProvableZdr.Gate.Contracts.Attempt (pause_def emit_def sendFrame_def) in
theorem dispatch_weights {t : Session} {kw keys j} (h : t.phase = .weights kw keys j) (f : Frame) :
    (Dispatch t f).phase = if f.kind = 3 then
      (match openChunk kw j f.body with
       | none => .sending fail .paused
       | some _ => .writing kw keys j)
    else .sending fail (.weights kw keys j) := by
  rcases t with ⟨life,phase,pending,actions⟩
  cases h
  rcases f with ⟨tag,body⟩
  by_cases three : tag = 3
  · subst tag; rw [dispatch_eqn]
    cases opened : openChunk kw j body with
    | none => simp [opened]; rfl
    | some p => simp [opened]; rfl
  · rw [dispatch_eqn]; simp only [three, ite_false]; split <;> simp_all <;> rfl

open ProvableZdr.Gate.Contracts.Attempt (pause_def emit_def sendFrame_def) in
theorem dispatch_ready {t : Session} {keys i} (h : t.phase = .ready keys i) (f : Frame) :
    (Dispatch t f).phase =
      if f.kind = 2 then
        (match openReq keys i f with
         | none => .sending fail (.ready keys i)
         | some _ => .starting keys i)
      else if f.kind = 6 ∧ validEnd keys i f = true then .truncating
      else .sending fail (.ready keys i) := by
  rcases t with ⟨life,phase,pending,actions⟩
  cases h
  rcases f with ⟨tag,body⟩
  by_cases req : tag = 2
  · subst tag; rw [dispatch_eqn]
    cases opened : openReq keys i ⟨2,body⟩ <;> simp [opened] <;> rfl
  · by_cases endTag : tag = 6
    · subst tag; rw [dispatch_eqn]
      cases auth : validEnd keys i ⟨6,body⟩ <;> simp [auth] <;> rfl
    · rw [dispatch_eqn]; simp only [req, endTag, false_and, ite_false]; split <;> simp_all <;> rfl

theorem next_cons {p : Phase} {k : UInt8} {f : Frame} {R : List Frame}
    (ok : lengthOk p f.kind f.body.size = true) :
    Next p k (f :: R) = if f.kind = k then some (f, R) else Next p k R := by
  rw [nextRec_eqn]
  simp only [ok, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases eq : f.kind = k <;> simp [eq]

theorem lengthOk_load (k1 k2 : ByteArray) (t : UInt8) (n : Nat) :
    lengthOk (.load k1) t n = lengthOk (.load k2) t n := by
  unfold lengthOk; split <;> rfl

theorem Loaded.snoc {g kw keys cs cs2} (l : Loaded g kw keys cs cs2) (f : Frame) :
    Loaded g kw keys (cs ++ [f]) (cs2 ++ [f]) := by
  obtain ⟨a, cs1, ld, sk, ghost, attest, load, opened⟩ := l
  refine ⟨a, cs1 ++ [f], ld, sk, ghost, fun R => ?_, fun key R => ?_, opened⟩
  · simpa using attest ([f] ++ R)
  · simpa using load key ([f] ++ R)

theorem not_six_end {keys n} {f : Frame} (k : f.kind ≠ 6) : validEnd keys n f = false := by
  simp [validEnd, k]

theorem not_two_req {keys n} {f : Frame} (k : f.kind ≠ 2) : openReq keys n f = none := by
  simp [openReq, k, guard, failure, Alternative.failure, bind, Option.bind]

/-- The ready-phase skip and accept rules on one record. -/
theorem ready_skip {keys n cs4} {f : Frame}
    (paths : ∀ wanted R req, n ≤ wanted → RequestPath keys wanted n R req → RequestPath keys wanted 0 (cs4 ++ R) req)
    (ok : lengthOk (.ready keys n) f.kind f.body.size = true) (noEnd : validEnd keys n f = false)
    (rejected : openReq keys n f = none) :
    ∀ wanted R req, n ≤ wanted → RequestPath keys wanted n R req → RequestPath keys wanted 0 ((cs4 ++ [f]) ++ R) req := by
  intro wanted R req le path
  simpa using paths wanted (f :: R) req le (.skip ok noEnd rejected path)

open ProvableZdr.Gate.Contracts.Attempt (reading_def) in
/-- A dispatched record keeps the stage relation, with the record appended. -/
theorem dispatch_stage {g} {t : Session} {cs : List Frame} {f : Frame}
    (rd : (privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading) t.phase = true)
    (ok : lengthOk t.phase f.kind f.body.size = true) (stage : Stage g (cls t.phase) cs) :
    Stage (keyOf t.phase <|> g) (cls (Dispatch t f).phase) (cs ++ [f]) := by
  cases hp : t.phase with
  | attest =>
    rw [hp] at ok stage
    rw [dispatch_attest hp]
    change ∀ R, _ = _ at stage
    split
    · rename_i k
      exact ⟨f, fun R => by rw [List.append_assoc, List.singleton_append, stage, next_cons ok, if_pos k]⟩
    · rename_i k
      exact fun R => by rw [List.append_assoc, List.singleton_append, stage, next_cons ok, if_neg k]
  | load sk =>
    rw [hp] at ok stage
    rw [dispatch_load hp]
    obtain ⟨a, cs1, attest, skip⟩ := stage
    split
    · rename_i k
      split
      · trivial
      · rename_i kw keys opened
        refine ⟨a, cs1 ++ [f], f, sk, by simp [keyOf], fun R => by simpa using attest ([f] ++ R), fun key R => ?_, opened⟩
        have ok' : lengthOk (.load key) f.kind f.body.size = true := by rw [lengthOk_load key sk]; exact ok
        rw [List.append_assoc, List.singleton_append, skip, next_cons ok', if_pos k, List.nil_append]
    · rename_i k
      refine ⟨a, cs1 ++ [f], fun R => by simpa using attest ([f] ++ R), fun key R => ?_⟩
      have ok' : lengthOk (.load key) f.kind f.body.size = true := by rw [lengthOk_load key sk]; exact ok
      rw [List.append_assoc, List.singleton_append, skip, next_cons ok', if_neg k]
  | weights kw keys j =>
    rw [hp] at ok stage
    rw [dispatch_weights hp]
    obtain ⟨cs2, cs3, acc, loaded, bound, loop, skip⟩ := stage
    split
    · rename_i k
      split
      · trivial
      · rename_i plain opened
        refine ⟨cs2 ++ [f], acc ++ plain, loaded.snoc f, bound, fun R => ?_⟩
        rw [List.append_assoc, List.singleton_append, chunkLoop_succ (loop (f :: R))]
        simp only [chunkAt, skip, next_cons ok, if_pos k, opened, bind, Option.bind, pure]
    · rename_i k
      refine ⟨cs2 ++ [f], cs3 ++ [f], acc, loaded.snoc f, bound, fun R => ?_, fun R => ?_⟩
      · simpa using loop (f :: R)
      · rw [List.append_assoc, List.singleton_append, skip, next_cons ok, if_neg k]
  | ready keys n =>
    rw [hp] at ok stage
    rw [dispatch_ready hp]
    obtain ⟨kw, cs2, cs4, w, loaded, loop, paths⟩ := stage
    have loop' : ∀ R, chunkLoop kw keys chunkCount ((cs2 ++ [f]) ++ R) = some ((cs4 ++ [f]) ++ R, w) := by
      intro R; simpa using loop (f :: R)
    split
    · rename_i k
      have noEnd : validEnd keys n f = false := not_six_end (by rw [k]; decide)
      split
      · rename_i rejected
        exact ⟨kw, cs2 ++ [f], cs4 ++ [f], w, loaded.snoc f, loop', ready_skip paths ok noEnd rejected⟩
      · rename_i plain accepted
        refine ⟨kw, cs2 ++ [f], cs4 ++ [f], w, loaded.snoc f, loop', ⟨plain, fun R => ?_⟩, ?_⟩
        · simpa using paths n (f :: R) plain (Nat.le_refl _) (.accept ok noEnd accepted)
        · intro wanted R req lt path
          simpa using paths wanted (f :: R) req (Nat.le_of_lt lt) (.advance ok noEnd (Nat.ne_of_lt lt) accepted path)
    · rename_i k
      have rejected : openReq keys n f = none := not_two_req k
      split
      · trivial
      · rename_i notEnd
        have noEnd : validEnd keys n f = false := by
          by_cases six : f.kind = 6
          · simpa [six] using notEnd
          · exact not_six_end six
        exact ⟨kw, cs2 ++ [f], cs4 ++ [f], w, loaded.snoc f, loop', ready_skip paths ok noEnd rejected⟩
  | _ => rw [hp] at rd; simp [reading_def] at rd

end ProvableZdr.Gate.Contracts.Reply
