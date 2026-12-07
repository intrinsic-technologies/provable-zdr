import ProvableZdr.Gate.Proof.Files.ModelData
import ProvableZdr.Gate.Proof.Files.WrittenChunks

/-! # The session's chunks are the authenticated weights

`WrittenWeights tr` compares the chunks the session asked PID 1 to store with
`weightsOf (received installed tr)`. The two sides open the LOAD record with their
own secret: the session with the draw it accepted in its drawing phase, the
statement with `sk (received installed tr)`. So the fact needs the LOAD key link
`Contracts.Reply.LoadKeyLink tr`, and holds with it.

The proof extends the parse relation of `Contracts.Reply.SessionStep` with one more
component: at every cut, the accounted bytes are the plaintexts accumulated by the
iterations of the WEIGHTS loop that the parser stage has completed. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Reply
open ProvableZdr.Gate.Contracts.Attempt (pause_def reading_def)

namespace Written

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- The LOAD prefix of the dispatched records determines the weights key, the keys and
the records after the LOAD record. -/
theorem loaded_unique {g : Option ByteArray} {kw kw' : ByteArray} {keys keys' : Keys}
    {cs cs2 cs2' : List Frame} (l : Loaded g kw keys cs cs2) (l' : Loaded g kw' keys' cs cs2') :
    kw = kw' ∧ keys = keys' ∧ cs2 = cs2' := by
  obtain ⟨a, cs1, ld, sk, ghost, attest, load, opened⟩ := l
  obtain ⟨a', cs1', ld', sk', ghost', attest', load', opened'⟩ := l'
  obtain rfl : sk = sk' := Option.some.inj (ghost.symm.trans ghost')
  have first := (attest []).symm.trans (attest' [])
  simp only [List.append_nil, Option.some.injEq, Prod.mk.injEq] at first
  obtain ⟨rfl, rfl⟩ := first
  have second := (load sk []).symm.trans (load' sk [])
  simp only [List.append_nil, Option.some.injEq, Prod.mk.injEq] at second
  obtain ⟨rfl, rfl⟩ := second
  have third := opened.symm.trans opened'
  simp only [Option.some.injEq, Prod.mk.injEq] at third
  exact ⟨third.1, third.2, rfl⟩

/-- The bytes `b` are the plaintexts of the first `n` iterations of the WEIGHTS loop over
the records after the LOAD record. -/
def Accum (g : Option ByteArray) (keys : Keys) (cs : List Frame) (n : Nat) (b : List UInt8) : Prop :=
  ∀ kw cs2 rest acc, Loaded g kw keys cs cs2 → chunkLoop kw keys n cs2 = some (rest, acc) →
    b = acc.toList

/-- The accounted bytes of each parser class. -/
def Acct (g : Option ByteArray) : Cls → List Frame → List UInt8 → Prop
  | .attest, _, b | .attested, _, b | .load, _, b | .creating _ _, _, b => b = []
  | .weights _ keys j, cs, b => Accum g keys cs j b
  | .writing _ keys j, cs, b => Accum g keys cs (j+1) b
  | .ready keys _, cs, b | .serving keys _, cs, b => Accum g keys cs chunkCount b
  | .done, _, _ => True

/-- A non-dispatch class step keeps the account. -/
theorem acct_step {g : Option ByteArray} {c c' : Cls} {cs : List Frame} {b : List UInt8}
    (step : ClsStep c c') (stage : ProvableZdr.Gate.Contracts.Reply.Stage g c cs) (acct : Acct g c cs b) : Acct g c' cs b := by
  cases step with
  | same => exact acct
  | stop => trivial
  | toLoad => exact acct
  | toWeights =>
    intro kw cs2 rest acc _ loop
    rw [chunkLoop_zero] at loop
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj loop)
    have empty : b = [] := acct
    rw [empty, ByteArray.toList_empty]
  | nextChunk more => exact acct
  | @toReady kw keys j last =>
    obtain ⟨cs2, acc, loaded, bound, loop⟩ := stage
    have e : j + 1 = chunkCount := by omega
    have held : Accum g keys cs (j+1) b := acct
    rw [e] at held
    exact held
  | nextRequest => exact acct

/-- An account of a LOAD-class or finished session does not depend on the recorded key. -/
theorem acct_regauge {g g' : Option ByteArray} {c : Cls} {cs : List Frame} {b : List UInt8}
    (load : c = .load ∨ c = .done) (acct : Acct g c cs b) : Acct g' c cs b := by
  rcases load with rfl | rfl
  · exact acct
  · trivial

/-- A dispatched record keeps the account, with the record appended. -/
theorem dispatch_acct {g : Option ByteArray} {t : Session} {cs : List Frame} {f : Frame}
    (rd : Reading t.phase = true) (ok : lengthOk t.phase f.kind f.body.size = true)
    (stage : ProvableZdr.Gate.Contracts.Reply.Stage g (cls t.phase) cs) (acct : Acct g (cls t.phase) cs (modelBytes t)) :
    Acct (keyOf t.phase <|> g) (cls (Dispatch t f).phase) (cs ++ [f]) (modelBytes (Dispatch t f)) := by
  cases hp : t.phase with
  | attest =>
    rw [hp] at acct
    have empty : modelBytes t = [] := acct
    rw [dispatch_attest hp, dispatch_bytes_attest hp, empty]
    split <;> exact rfl
  | load sk =>
    rw [hp] at acct
    have empty : modelBytes t = [] := acct
    rw [dispatch_load hp, dispatch_bytes_load hp, empty]
    split
    · split
      · trivial
      · exact rfl
    · exact rfl
  | weights kw keys j =>
    rw [hp] at ok stage acct
    change Acct g _ _ _
    obtain ⟨cs2, cs3, acc, loaded, bound, loop, skip⟩ := stage
    have old : modelBytes t = acc.toList := acct kw cs2 cs3 acc loaded (by simpa using loop [])
    rw [dispatch_weights hp]
    by_cases k : f.kind = 3
    · simp only [k, ↓reduceIte]
      cases opened : openChunk kw j f.body with
      | none => trivial
      | some plain =>
        rw [dispatch_bytes_chunk hp k opened]
        intro kw' cs2' rest acc' loaded' loop'
        obtain ⟨rfl, -, rfl⟩ := loaded_unique (loaded.snoc f) loaded'
        have next : chunkLoop kw keys (j+1) (cs2 ++ [f]) = some ([], acc ++ plain) := by
          rw [chunkLoop_succ (loop [f])]
          simp only [chunkAt, skip, next_cons ok, k, ↓reduceIte, opened, bind, Option.bind, pure]
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (next.symm.trans loop'))
        rw [old, toList_append]
    · simp only [k, ↓reduceIte]
      rw [dispatch_bytes_skip hp k]
      intro kw' cs2' rest acc' loaded' loop'
      obtain ⟨rfl, -, rfl⟩ := loaded_unique (loaded.snoc f) loaded'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((loop [f]).symm.trans loop'))
      exact old
  | ready keys n =>
    rw [hp] at ok stage acct
    change Acct g _ _ _
    obtain ⟨kw, cs2, cs4, w, loaded, loop, -⟩ := stage
    have old : modelBytes t = w.toList := acct kw cs2 cs4 w loaded (by simpa using loop [])
    have keep : Accum g keys (cs ++ [f]) chunkCount (modelBytes t) := by
      intro kw' cs2' rest w' loaded' loop'
      obtain ⟨rfl, -, rfl⟩ := loaded_unique (loaded.snoc f) loaded'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((loop [f]).symm.trans loop'))
      exact old
    rw [dispatch_ready hp, dispatch_bytes_ready hp]
    split
    · split
      · exact keep
      · exact keep
    · split
      · trivial
      · exact keep
  | _ => rw [hp] at rd; simp [reading_def] at rd

/-- The parse relation with the account: the dispatched records are the leading records of
the stream fed so far, their parser stage matches the phase, and the chunks requested so
far are the plaintexts the WEIGHTS loop has accumulated over them. -/
def ParseAcct (W : ByteArray) (g : Option ByteArray) (s : Session) : Prop :=
  cls s.phase = .done ∨ ∃ cs, (∀ more, records (W ++ more) = cs ++ records (s.pending ++ more)) ∧
    ProvableZdr.Gate.Contracts.Reply.Stage g (cls s.phase) cs ∧ Acct g (cls s.phase) cs (modelBytes s)

theorem parseAcct_init : ParseAcct .empty none ({} : Session) :=
  .inr ⟨[], fun more => by simp, fun R => rfl, rfl⟩

/-- One session step keeps the parse relation with the account. The structure follows
`Contracts.Reply.step_inv`. -/
theorem step_acct {W : ByteArray} {g : Option ByteArray} {s : Session} (inv : ParseAcct W g s)
    (input : Input) : ParseAcct (W ++ wireOf input) (keyOf s.phase <|> g) (step s input) := by
  unfold step
  generalize ha : Adv s input = a
  obtain ⟨pend, loadKey, -, -⟩ := ha ▸ advance_ok s input
  have clsStep := ha ▸ advance_cls s input
  have bytes : modelBytes a = modelBytes s := ha ▸ advance_bytes s input
  obtain ⟨fs, t, c, res⟩ := drain_consumes (a.pending.size / 8 + 1) a
  rcases res with res | res
  rotate_left
  · left; rw [res, pause_def]; rfl
  rw [res]
  have idle : Reading a.phase = false → fs = [] ∧ t = a := by
    intro quiet
    rcases c.short with done | ⟨f, rest, head, _, _⟩
    · exact done
    · rw [head.reading] at quiet; cases quiet
  rcases inv with done | ⟨cs, records_eq, stage, acct⟩
  · have aDone : cls a.phase = .done := done_step (done ▸ clsStep)
    have quiet : Reading a.phase = false := by
      cases r : Reading a.phase
      · rfl
      · exact absurd aDone (reading_cls r)
    obtain ⟨_, rfl⟩ := idle quiet
    exact .inl aDone
  have stageA : ProvableZdr.Gate.Contracts.Reply.Stage g (cls a.phase) cs := stage_step clsStep stage
  have acctA : Acct g (cls a.phase) cs (modelBytes a) := by
    rw [bytes]; exact acct_step clsStep stage acct
  have regauge : ∀ c', ClsStep (cls s.phase) c' → ProvableZdr.Gate.Contracts.Reply.Stage g c' cs → ProvableZdr.Gate.Contracts.Reply.Stage (keyOf s.phase <|> g) c' cs := by
    intro c' step st
    cases hk : keyOf s.phase with
    | none => simpa using st
    | some sk => exact stage_regauge (load_step (cls_of_keyOf hk ▸ step)) st
  have regaugeAcct : ∀ c' b, ClsStep (cls s.phase) c' → Acct g c' cs b →
      Acct (keyOf s.phase <|> g) c' cs b := by
    intro c' b step st
    cases hk : keyOf s.phase with
    | none => simpa using st
    | some sk => exact acct_regauge (load_step (cls_of_keyOf hk ▸ step)) st
  rcases pend with pend | aDone
  rotate_left
  · have quiet : Reading a.phase = false := by
      cases r : Reading a.phase
      · rfl
      · exact absurd aDone (reading_cls r)
    obtain ⟨_, rfl⟩ := idle quiet
    exact .inl aDone
  have recA : ∀ more, records ((W ++ wireOf input) ++ more) = cs ++ records (a.pending ++ more) := by
    intro more
    rw [pend, ByteArray.append_assoc, ByteArray.append_assoc, records_eq]
  rcases c.short with ⟨rfl, rfl⟩ | ⟨f, rest, head, rfl, rfl⟩
  · exact .inr ⟨cs, by simpa using recA, regauge _ clsStep stageA, regaugeAcct _ _ clsStep acctA⟩
  · have dstage := dispatch_stage (t := {a with pending := rest}) head.reading head.lengthOk stageA
    have dacct := dispatch_acct (t := {a with pending := rest}) (f := f) head.reading head.lengthOk
      stageA acctA
    have ghost : (keyOf a.phase <|> g) = (keyOf s.phase <|> g) := by
      cases hk : keyOf a.phase with
      | some sk =>
        have : a.phase = .load sk := by
          have rd := head.reading
          unfold keyOf at hk; split at hk <;> simp_all [reading_def]
        rw [loadKey sk this]
      | none =>
        cases hs : keyOf s.phase with
        | none => rfl
        | some sk =>
          exfalso
          rcases load_step (cls_of_keyOf hs ▸ clsStep) with l | d
          · have rd := head.reading
            cases hp : a.phase <;> simp_all [cls, keyOf, reading_def]
            all_goals (rename_i next; cases next <;> simp_all [cls, keyOf])
          · exact reading_cls head.reading d
    rcases dispatch_pending {a with pending := rest} f with same | stop
    · refine .inr ⟨cs ++ [f], fun more => ?_, ghost ▸ dstage, ghost ▸ dacct⟩
      rw [recA, head.records more, same]; simp
    · left; rw [stop]; rfl

theorem fold_acct {W : ByteArray} {g : Option ByteArray} {s : Session} (inv : ParseAcct W g s)
    (ins : List Input) : ParseAcct (W ++ wiresOf ins) (ghostAfter g s ins) (ins.foldl step s) := by
  induction ins generalizing W g s with
  | nil => simpa [wiresOf, ghostAfter] using inv
  | cons i rest ih =>
    have := ih (step_acct inv i)
    simpa [wiresOf, ghostAfter, ByteArray.append_assoc] using this

/-- The parse relation with the account at a monitor cut, with the origin of its key. -/
def MonAcct (h : List Edge) : Prop :=
  ∃ g, ParseAcct (readsOf installed h) g (cutMon h).session ∧ ∀ sk, g = some sk → Wit h sk

theorem monAcct_nil : MonAcct [] := ⟨none, parseAcct_init, fun _ k => by cases k⟩

theorem monAcct_snoc {h : List Edge} (ih : MonAcct h) (e : Edge) : MonAcct (h ++ [e]) := by
  obtain ⟨g, inv, wit⟩ := ih
  obtain ⟨sess, -⟩ := Contracts.Reply.monAt_snoc h e
  obtain ⟨ins, eqS, sh, wires, -, -⟩ := observe_shape (cutMon h) e
  have reads : readsOf installed (h ++ [e]) = readsOf installed h ++ wiresOf ins := by
    rw [readsOf_snoc, wires]
  refine ⟨ghostAfter g (cutMon h).session ins, ?_, ?_⟩
  · rw [sess, eqS, reads]
    exact fold_acct inv ins
  · intro sk held
    rcases ghost_shaped sh held with old | here
    · exact (wit sk old).snoc e
    · exact ⟨h, [e], rfl, here⟩

theorem monAcct_all (h : List Edge) : MonAcct h := by
  have rev : ∀ r : List Edge, MonAcct r.reverse := by
    intro r
    induction r with
    | nil => exact monAcct_nil
    | cons e r ih => rw [List.reverse_cons]; exact monAcct_snoc ih e
  simpa using rev h.reverse

theorem readsOf_append (m : Model) (a b : List Edge) :
    readsOf m (a ++ b) = readsOf m a ++ readsOf m b := by
  unfold readsOf
  rw [List.filterMap_append, List.foldl_append]
  exact foldl_append_from _ _

end Written

/-- At a cut where the session has loaded the model, its `writeModel` chunks are the
authenticated weights, given that the received LOAD key is the session's. -/
theorem written_weights_of {tr : Trace} (link : LoadKeyLink tr) : WrittenWeights tr := by
  intro pre tail w reqs keys n split auth phase
  change cls (cutMon pre).session.phase = .ready keys n ∨
    cls (cutMon pre).session.phase = .serving keys n at phase
  change modelBytes (cutMon pre).session = w.toList
  obtain ⟨g, inv, wit⟩ := Written.monAcct_all pre
  have key : ∀ sk, g = some sk → Spec.Gate.sk (received installed tr) = some sk ∧
      ∃ raw d, (received installed tr).nsm.head? = some raw ∧ document raw = some d := by
    intro sk ghost
    obtain ⟨before, after, cut, held⟩ := wit sk ghost
    exact link before (after ++ tail) sk (by rw [split, cut, List.append_assoc]) held
  rcases inv with done | ⟨cs, recs, stage, acct⟩
  · rcases phase with p | p <;> rw [p] at done <;> cases done
  have frames : (received installed tr).frames =
      cs ++ records ((cutMon pre).session.pending ++ readsOf installed tail) := by
    rw [received_frames, split, Written.readsOf_append, recs]
  have close : ∀ kw cs2 cs4 w0, Loaded g kw keys cs cs2 →
      (∀ R, chunkLoop kw keys chunkCount (cs2 ++ R) = some (cs4 ++ R, w0)) →
      Written.Accum g keys cs chunkCount (modelBytes (cutMon pre).session) →
      modelBytes (cutMon pre).session = w.toList := by
    intro kw cs2 cs4 w0 loaded loop acct
    have ⟨_, _, _, sk, ghost, _⟩ := loaded
    have l := loadKeys_of_loaded loaded frames (fun sk' held => (key sk' held).1) (key sk ghost).2
    have found := weightsOf_of_loop l (loop _)
    rw [auth] at found
    rw [(Prod.mk.inj (Option.some.inj found)).1]
    exact acct kw cs2 cs4 w0 loaded (by simpa using loop [])
  rcases phase with p | p
  · rw [p] at stage acct
    obtain ⟨kw, cs2, cs4, w0, loaded, loop, -⟩ := stage
    exact close kw cs2 cs4 w0 loaded loop acct
  · rw [p] at stage acct
    obtain ⟨kw, cs2, cs4, w0, loaded, loop, -, -⟩ := stage
    exact close kw cs2 cs4 w0 loaded loop acct

end ProvableZdr.Gate.Proof.Files
