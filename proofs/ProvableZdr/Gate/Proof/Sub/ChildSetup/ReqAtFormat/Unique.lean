import ProvableZdr.Gate.Proof.Machine.EngineReadRequest

/-! # One request per attempt and history

`ChildFds.ForkRequest h i req weights` reads `req` off the records of the bytes the monitor
consumed in `h`. Two such readings for the same history and attempt give the same request: the
records are the same, and the LOAD key behind each reading is a key the session held at a cut of
`h`, and a session holds at most one LOAD key over its life. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser Contracts.Reply
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def sendFrame_def reading_def
  sealBeforeSleep_def noChild_def)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- A request certified at a cut is still certified after more edges: later reads append to the
same stream and keep the earlier key witness. -/
theorem forkRequest_append {h i req weights} (request : ChildFds.ForkRequest h i req weights)
    (tail : List Edge) : ChildFds.ForkRequest (h ++ tail) i req weights := by
  obtain ⟨g, keys, cs, kw, afterLoad, afterWeights, read, key, load, weightsRead, path⟩ := request
  refine ⟨g, keys, cs, kw, afterLoad, afterWeights, fun X => ?_, fun sk atKey => ?_, load,
    weightsRead, path⟩
  · have stream : readsOf installed (h ++ tail) = readsOf installed h ++ readsOf installed tail := by
      unfold readsOf
      rw [List.filterMap_append, List.foldl_append, foldl_append_from]
    rw [stream, ByteArray.append_assoc]
    exact read _
  · obtain ⟨pre, rest, split, atCut⟩ := key sk atKey
    exact ⟨pre, rest ++ tail, by simp [split], atCut⟩

/-! ### One LOAD key per session -/

/-- The parser classes after the LOAD record: no phase of these classes holds a LOAD key. -/
def Late : Cls → Prop
  | .attest | .attested | .load => False
  | _ => True

theorem late_step {c c'} (step : ClsStep c c') (late : Late c) : Late c' := by
  cases step <;> first | exact late | trivial | exact late.elim

theorem cls_of_base_nsm : ∀ {p : Phase} {sk}, base p = .nsm sk → cls p = .attested := by
  intro p
  induction p with
  | nsm => intro _ _; rfl
  | sending f next ih => intro sk h; exact ih h
  | _ => intro sk h; simp [base] at h

theorem keyOf_none_of_base_nsm : ∀ {p : Phase} {sk}, base p = .nsm sk → keyOf p = none := by
  intro p
  induction p with
  | nsm => intro _ _; rfl
  | sending f next ih => intro sk h; exact ih h
  | _ => intro sk h; simp [base] at h

theorem keyOf_of_cls_load : ∀ {p : Phase}, cls p = .load → ∃ sk, keyOf p = some sk := by
  intro p
  induction p with
  | load sk => intro _; exact ⟨sk, rfl⟩
  | sending f next ih => intro h; exact ih h
  | _ => intro h; simp [cls] at h

/-- A session holds at most one LOAD key. -/
theorem keyAt_unique {s : Session} {a b : ByteArray} (ka : KeyAt s a) (kb : KeyAt s b) : a = b := by
  rcases ka with ka | ka <;> rcases kb with kb | kb
  · exact Option.some.inj (ka.symm.trans kb)
  · rw [keyOf_none_of_base_nsm kb] at ka; cases ka
  · rw [keyOf_none_of_base_nsm ka] at kb; cases kb
  · have same := ka.symm.trans kb
    injection same

theorem keyAt_not_late {s : Session} {sk : ByteArray} (k : KeyAt s sk) (late : Late (cls s.phase)) :
    False := by
  rcases k with k | k
  · rw [cls_of_keyOf k] at late; exact late
  · rw [cls_of_base_nsm k] at late; exact late

/-- The session holds the key `sk`, or is past the LOAD record. -/
def Fixed (s : Session) (sk : ByteArray) : Prop := KeyAt s sk ∨ Late (cls s.phase)

variable {s : Session} {input : Input}

macro "advKeep " h:ident : tactic => `(tactic| (
  simp only [pause_def, emit_def, sendFrame_def, rejectLoad_eqn, sealBeforeSleep_def, noChild_def, $h:ident]
  all_goals (repeat' split)
  all_goals (try (injections; subst_vars))
  all_goals (try simp only [cls, keyOf, base, $h:ident])
  all_goals (try contradiction)
  all_goals first
    | (left; rfl) | (right; left; rfl) | (right; right; rfl)
    | (simp_all [cls, keyOf, base]; done)))

/-- A step that does not dispatch keeps the NSM phase of a key, moves on to its LOAD phase, or
ends the session. -/
theorem adv_nsm_keep {sk : ByteArray} (hb : base s.phase = .nsm sk) :
    base (Adv s input).phase = .nsm sk ∨ keyOf (Adv s input).phase = some sk ∨
      cls (Adv s input).phase = .done := by
  cases hp : s.phase with
  | nsm sk0 =>
    obtain rfl : sk0 = sk := by rw [hp] at hb; simpa [base] using hb
    rw [advance_def, hp]
    cases input <;> advKeep hp
  | sending f next =>
    have hn : base next = .nsm sk := by rw [hp] at hb; simpa [base] using hb
    rw [advance_def, hp]
    cases input <;> advKeep hp
  | _ => rw [hp] at hb; simp [base] at hb

/-- A step that does not dispatch keeps a held LOAD key, or ends the session. -/
theorem adv_key_keep {sk : ByteArray} (hk : keyOf s.phase = some sk) :
    keyOf (Adv s input).phase = some sk ∨ cls (Adv s input).phase = .done := by
  have step := advance_cls s input
  rw [cls_of_keyOf hk] at step
  rcases load_step step with l | d
  · obtain ⟨sk', hk'⟩ := keyOf_of_cls_load l
    obtain ⟨-, -, keyed, -⟩ := advance_ok s input
    rcases keyed sk' hk' with same | nsm
    · left
      rw [hk']
      exact same.symm.trans hk
    · rw [keyOf_none_of_base_nsm nsm] at hk; cases hk
  · exact .inr d

theorem adv_fixed {sk : ByteArray} (fixed : Fixed s sk) : Fixed (Adv s input) sk := by
  rcases fixed with (k | b) | late
  · rcases adv_key_keep (input := input) k with k' | d
    · exact .inl (.inl k')
    · right; rw [d]; trivial
  · rcases adv_nsm_keep (input := input) b with b' | k' | d
    · exact .inl (.inr b')
    · exact .inl (.inl k')
    · right; rw [d]; trivial
  · exact .inr (late_step (advance_cls s input) late)

/-- A dispatched record keeps the key, or leaves the LOAD phase for good. -/
theorem dispatch_fixed {a : Session} {rest : ByteArray} {f : Frame} {sk : ByteArray}
    (rd : Reading a.phase = true) (fixed : Fixed a sk) :
    Fixed (Dispatch {a with pending := rest} f) sk := by
  unfold Fixed KeyAt at fixed ⊢
  cases hp : a.phase with
  | attest => rw [hp] at fixed; simp [keyOf, base, cls, Late] at fixed
  | load sk' =>
    have same : sk' = sk := by rw [hp] at fixed; simpa [keyOf, base, cls, Late] using fixed
    rw [dispatch_load (t := ⟨a.lifetimeMs, .load sk', rest, a.actions⟩) rfl]
    split
    · right; split <;> simp [cls, Late]
    · left; left; rw [← same]; rfl
  | weights kw keys j =>
    rw [dispatch_weights (t := ⟨a.lifetimeMs, .weights kw keys j, rest, a.actions⟩) rfl]
    right; split <;> (try split) <;> simp [cls, Late]
  | ready keys i =>
    rw [dispatch_ready (t := ⟨a.lifetimeMs, .ready keys i, rest, a.actions⟩) rfl]
    right; split <;> (try split) <;> (try split) <;> simp [cls, Late]
  | _ => rw [hp] at rd; simp [reading_def] at rd

theorem fixed_step {sk : ByteArray} (fixed : Fixed s sk) : Fixed (step s input) sk := by
  have fa := adv_fixed (input := input) fixed
  unfold step
  generalize Adv s input = a at fa ⊢
  obtain ⟨fs, t, c, res⟩ := drain_consumes (a.pending.size / 8 + 1) a
  rcases res with res | res
  · rw [res]
    rcases c.short with ⟨_, rfl⟩ | ⟨f, rest, head, _, rfl⟩
    · exact fa
    · exact dispatch_fixed head.reading fa
  · rw [res, pause_def]
    right; simp [cls, Late]

theorem fixed_fold {sk : ByteArray} : ∀ (ins : List Input) {s : Session}, Fixed s sk →
    Fixed (ins.foldl step s) sk
  | [], _, fixed => fixed
  | _ :: rest, _, fixed => fixed_fold rest (fixed_step fixed)

theorem fixed_append {h : List Edge} {sk : ByteArray} (fixed : Fixed (cutMon h).session sk) :
    ∀ tail : List Edge, Fixed (cutMon (h ++ tail)).session sk := by
  intro tail
  induction tail generalizing h with
  | nil => simpa using fixed
  | cons e rest ih =>
    have one : Fixed (cutMon (h ++ [e])).session sk := by
      obtain ⟨ins, eqS, -⟩ := observe_shape (cutMon h) e
      rw [(monAt_snoc h e).1, eqS]
      exact fixed_fold ins fixed
    simpa using ih one

/-- The LOAD keys witnessed at cuts of one history agree. -/
theorem wit_unique {h : List Edge} {a b : ByteArray} (wa : Wit h a) (wb : Wit h b) : a = b := by
  obtain ⟨p1, t1, e1, k1⟩ := wa
  obtain ⟨p2, t2, e2, k2⟩ := wb
  have main : ∀ {p q : List Edge} {x y : ByteArray} (m : List Edge), q = p ++ m →
      KeyAt (cutMon p).session x → KeyAt (cutMon q).session y → x = y := by
    intro p q x y m eq kx ky
    subst eq
    rcases fixed_append (.inl kx) m with k | late
    · exact keyAt_unique k ky
    · exact (keyAt_not_late ky late).elim
  have pre1 : p1 <+: h := ⟨t1, e1.symm⟩
  have pre2 : p2 <+: h := ⟨t2, e2.symm⟩
  rcases List.prefix_or_prefix_of_prefix pre1 pre2 with ⟨m, eq⟩ | ⟨m, eq⟩
  · exact main m eq.symm k1 k2
  · exact (main m eq.symm k2 k1).symm

/-! ### One request per record stream -/

/-- Copy of the private `Extra.EngineReplay.sameRequest`. -/
theorem sameRequest {keys wanted n fs a b} (left : RequestPath keys wanted n fs a)
    (right : RequestPath keys wanted n fs b) : a = b := by
  induction left with
  | accept _ _ hit => cases right <;> simp_all
  | skip _ _ empty _ ih => cases right <;> simp_all
  | advance _ _ old hit _ ih => cases right <;> simp_all

/-- The request of an attempt is a function of the history: both readings parse the records of
the same reads, with the one LOAD key the session held. -/
theorem forkRequest_unique {h i req weights req' weights'}
    (a : ChildFds.ForkRequest h i req weights) (b : ChildFds.ForkRequest h i req' weights') :
    req = req' := by
  obtain ⟨g, keys, cs, kw, aL, aW, read, wit, load, loop, path⟩ := a
  obtain ⟨g', keys', cs', kw', aL', aW', read', wit', load', loop', path'⟩ := b
  obtain ⟨R, recs⟩ := read .empty
  obtain ⟨R', recs'⟩ := read' .empty
  have same : cs ++ R = cs' ++ R' := recs.symm.trans recs'
  obtain ⟨at1, cs1, ld, sk, ghost, attest, loadAt, opened⟩ := load
  obtain ⟨at2, cs1', ld', sk', ghost', attest', loadAt', opened'⟩ := load'
  obtain rfl : sk = sk' := wit_unique (wit sk ghost) (wit' sk' ghost')
  have a1 := attest R
  rw [same, attest' R'] at a1
  have r1 : cs1 ++ R = cs1' ++ R' := (congrArg Prod.snd (Option.some.inj a1)).symm
  have l1 := loadAt sk R
  rw [r1, loadAt' sk R'] at l1
  have both := Option.some.inj l1
  obtain rfl : ld = ld' := (congrArg Prod.fst both).symm
  have r2 : aL ++ R = aL' ++ R' := (congrArg Prod.snd both).symm
  have keyEq := Option.some.inj (opened.symm.trans opened')
  obtain rfl : kw = kw' := congrArg Prod.fst keyEq
  obtain rfl : keys = keys' := congrArg Prod.snd keyEq
  have w1 := loop R
  rw [r2, loop' R'] at w1
  have r3 : aW ++ R = aW' ++ R' := (congrArg Prod.fst (Option.some.inj w1)).symm
  have p1 := path R
  rw [r3] at p1
  exact sameRequest p1 (path' R')

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
