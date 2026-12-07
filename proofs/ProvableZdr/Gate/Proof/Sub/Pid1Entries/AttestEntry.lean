import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle
import ProvableZdr.Gate.Proof.Sub.Port.AttestMonitorAlign

/-! # `AttestArrival`: the challenge at the ATTEST entry `0x400d32`

In state 0 the dispatch at `0x400d21` lands at `0x400d28` (`cmp $1,%r12d`), and `0x400d2c`
(`jne 0x40105c`) falls through to the ATTEST arm's entry `0x400d32` only for kind 1. The read-section
walk delivers `Arrival 1 0` there (`AttestArrivalAt`, the walk's clause `.attest`). This file turns
that arrival into the statement `NonceAtStart` uses: the challenge of the received
stream is the 32-byte body in the receive buffer. `attestArrival_holds` closes it with the main proof's
suppliers of the walk (`walkPremises`, `idleFrame`, `readEdge_holds`), as `loadEntry_holds` does.

* the record point's state byte 0 fixes the origin's phase `.attest` (`RecordMemory`), and
  `lengthOk .attest 1 n` forces `n = 32`;
* dispatching the frame moves the monitor to `.drawing body 0` (`complete_challenge`);
* the monitor's parse relation (`Contracts.Reply.monInv_all`) at a `.drawing` cut gives the first
  accepted kind-1 frame of the received stream, so `challenge` is defined there; the port track's
  `attest_drawing_prefix` names it the nonce of the first `.drawing _ 0` cut, and the draw fold
  (`draw_fold_track`) keeps that nonce up to the arrival, so it is `body`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Reply (cls monInv_all received_frames next_cons nextRec_eqn cutMon drawc Early)

/-! ### Statements -/

/-- `NonceAtStart`: at the ATTEST entry the challenge of the
received stream is the 32 bytes in the receive buffer. -/
def AttestArrival : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x400d32 → ∃ body, body.size = 32 ∧ challenge (rxAt installed h) = some body ∧
  bytesAt s 0x4510c0 body

/-- Read-section walk, ATTEST arm: an ATTEST frame (kind 1) arrives at `0x400d32` in state 0. -/
def AttestArrivalAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400d32 → Arrival 1 0 h s

/-! ### The origin's phase and the dispatched frame -/

theorem record_attest {s : KernelState} {rx : Received} {p : Phase} {ready : Bool} {next : Nat}
    (rec : RecordMemory s rx p ready next) (state : Control.gateByte s 0x5510e0 = some 0) :
    p = .attest := by
  cases p <;> simp only [RecordMemory] at rec
  case attest => rfl
  case load key => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case weights kw k j => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case ready k i => exact absurd ((stateByte rec.1).symm.trans state) (by decide)

/-- Copy of `Contracts.Wire.complete_challenge` (`Contracts/Wire/ChallengeBoundary.lean`, which no
module of the main-proof build imports): a complete challenge consumes its encoding and the monitor
starts drawing. -/
theorem complete_challenge {s : Session} {body : ByteArray} (phase : s.phase = .attest)
    (size : body.size = 32) :
    let next := step {s with pending := .empty} (.wire (Frame.mk 1 body).encode)
    next.pending = .empty ∧ next.phase = .drawing body 0 := by
  rcases s with ⟨life,ph,buf,actions⟩
  cases phase
  let f := Frame.mk 1 body
  obtain ⟨magic,tag,len,payload⟩ := encoded_fields f (show f.body.size < 2^32 by change body.size < _; omega)
  have total : f.encode.size = 40 := by rw [encoded_size]; change 8+body.size = _; omega
  have eof : f.encode.extract 40 f.encode.size = .empty := ByteArray.extract_eq_empty_iff.mpr (by rw [total]; simp)
  change f.encode[3]! = 1 at tag
  change Hpke.fromBE (f.encode.extract 4 8) = body.size at len
  change f.encode.extract 8 (8 + body.size) = body at payload
  dsimp only
  constructor
  all_goals
    unfold step
    extract_lets advance
    have reduced : advance = {lifetimeMs := life, phase := .attest, pending := f.encode, actions := actions} := by
      exact congrArg (fun buf => Session.mk life .attest buf actions) ByteArray.empty_append
    rw [reduced]
  all_goals first
    | change ((if decide (f.encode.size < 8) then _ else
      if (f.encode.extract 0 3 != "ZG1".toUTF8 || !lengthOk .attest f.encode[3]! (Hpke.fromBE (f.encode.extract 4 8))) then _
      else if f.encode.size < 8 + Hpke.fromBE (f.encode.extract 4 8) then _ else _ : Id Session).run).pending = _
    | change ((if decide (f.encode.size < 8) then _ else
      if (f.encode.extract 0 3 != "ZG1".toUTF8 || !lengthOk .attest f.encode[3]! (Hpke.fromBE (f.encode.extract 4 8))) then _
      else if f.encode.size < 8 + Hpke.fromBE (f.encode.extract 4 8) then _ else _ : Id Session).run).phase = _
  all_goals simp only [total,magic,tag,len,size,Nat.reduceLT,decide_false,bne_self_eq_false,lengthOk,
    Nat.reduceAdd,BEq.refl,↓reduceIte,Bool.false_or,Bool.not_true,Bool.false_eq_true] at *
  all_goals simp only [payload,eof,Id.run_pure] <;> rfl

/-! ### The challenge of the received stream -/

section Challenge

set_option quotPrecheck false
local notation "Next" => privconst% ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame

/-- A frame the parser returns passes its length check and has the asked kind. -/
theorem next_some {p : Phase} {k : UInt8} :
    ∀ {L : List Frame} {f : Frame} {R : List Frame},
      Next p k L = some (f, R) → lengthOk p f.kind f.body.size = true ∧ f.kind = k
  | [], f, R, hn => by
    rw [nextRec_eqn] at hn
    exact absurd hn (by simp)
  | g :: L, f, R, hn => by
    by_cases ok : lengthOk p g.kind g.body.size = true
    · rw [next_cons ok] at hn
      by_cases eq : g.kind = k
      · simp only [eq, ↓reduceIte] at hn
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
        exact ⟨ok, eq⟩
      · simp only [eq, ↓reduceIte] at hn
        exact next_some hn
    · rw [nextRec_eqn] at hn
      simp only [ok, Bool.not_false, ↓reduceIte] at hn
      exact absurd hn (by simp)

/-- At a `.drawing` cut the received stream has a challenge. -/
theorem challenge_some_of_drawing {h : List Edge} {c : ByteArray} {k : Nat}
    (phase : (monAt installed h).session.phase = .drawing c k) :
    ∃ n, challenge (rxAt installed h) = some n := by
  obtain ⟨⟨g, parse, _⟩, _⟩ := monInv_all h
  have st : cls (cutMon h).session.phase = .attested := by
    change cls (monAt installed h).session.phase = _
    rw [phase]
    rfl
  rcases parse with done | ⟨cs, recs, stage⟩
  · rw [st] at done
    cases done
  · rw [st] at stage
    obtain ⟨a, next⟩ := stage
    have frames : (rxAt installed h).frames =
        cs ++ records ((cutMon h).session.pending ++ .empty) := by
      rw [received_frames, ← recs .empty]
      congr 1
      exact ByteArray.append_empty.symm
    have hn := next (records ((cutMon h).session.pending ++ .empty))
    obtain ⟨ok, kind⟩ := next_some hn
    have size : a.body.size = 32 := by
      rw [kind] at ok
      simpa [lengthOk] using ok
    refine ⟨a.body, ?_⟩
    unfold challenge
    rw [frames, hn]
    simp [size, guard]

end Challenge

/-- The draw fold from a `.drawing nonce _` session never draws another nonce. -/
theorem fold_drawing_nonce {nonce : ByteArray} :
    ∀ (ds : List ByteArray) {s : Session},
      ((∃ k, s.phase = .drawing nonce k) ∨ (∃ b, s.phase = .nsm b) ∨ s.phase = .truncating) →
      ∀ {c k}, (ds.foldl drawStep s).phase = .drawing c k → c = nonce
  | [], s, inv, c, k, fin => by
    simp only [List.foldl_nil] at fin
    rcases inv with ⟨k', e⟩ | ⟨b, e⟩ | e <;> rw [e] at fin <;> cases fin
    rfl
  | d :: ds, s, inv, c, k, fin => by
    simp only [List.foldl_cons] at fin
    refine fold_drawing_nonce ds ?_ fin
    rcases inv with ⟨k', e⟩ | ⟨b, e⟩ | e
    · have trans := Receive.attest_draw_phase e d
      change (step s (.draw d)).phase = _ at trans
      change (∃ k, (step s (.draw d)).phase = _) ∨ (∃ b, (step s (.draw d)).phase = _) ∨
        (step s (.draw d)).phase = _
      rw [trans]
      split
      · split
        · exact .inr (.inl ⟨d, rfl⟩)
        · split
          · exact .inr (.inr rfl)
          · exact .inl ⟨k' + 1, rfl⟩
      · exact .inr (.inr rfl)
    · have keep : drawStep s d = s := by
        cases s with
        | mk l ph p a => cases e; rfl
      rw [keep]
      exact .inr (.inl ⟨b, e⟩)
    · have keep : drawStep s d = s := by
        cases s with
        | mk l ph p a => cases e; rfl
      rw [keep]
      exact .inr (.inr e)

/-- At a `.drawing body 0` cut the challenge of the received stream is `body`. -/
theorem challenge_of_drawing {h : List Edge} {body : ByteArray}
    (phase : (monAt installed h).session.phase = .drawing body 0) :
    challenge (rxAt installed h) = some body := by
  obtain ⟨n, hn⟩ := challenge_some_of_drawing phase
  obtain ⟨pre, later, nonce, split, start, _, uniq⟩ :=
    attest_drawing_prefix (h := h) (.inl ⟨body, 0, phase⟩)
  have nn : n = nonce := uniq [] n (by rw [List.append_nil]; exact hn)
  rcases draw_fold_track (later := later) start with late | ⟨_, snap⟩
  · rw [← split] at late
    exact (late (earlyAtt_early (.inl ⟨body, 0, phase⟩))).elim
  · have fin := congrArg Prod.fst snap
    change (monAt installed (pre ++ later)).session.phase =
      ((later.filterMap drawc).foldl drawStep (monAt installed pre).session).phase at fin
    rw [← split, phase] at fin
    have bn : body = nonce :=
      fold_drawing_nonce (later.filterMap drawc) (.inl ⟨0, start⟩) fin.symm
    rw [hn, nn, bn]

/-- The arrival of an ATTEST frame in state 0 fixes the challenge. -/
theorem attestNonce_of_arrival {h : List Edge} {s : KernelState} (arrival : Arrival 1 0 h s) :
    ∃ body, body.size = 32 ∧ challenge (rxAt installed h) = some body ∧
      bytesAt s 0x4510c0 body := by
  obtain ⟨h0, s0, w0, body, since, valid, session, bodyAt, _, state⟩ := arrival
  have state0 : Control.gateByte s0 0x5510e0 = some 0 :=
    (since.static 0x5510e0 (.inr ⟨by omega, by omega⟩)).symm.trans state
  have phase0 := record_attest since.record state0
  have size : body.size = 32 := by
    rw [phase0] at valid
    simpa [lengthOk] using valid
  have phase : (monAt installed h).session.phase = .drawing body 0 := by
    rw [session]
    exact (complete_challenge phase0 size).2
  exact ⟨body, size, challenge_of_drawing phase, bodyAt⟩

/-- `AttestArrival` from the walk's arrival at the ATTEST entry. -/
theorem attestArrival_of_arrival (arrival : AttestArrivalAt) : AttestArrival :=
  fun inv sel pc => attestNonce_of_arrival (arrival inv sel pc)

/-! ### The walk's arrival -/

/-- An ATTEST frame arrives at `0x400d32` in state 0: the walk's clause there at PID 1's live
context. -/
theorem attestArrivalAt_of_walk (walk : ∀ {h s w}, Invariant installed h s w → Walk h s) :
    AttestArrivalAt := by
  intro h s w inv active pc
  have vis := (walk inv).live active
  have at_ : s.RIP.toNat = 0x400d32 := by rw [pc]; rfl
  rw [at_] at vis
  unfold Vis at vis
  rw [lookup_attest] at vis
  exact vis.1.live

/-- At the ATTEST entry the completed tag-1 frame comes from a state-0 record point. -/
theorem attestArrivalAt_holds : AttestArrivalAt :=
  attestArrivalAt_of_walk fun inv =>
    walk_of_run walkPremises idleFrame readEdge_holds (Walk.run walkPremises) inv

/-- The ATTEST entry: the challenge is the 32-byte body in the receive buffer. -/
theorem attestArrival_holds : AttestArrival :=
  attestArrival_of_arrival attestArrivalAt_holds

end ProvableZdr.Gate.Proof.Pid1Entries
