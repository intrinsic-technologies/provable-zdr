import ProvableZdr.Gate.Contracts.Wire.ObservedRead

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof

/-- A complete challenge consumes its entire encoding before the reference
monitor starts drawing the attestation key. -/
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

end ProvableZdr.Gate.Contracts.Wire
