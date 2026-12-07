import ProvableZdr.Gate.Frames

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate

local syntax "sessionDef%" ident : term
local macro_rules
  | `(sessionDef% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId)))

local syntax "unfoldSession " ident : tactic
local macro_rules
  | `(tactic| unfoldSession $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))))

private theorem drain_empty (fuel : Nat) (s : Session) (empty : s.pending = .empty) :
    (sessionDef% drain) fuel s = s := by
  cases fuel with
  | zero => rfl
  | succ n =>
    change (if _ || decide (s.pending.size < 8) then pure s else _ : Id Session).run = s
    simp [empty]

/-- Complete one frame accumulated over socket reads. The caller supplies the
same byte equality as the final body-read cut. No bytes remain to redispatch. -/
theorem ready_complete_frame {s : Session} {keys index} (phase : s.phase = .ready keys index)
    (last : ByteArray) (f : Frame) (joined : s.pending ++ last = f.encode)
    (fits : f.body.size < 2^32) (valid : lengthOk s.phase f.kind f.body.size = true) :
    step s (.wire last) = (sessionDef% dispatch) {s with pending := .empty} f := by
  rcases s with ⟨life,ph,buf,actions⟩
  cases phase
  obtain ⟨magic,tag,len,body⟩ := encoded_fields f fits
  have total := encoded_size f
  have header : ¬ f.encode.size < 8 := by omega
  have full : ¬ f.encode.size < 8 + f.body.size := by omega
  have rest : f.encode.extract (8 + f.body.size) f.encode.size = .empty :=
    ByteArray.extract_eq_empty_iff.mpr (by rw [total]; simp)
  change lengthOk (.ready keys index) f.kind f.body.size = true at valid
  change buf ++ last = f.encode at joined
  change (sessionDef% drain) ((buf ++ last).size / 8 + 1)
    ⟨life,.ready keys index,buf ++ last,actions⟩ = _
  rw [joined]
  change (if decide (f.encode.size < 8) then _ else
    if (f.encode.extract 0 3 != "ZG1".toUTF8 || !lengthOk (.ready keys index)
      f.encode[3]! (Hpke.fromBE (f.encode.extract 4 8))) then _ else
    if f.encode.size < 8 + Hpke.fromBE (f.encode.extract 4 8) then _ else _ : Id Session).run = _
  simp only [header,decide_false,Bool.false_eq_true,↓reduceIte,magic,bne_self_eq_false,tag,len,
    valid,Bool.not_true,Bool.false_or,full,body,rest,Id.run_pure]
  apply drain_empty
  generalize f = frame
  rcases frame with ⟨kind,bytes⟩
  change ((sessionDef% dispatch) ⟨life,.ready keys index,.empty,actions⟩ ⟨kind,bytes⟩).pending = _
  unfoldSession dispatch
  split <;> repeat' first | rfl | split

/-- A completed REQ read scrubs the crypto temporaries. Authentication either
supplies the pipe input for this counter or queues FAIL with the same counter. -/
theorem request_wire_result {s : Session} {keys index} (phase : s.phase = .ready keys index)
    {last body : ByteArray} (joined : s.pending ++ last = (Frame.mk 2 body).encode)
    (size : body.size = 1048) :
    step s (.wire last) =
      match openReq keys index ⟨2,body⟩ with
      | some plain => {s with
          phase := .starting keys index
          pending := .empty
          actions := (s.actions.push .scrubCrypto).push (.preparePipes (lines plain))}
      | none => {s with
          phase := .sending fail (.ready keys index)
          pending := .empty
          actions := (s.actions.push .scrubCrypto).push (.send fail)} := by
  rw [ready_complete_frame phase last ⟨2,body⟩ joined (by change body.size < 2^32; omega)
    (by change lengthOk s.phase 2 body.size = true; rw [size]; rfl)]
  rcases s with ⟨life,ph,buf,actions⟩
  cases phase
  change (match openReq keys index ⟨2,body⟩ with | none => _ | some _ => _) = _
  cases openReq keys index ⟨2,body⟩ <;> rfl

end ProvableZdr.Gate.Proof.Receive
