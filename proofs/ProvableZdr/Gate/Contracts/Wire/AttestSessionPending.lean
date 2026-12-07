import ProvableZdr.Gate.Contracts.Wire.AttestResponseMonitor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-! # The session buffer across draws and NSM responses

A getrandom result or an NSM response never adds bytes to the session's
pending buffer: the transition either keeps it or empties it, and the
following drain stops at once outside the reading phases. -/

local macro "advanceT" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.advance)
local macro "pauseT" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.pause)
local macro "sendFrameT" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.sendFrame)
local macro "emitT" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.emit)
local macro "drainT" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.drain)
local macro "readingT" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.reading)
local syntax "simpSession" ident : tactic
macro_rules
  | `(tactic| simpSession $n:ident) =>
    `(tactic| simp only [$(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))):ident])

private theorem drain_idle (Y : Session) (k : Nat) (idle : readingT Y.phase = false) : drainT (k+1) Y = Y := by
  simpSession drain
  simp [idle,Id.run]
  rfl

theorem draw_pending_small {l nonce n p acts b} (small : p.size < 8) :
    (step ⟨l,.drawing nonce n,p,acts⟩ (.draw b)).pending.size < 8 := by
  have adv : advanceT ⟨l,.drawing nonce n,p,acts⟩ (.draw b) =
      if b.size != 32 then pauseT ⟨l,.drawing nonce n,p,acts⟩ else
      match Hpke.publicKey b with
      | some pk => emitT {(⟨l,.drawing nonce n,p,acts⟩ : Session) with phase := .nsm b} (.attest (attestation nonce pk))
      | none => if n+1 == 8 then pauseT ⟨l,.drawing nonce n,p,acts⟩
        else {(⟨l,.drawing nonce n,p,acts⟩ : Session) with phase := .drawing nonce (n+1)} := rfl
  unfold step
  rw [adv]
  split
  · rw [drain_idle _ _ rfl]; exact (by decide : ByteArray.empty.size < 8)
  · split
    · rw [drain_idle _ _ rfl]; exact small
    · split
      · rw [drain_idle _ _ rfl]; exact (by decide : ByteArray.empty.size < 8)
      · rw [drain_idle _ _ rfl]; exact small

theorem nsm_pending_small {l key p acts raw} (small : p.size < 8) :
    (step ⟨l,.nsm key,p,acts⟩ (.nsm raw)).pending.size < 8 := by
  have adv : advanceT ⟨l,.nsm key,p,acts⟩ (.nsm raw) =
      match document raw with
      | some doc => sendFrameT ⟨l,.nsm key,p,acts⟩ ⟨0x81,doc⟩ (.load key)
      | none => pauseT ⟨l,.nsm key,p,acts⟩ := rfl
  unfold step
  rw [adv]
  split
  · rw [drain_idle _ _ rfl]; exact small
  · rw [drain_idle _ _ rfl]; exact (by decide : ByteArray.empty.size < 8)

end ProvableZdr.Gate.Contracts.Wire
