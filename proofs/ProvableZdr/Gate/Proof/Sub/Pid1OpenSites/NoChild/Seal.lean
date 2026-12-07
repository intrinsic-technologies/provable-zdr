import ProvableZdr.Gate.Contracts.Reply.SessionMonitor
import ProvableZdr.Gate.Contracts.Receive.LoadMemcpy
import ProvableZdr.Gate.Proof.Wire

/-! # The not-started reply seals under a serving session's keys

`sealRep keys i (frameOf .notStarted .empty)` succeeds whenever the monitor's session serves
attempt `i` under `keys`: the parse relation (`monInv_all`) puts a LOAD record that opened to
`keys` (so `keys.rep` is a 16-byte HPKE export) and an accepted request with index `i` (so
`i < 2^64`) behind every serving phase. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Reply (cutMon monInv_all ParseInv Stage Loaded cls Cls)

open Lean in
local macro "hpke%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Hpke (`ProvableZdr.Spec.Gate.Hpke ++ n.getId)))

/-- The index of an accepted request path is a 64-bit counter. -/
theorem requestPath_lt {keys : Keys} {wanted n : Nat} {fs : List Frame} {req : ByteArray}
    (p : RequestPath keys wanted n fs req) : wanted < 2^64 := by
  induction p with
  | @accept f fs req _ _ op =>
    unfold openReq at op
    by_cases lt : wanted < 2^64
    · exact lt
    · simp [lt, guard, failure] at op
  | skip _ _ _ _ ih => exact ih
  | advance _ _ _ _ _ ih => exact ih

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- Both exported request keys of an opened LOAD record have 16 bytes. -/
theorem openLoad_rep {sk body kw : ByteArray} {keys : Keys} (h : openLoad sk body = some (kw, keys)) :
    keys.rep.size = 16 := by
  unfold openLoad at h
  obtain ⟨_, _, h⟩ := bind_some h
  obtain ⟨_, _, h⟩ := bind_some h
  obtain ⟨_, _, h⟩ := bind_some h
  obtain ⟨_, _, h⟩ := bind_some h
  obtain ⟨_, _, h⟩ := bind_some h
  obtain ⟨rep, exported, h⟩ := bind_some h
  cases h
  exact ProvableZdr.Gate.Proof.Receive.labeledExpand_size_le32 (by decide) (by decide) exported

/-- The not-started record fills a whole frame. -/
theorem unstarted_size : (frameOf .notStarted .empty).size = frameSize := by
  have zs : ∀ n, (zeros n).size = n := fun n => by simp [zeros, ByteArray.size]
  simp only [frameOf, ByteArray.size_append, ByteArray.size_push, ProvableZdr.Gate.Proof.be_size, zs,
    frameSize]
  have u : "ZR3".toUTF8.size = 3 := by decide
  have e : ByteArray.empty.size = 0 := rfl
  have x : (ByteArray.empty.extract 0 0).size = 0 := by decide
  simp only [ite_self, e, Nat.zero_min, u, x]
  omega

/-- The reference seal succeeds for a valid counter, a full frame and a 16-byte key. -/
theorem sealRep_some {keys : Keys} {i : Nat} {m : ByteArray} (lt : i < 2^64) (size : m.size = frameSize)
    (key : keys.rep.size = 16) : ∃ f, sealRep keys i m = some f := by
  have nonceSize : (nonce 0 i).size = 12 := by
    simp only [nonce, ByteArray.size_append, ProvableZdr.Gate.Proof.be_size]
  have aad : Standards.NIST.GCM.SupportedLengths.maximum.A (8 * repAAD.size) = true := by decide
  have plain : Standards.NIST.GCM.SupportedLengths.maximum.P (8 * frameSize) = true := by decide
  have cipherSome : ∃ c, (hpke% cipher) keys.rep = some c := by
    rw [hpke% cipher.eq_def]
    split
    · exact ⟨_, rfl⟩
    · rename_i bad; exact (bad key).elim
  obtain ⟨c, hc⟩ := cipherSome
  unfold sealRep Hpke.gcmSeal
  simp [nonceSize, aad, plain, hc, lt, size, guard, bind, Option.bind, pure]

/-- At a monitor cut whose session serves attempt `i` under `keys`, the not-started reply seals. -/
theorem sealRep_of_serving {h : List Edge} {keys : Keys} {i : Nat}
    (serving : cls (monAt installed h).session.phase = .serving keys i) :
    ∃ f, sealRep keys i (frameOf .notStarted .empty) = some f := by
  obtain ⟨⟨g, pinv, _⟩, _⟩ := monInv_all h
  have serving' : cls (cutMon h).session.phase = .serving keys i := serving
  rcases pinv with done | ⟨cs, _, stage⟩
  · rw [serving'] at done; cases done
  rw [serving'] at stage
  obtain ⟨kw, cs2, cs4, w, ⟨a, cs1, ld, sk, _, _, _, opened⟩, _, ⟨req, path⟩, _⟩ := stage
  exact sealRep_some (requestPath_lt (path [])) unstarted_size (openLoad_rep opened)

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
