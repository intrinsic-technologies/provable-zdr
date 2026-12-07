import ProvableZdr.Gate.Contracts.Receive.LoadCryptoStep

/-! # LOAD monitor outcomes at the measured rejection branches -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate

private theorem openLoad_of_failed_dh (d : LoadEntryData)
    (hdh : Hpke.dh d.key (d.body.extract 0 65) = none) : openLoad d.key d.body = none := by
  rw [openLoad_chain]
  simp [loadChain, d.bodySize, hdh, guard]

theorem openLoad_of_bad_tag (d : LoadEntryData) (tag : d.body.data[0]? ≠ some 4) :
    openLoad d.key d.body = none := by
  apply openLoad_of_failed_dh
  have len : (d.body.extract 0 65).size = 65 := by rw [ByteArray.size_extract, d.bodySize]; decide
  have h0 : 0 < (d.body.extract 0 65).data.size := by change 0 < (d.body.extract 0 65).size; omega
  have hb : 0 < d.body.data.size := by change 0 < d.body.size; rw [d.bodySize]; decide
  have first : (d.body.extract 0 65).data[0]? = d.body.data[0]? := by
    rw [Array.getElem?_eq_getElem h0, Array.getElem?_eq_getElem hb]
    simp [ByteArray.extract, ByteArray.copySlice, Array.getElem_extract]
  unfold Hpke.dh
  rw [first, beq_eq_false_iff_ne.mpr tag, Bool.and_false]
  rfl

theorem openLoad_of_bad_point (d : LoadEntryData)
    (point : Standards.SECG.ECC.Points.decodePublicKey Hpke.domain (fun _ => none)
        (d.body.extract 0 65) = none) : openLoad d.key d.body = none := by
  apply openLoad_of_failed_dh
  unfold Hpke.dh
  simp only [Option.bind_eq_bind, point, Option.bind_none]
  generalize (guard ((d.body.extract 0 65).size == 65 && (d.body.extract 0 65).data[0]? == some 4) : Option Unit) = test
  cases test <;> rfl

theorem openLoad_of_bad_ciphertext {d : LoadEntryData} {env : LoadEnv} (h : EnvOk d 44 env)
    (hkw : Hpke.gcmOpen env.gcmKey env.nonce .empty (d.body.extract 65 97) = none) :
    openLoad d.key d.body = none := by
  rw [openLoad_chain]
  unfold loadChain
  have h97 : (d.body.size == 97) = true := by rw [d.bodySize]; rfl
  have hdh := h.dhEq (by omega)
  have hpk := h.pkREq (by omega)
  have heae := h.eaeEq (by omega)
  have hsh := h.shEq (by omega)
  have hpsk := h.pskEq (by omega)
  have hinfo := h.infoEq (by omega)
  have hsec := h.secEq (by omega)
  have hgk := h.gKeyEq (by omega)
  have hnn := h.nonceEq (by omega)
  have hexp := h.expEq (by omega)
  have hbe : Hpke.be 12 (Hpke.fromBE env.nonce ^^^ 0) = env.nonce :=
    be12_xor_zero (h.nonce_size (by omega))
  have hlt96 : (0 : Nat) < 2 ^ 96 - 1 := by
    have : (1 : Nat) < 2 ^ 96 := Nat.one_lt_two_pow (by omega)
    omega
  have hg97 : (guard (d.body.size == 97) : Option Unit) = some () := by simp [guard, h97]
  have hguard : (guard ((0 : Nat) < 2 ^ 96 - 1) : Option Unit) = some () := by simp [guard, hlt96]
  simp only [Option.bind_eq_bind, Option.pure_def]
  rw [hg97, Option.bind_some, hdh, Option.bind_some, hpk, Option.bind_some, ← heae, hsh, Option.bind_some,
    ← hpsk, ← hinfo, ← hsec, hgk, Option.bind_some, hnn, Option.bind_some, hexp, Option.bind_some,
    hguard, Option.bind_some, hbe, hkw, Option.bind_none]

end ProvableZdr.Gate.Proof.Receive
