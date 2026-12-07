import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadRunA

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

theorem Env.byte_at (E : Env) (j : Nat) (h : j < E.raw.size) : E.at j = E.raw[j].toNat := by
  simp [Env.at, Array.getD, h, ByteArray.getElem_eq_getElem_data]

theorem smallVal {E : Env} (hp : E.pos < E.raw.size) (ha : E.hd % 32 < 24) :
    Val E (E.hd / 32) (E.hd % 32) (E.pos+1) := by
  have byte := E.byte_at E.pos hp
  have lt : E.hd < 256 := E.at_lt E.pos
  refine ⟨fun _ => ?_, by omega, by omega, by omega⟩
  simpa only [Env.hd, byte] using cborHead_small hp (by simpa only [Env.hd, byte] using ha)

theorem longVal {E : Env} {j v : Nat} (hp : E.pos < E.raw.size) (ai : E.hd % 32 = 24 + j)
    (width : j < 4) (room : E.pos + 1 + 2^j ≤ E.raw.size)
    (value : v = Hpke.fromBE (E.raw.extract (E.pos+1) (E.pos+1+2^j))) (lt : v < 2^64) :
    Val E (E.hd / 32) v (E.pos + 1 + 2^j) := by
  have byte := E.byte_at E.pos hp
  have major : E.hd < 256 := E.at_lt E.pos
  refine ⟨fun _ => ?_, room, lt, by omega⟩
  rw [value]
  simpa only [Env.hd, byte] using cborHead_long hp (by simpa only [Env.hd, byte] using ai) width room

theorem octetVal {E : Env} (hp : E.pos < E.raw.size) (ai : E.hd % 32 = 24)
    (room : E.pos+1 < E.raw.size) : Val E (E.hd / 32) (E.at (E.pos+1)) (E.pos+2) := by
  apply longVal (j := 0) hp ai (by decide) (by simp; omega)
  · simp only [Nat.pow_zero, extract_one (show E.pos+1+1 ≤ E.raw.size by omega), fromBE_one]
    exact E.byte_at _ room
  · have := E.at_lt (E.pos+1); omega

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
