import ProvableZdr.Gate.Proof.Crypto.ArrayOutput
import ProvableZdr.Gate.Proof.Crypto.Returned
import ProvableZdr.Gate.Proof.Crypto.Entry
import ProvableZdr.Gate.Proof.Crypto.HkdfModel
import Hkdf.Contracts

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate Prelude X86 LinuxUser CryptoBridge Hkdf.Spec Hkdf.Spec.Program

private theorem outputBytes {s t r f b} {v : EntryView s r} {out : MemoryRegion} {bs : ByteArray}
    (done : Done pid1 b v.watch f t) (bound : out.Bounded) (covers : v.Covers out)
    (read : readOutput out f.external = .ok bs) : bytesAt t out.start bs := by
  have cells := hkdfOutput read
  have len : bs.size = out.size := cells.1
  apply returned_bytes done
  · apply Nat.le_trans _ (show 2^32 ≤ AddressSpace.userAddressLimit by decide +kernel)
    exact Nat.le_of_lt (len.symm ▸ bound)
  · intro i hi
    exact covers ⟨i, len ▸ hi⟩
  · rw [len]
    exact cells

theorem hkdfExtractCall [m : Machine.Bindings]
    (primitive : Hkdf.Contracts.hkdf_sha256_extract_writes_prk_of_salt_and_ikm)
    {s t r pc sp} (v : EntryView s r) (suite salt ikm : ByteArray) (label : String)
    (p : Vector (BitVec 64) 4)
    (valid : ValidExtractCall hkdfSha256Extract r (if salt.isEmpty then none else some salt)
      (extractInputs p suite label ikm))
    (covers : v.Covers (outputRegion r hkdfSha256Extract))
    (stride : MachineRamUnitStrideDecodable m r) (cpu : SupportedIntegerMachineState m.processor r)
    (certificate : CallCertificate s t r v.watch pc sp) :
    bytesAt t (reg s .r9) (Hpke.labeledExtract suite salt label ikm) := by
  obtain ⟨_, f, run, _, _, _, _, _, read⟩ := primitive stride cpu valid
  obtain ⟨b, done⟩ := certificate.returned run
  rw [← extractModel p suite salt label ikm]
  simpa [RFC5869.extract, outputRegion, registerRegion, reg, v.registers] using
    outputBytes done valid.outputInMemory.1 covers read

theorem hkdfExpandCall [m : Machine.Bindings] (primitive : Hkdf.Contracts.ExpandFromPrk)
    {s t r pc sp} (v : EntryView s r) (suite prk info : ByteArray) (label : String) (n : Nat)
    (p : Vector (BitVec 64) 5) (prkSize : prk.size = 32) (nSize : n ∈ [12,16,32])
    (valid : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes r
      prk (expandInputs p suite label info n) n)
    (covers : v.Covers (expandOutputRegion r n))
    (stride : MachineRamUnitStrideDecodable m r) (cpu : SupportedIntegerMachineState m.processor r)
    (certificate : CallCertificate s t r v.watch pc sp) :
    ∃ bs, Hpke.labeledExpand suite prk label info n = some bs ∧ success t ∧ bytesAt t (reg s .r8) bs := by
  have upper : n ≤ 8160 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at nSize; omega
  have pos : 0 < n := by simp only [List.mem_cons, List.not_mem_nil, or_false] at nSize; omega
  let slices := expandInputs p suite label info n
  obtain ⟨bs, model⟩ : ∃ bs, Standards.RFC.HKDF.expand .sha256 prk (concatenation slices) n = some bs := by
    unfold Standards.RFC.HKDF.expand
    rw [if_neg (show ¬ n > 255 * Standards.RFC.HKDF.Hash.sha256.hashLen from Nat.not_lt_of_ge upper)]
    exact ⟨_, rfl⟩
  obtain ⟨_, f, run, _, _, _, _, result⟩ := primitive stride cpu valid
  obtain ⟨b, done⟩ := certificate.returned run
  have ok : RFC5869.expandFromPrk .sha256 prk (concatenation slices) n = .ok bs := by
    simp [RFC5869.expandFromPrk, prkSize, show Standards.RFC.HKDF.Hash.sha256.hashLen = 32 from rfl, model]
  rw [ok] at result
  refine ⟨bs, (expandModel p suite prk label info n).symm.trans model, (returned_success done).mpr result.1, ?_⟩
  simpa [expandOutputRegion, registerRegion, reg, v.registers] using
    outputBytes done (valid.outputInMemoryIfWritten (by omega) pos upper).1 covers result.2.2

end ProvableZdr.Gate.Proof.Crypto
