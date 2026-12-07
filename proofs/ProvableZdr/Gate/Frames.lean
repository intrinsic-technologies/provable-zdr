import ProvableZdr.Gate.Wire
import ProvableZdr.Gate.PhaseTable

namespace ProvableZdr.Gate
open ProvableZdr.Spec ProvableZdr.Spec.Gate

theorem encoded_fields (f : Frame) (hsize : f.body.size < 2^32) :
    f.encode.extract 0 3 = "ZG1".toUTF8 ∧ f.encode[3]! = f.kind ∧
    Hpke.fromBE (f.encode.extract 4 8) = f.body.size ∧
    f.encode.extract 8 (8+f.body.size) = f.body := by
  let magic := "ZG1".toUTF8
  let tagged := magic.push f.kind
  let length := Hpke.be 4 f.body.size
  have ms : magic.size = 3 := rfl
  have ps : tagged.size = 4 := by simp [tagged, ms]
  have ls : length.size = 4 := by
    simp only [length, Standards.SECG.ECC.Encoding.natToOctets, ByteArray.size, Array.size_map, Array.size_range]
  have hs : (tagged ++ length).size = 8 := by simp [ps, ls]
  change ((tagged ++ length) ++ f.body).extract 0 3 = magic ∧
    ((tagged ++ length) ++ f.body)[3]! = f.kind ∧
    Hpke.fromBE (((tagged ++ length) ++ f.body).extract 4 8) = f.body.size ∧ _
  refine ⟨?_, ?_, ?_, ByteArray.extract_append_eq_right hs.symm (by rw [hs])⟩
  · simp only [ByteArray.extract_append, hs, ps]
    have h : tagged.extract 0 3 = magic := by
      change (magic.push f.kind).extract 0 magic.size = magic
      ext1
      simp
    simp [h]
  · have h1 : 3 < ((tagged ++ length) ++ f.body).size := by rw [ByteArray.size_append, hs]; omega
    have h2 : 3 < (tagged ++ length).size := by omega
    rw [getElem!_pos ((tagged ++ length) ++ f.body) (3 : Nat) h1, ByteArray.getElem_append_left h2,
      ByteArray.getElem_append_left (by omega : 3 < tagged.size)]
    change (magic.push f.kind)[magic.size] = _
    exact Array.getElem_push_eq (xs := magic.data) (x := f.kind)
  · rw [← hs, ByteArray.extract_append_size_left, hs]
    rw [ByteArray.extract_append_eq_right ps.symm (by omega)]
    exact read_header_length _ hsize

end ProvableZdr.Gate
