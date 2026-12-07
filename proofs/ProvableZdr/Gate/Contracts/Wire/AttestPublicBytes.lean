import ProvableZdr.Gate.Contracts.Wire.AttestPublicResult
import ProvableZdr.Gate.Contracts.CallSetup.RegisterPath
import ProvableZdr.Gate.Proof.Crypto.Memory

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser

/-- A complete read of PID 1's memory supplies each individual source byte,
also when the Linux task is parked. -/
theorem gateByte_of_bytesAt {s addr data} (read : bytesAt s addr data) (j : Fin data.size) :
    Control.gateByte s (addr + j.val) = some data[j.val] := by
  unfold bytesAt memory at read
  cases ht : s.external.task? pid1 with
  | none => simp [ht] at read
  | some task =>
    cases hv : s.external.space? task.space with
    | none => simp [ht,hv] at read
    | some space =>
      simp only [ht,hv,bind,Option.bind] at read
      generalize eq : space.readPrefix s.external.backing .read addr data.size = pref at read
      have full : pref.bytes.length = data.size := by
        by_cases h : pref.bytes.length = data.size
        · exact h
        · simp [h,guard,failure,Alternative.failure] at read
      have value : octets pref.bytes = data := by simpa [full,guard,pure,bind,Option.bind] using read
      have ls := congrArg (fun b : ByteArray => b.data.toList) value
      have xs : (space.readPrefix s.external.backing .read addr data.data.toList.length).bytes =
          data.data.toList := by simpa [eq,octets] using ls
      have ⟨user,byte⟩ := (Crypto.readPrefix_bytes _ _).mp xs ⟨j,by simp⟩
      simpa [Control.gateByte,ht,hv,user,ByteArray.getElem_eq_getElem_data] using byte

end ProvableZdr.Gate.Contracts.Wire
