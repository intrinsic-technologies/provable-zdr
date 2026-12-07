import ProvableZdr.Gate.Proof.Crypto.Operation
import ProvableZdr.Gate.Proof.Crypto.Word

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Prelude Crypto

/-- All twenty records use the architectural continuation of a five-byte direct CALL. -/
theorem return_pc {im e ret} (call : CryptoCall im e ret) :
    ret = e.before.RIP.toNat + 5 ∧ 0x400000 ≤ ret ∧ ret < 0x407000 := by
  have table : ∀ row ∈ ReleasePC.cryptoCalls,
      row.2.2 = row.1 + 5 ∧ 0x400000 ≤ row.2.2 ∧ row.2.2 < 0x407000 := by decide +kernel
  exact table _ call.call

theorem return_word {im e ret} (call : CryptoCall im e ret) :
    wordAt e.after (reg e.after .rsp) ret := by
  unfold wordAt bytesAt
  rw [littleBytes_size]
  exact call.saved

/-- The saved return word supplies eight readable process bytes without a return-path hypothesis. -/
theorem return_bytes {im e ret} (call : CryptoCall im e ret) {task space}
    (pid : e.after.external.task? pid1 = some task)
    (vm : e.after.external.space? task.space = some space) :
    ∀ i : Fin 8, (space.readByte? e.after.external.backing .read
      (reg e.after .rsp + i.val)).isSome := by
  let bs := (littleBytes 8 ret).data.toList
  have len : bs.length = 8 := by simpa [bs] using littleBytes_size ret
  have full := call.saved
  simp only [memory, pid, vm, bind, Option.bind] at full
  let read := (space.readPrefix e.after.external.backing .read (reg e.after .rsp) 8).bytes
  change (do guard (read.length == 8); pure (octets read)) = some (littleBytes 8 ret) at full
  have eq : octets read = littleBytes 8 ret := by
    by_cases ok : read.length = 8
    · simpa [ok, guard] using full
    · simp [ok, guard, failure] at full
  have bytes : read = bs := by
    simpa [bs, octets] using congrArg (fun b : ByteArray => b.data.toList) eq
  have raw : (space.readPrefix e.after.external.backing .read (reg e.after .rsp) bs.length).bytes = bs :=
    len ▸ bytes
  intro i
  obtain ⟨_, valid⟩ := (readPrefix_bytes bs _).mp raw ⟨i.val, by rw [len]; exact i.isLt⟩
  rw [valid]
  rfl

end ProvableZdr.Gate.Proof.CallSetup
