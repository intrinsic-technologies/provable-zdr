import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineSampledRegisters
import ProvableZdr.Gate.Proof.Sub.SealSite.Deadline
import ProvableZdr.Gate.Proof.Sub.SealSite.Header

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CryptoBridge
open CallSetup Census Census.Prov Sub.Kept

/-- Presence of the observed word gives both the PID-1 task and its mapping. -/
private theorem wordBytes {s : KernelState} {a : Nat} {v : BitVec 64} (bytes : WordAt s a v.toNat) :
    bytesAt s a (littleBytes 8 v.toNat) := by
  have first := bytes.2.2 0 (by decide)
  cases pid : s.external.task? pid1 with
  | none => simp [Control.gateByte,pid] at first
  | some task =>
    cases mapped : s.external.space? task.space with
    | none => simp [Control.gateByte,pid,mapped] at first
    | some sp =>
      rw [(privconst% ProvableZdr.Gate.Proof.Sub.SealSite.Header ProvableZdr.Gate.Proof.Sub.SealSite.counter_encoding) v]
      apply Receive.bytesAt_of_observed_bytes pid mapped
      intro i
      have small : i.val < 8 := by simpa [octets] using i.isLt
      change Control.gateByte s (a+i.val) = some (((List.range 8).map (storedByte v))[i.val]'(by simpa only [List.length_map,List.length_range] using small))
      simp only [List.getElem_map,List.getElem_range]
      simpa [storedByte] using bytes.2.2 i.val small

theorem timespec_of_words {s : KernelState} {n : Nat} (bound : n < 2^63)
    (sec : WordAt s 0x4510b0 (BitVec.ofNat 64 (n / 1000000000)).toNat)
    (ns : WordAt s 0x4510b8 (BitVec.ofNat 64 (n % 1000000000)).toNat) :
    timespec s 0x4510b0 = some n := by
  have sbytes := wordBytes (v := BitVec.ofNat 64 (n/1000000000)) sec
  have nbytes := wordBytes (v := BitVec.ofNat 64 (n%1000000000)) ns
  have seconds : (BitVec.ofNat 64 (n/1000000000)).toNat = n/1000000000 := Nat.mod_eq_of_lt (by omega)
  have nanos : (BitVec.ofNat 64 (n%1000000000)).toNat = n%1000000000 := Nat.mod_eq_of_lt (by omega)
  have combined := Receive.bytesAt_append sbytes (by rw [Crypto.littleBytes_size]; exact nbytes)
  have val := (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
    ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.timespec_of_bytes) 0x4510b0 _ _ combined
    (by rw [seconds]; omega) (by rw [nanos]; omega)
  rw [seconds,nanos] at val
  simpa only [Nat.div_add_mod'] using val

theorem sampledReply_eq_waiting {h s w keys idx due f value} (inv : Invariant installed h s w)
    (phase : (monAt installed h).session.phase = .waitingToReply keys idx due f) (sample : SampledReply h value) :
    value = due := by
  obtain ⟨j,q,time,killAt,active,record,clock,deadlines⟩ := waiting_deadline inv.endpoint.monitor phase
  obtain ⟨idx',time',⟨active',q',record',clock'⟩,rfl⟩ := sample
  obtain rfl := Option.some.inj (active.symm.trans active')
  obtain rfl := Option.some.inj (record.symm.trans record')
  obtain rfl := Option.some.inj (clock.symm.trans clock')
  change requestDeadlines time (monAt installed h).session.lifetimeMs = some (killAt,due) at deadlines
  rw [Launch.monAt_lifetimeMs] at deadlines
  simp only [requestDeadlines,guard] at deadlines
  split at deadlines
  · exact (Prod.mk.inj (Option.some.inj deadlines)).2
  · change (none : Option (Nat × Nat)) = some (killAt,due) at deadlines
    cases deadlines

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
