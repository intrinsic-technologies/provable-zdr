import ProvableZdr.Gate.Proof.Sub.ParkedPid1.DescriptorFrame
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSites
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Effects

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs Sub.Pid1OpenSites

/-- PID 1 loads the first pipe's writer at 0x403360. The formatting state names
the same descriptor in the saved word and in the live descriptor table. -/
theorem stdinPipeLoad : StdinPipeLoad := by
  intro h s w i u es inv on pc step
  have src := inv.sourceFacts
  have st := Pid1Prov.format2_at_stdin_load (Pid1Prov.prepInv_of_source inv src) on pc
  obtain ⟨id, fd, _, pipe⟩ := st.p3
  have load := (Census.F4011a0P08.row403360.step inv.endpoint.refined.machine on pc step).1.writes
  change u.regValue .rbp = (memLoad s.external
    (s.regValue .rbx + (0x3044 : BitVec 32).signExtend 64) 32).signExtend 64 at load
  have addr : s.regValue .rbx + (0x3044 : BitVec 32).signExtend 64 = 0x451084 := by rw [st.rbx]; decide
  rw [addr, pipe.toClose.memLoad32 on, (Launch.fd0_signExtend64 pipe.fd0Lt).1] at load
  have arg : ((u.regValue .rbp).setWidth 32).toNat = fd := by
    have small := pipe.fd0Lt
    rw [load]
    simp [Nat.mod_eq_of_lt (show fd < 2^32 by omega)]
  rw [arg]
  obtain ⟨file, found, target, _⟩ := pipe.wrExist
  have agrees := Pid1FdSources.agreesAt descriptorFrame inv src
  cases slot : pid1FdLedger h fd with
  | none =>
    have empty := Pid1FdSources.descriptor_none_of_free (agrees.free fd slot)
    rw [found] at empty
    contradiction
  | some g =>
    obtain ⟨actual, look, _, kept⟩ := agrees.held fd g slot
    cases Option.some.inj (found.symm.trans look)
    refine ⟨g, id, rfl, ?_⟩
    rw [target] at kept
    rcases kept with same | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, _, bad, _⟩
    · exact same.symm
    all_goals cases bad

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
