import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillOffset
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Phase
import ProvableZdr.Gate.Proof.Pid1Prov.ForkSampledAttempt
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOrigin

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.Helpers
open CallSetup Census Census.Prov Census.F4011a0P09 CryptoBridge Receive Sub.Kept

/-- The high half of the signed multiplication used to divide by one billion. -/
private def replyHi (x : BitVec 64) : BitVec 64 :=
  (imulWideResult x (0x112e0be826d694b3 : BitVec 64)).2

/-- At the end of the measured clock calculation R12 contains the sampled time
plus the release offset, and RBP is the high half needed to split this word. -/
theorem replyRegisters_of_clockRows {start s} (rows : ClockRows start 37 s) :
    (s.regValue .r12).toInt = (memLoad start.external 0x447bb0 64).toInt * 1000000000 +
      (memLoad start.external 0x447bb8 64).toInt + (start.regValue .rbp).toInt * 1000000 ∧
    s.regValue .rbp = replyHi (s.regValue .r12) := by
  obtain ⟨s36,p36,r36⟩ := rows.last
  have lastReg (r : Syntax.Reg) : s.regValue r = s36.regValue r :=
    (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
      ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.rowKeeps)
      r36 (assigned := []) RegRows.R4011a0P09.reg40379c (by simp)
  obtain ⟨s23,p23,keep12⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
    ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.keptAlong) p36 23 (by decide) .r12
    ((privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
      ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.freeOf) (by decide +kernel))
  constructor
  · rw [lastReg .r12,keep12]; exact clockReplyDeadline_of_rows p23
  obtain ⟨s34,p34,bp⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
    ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.keptAlong) p36 34 (by decide) .rbp
    ((privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
      ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.freeOf) (by decide +kernel))
  obtain ⟨s33,p33,r33⟩ := p34.last
  obtain ⟨s32,p32,r32⟩ := p33.last
  obtain ⟨s31,p31,r31⟩ := p32.last
  obtain ⟨_,_,_,u33,_,_,_,m33,v33,_⟩ := ClockRow.effects r33 row403789 rfl (fun _ _ => rfl)
  obtain ⟨_,_,_,u32,_,_,_,m32,v32,_⟩ := ClockRow.effects r32 row403786 rfl (fun _ _ => rfl)
  obtain ⟨_,_,_,u31,_,_,_,m31,v31,_⟩ := ClockRow.effects r31 row403783 rfl (fun _ _ => rfl)
  have fromHi : u33.regValue .rbp = s33.regValue .rdx := m33.writes
  have mul : u32.regValue .rdx = (imulWideResult (s32.regValue .rax) (s32.regValue .rdi)).2 := m32.writes.2
  have input : u31.regValue .rax = s31.regValue .r12 := m31.writes
  obtain ⟨s17,p17,magic⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
    ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.keptAlong) p32 17 (by decide) .rdi
    ((privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
      ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.freeOf) (by decide +kernel))
  obtain ⟨s16,_,r16⟩ := p17.last
  obtain ⟨_,_,_,u16,_,_,_,m16,v16,_⟩ := ClockRow.effects r16 row40373b rfl (fun _ _ => rfl)
  have constant : u16.regValue .rdi = 0x112e0be826d694b3 := m16.writes
  obtain ⟨a23,earlier,input12⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
    ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.keptAlong) p31 23 (by decide) .r12
    ((privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
      ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.freeOf) (by decide +kernel))
  have same : a23.regValue .r12 = s23.regValue .r12 := BitVec.eq_of_toInt_eq
    ((clockReplyDeadline_of_rows earlier).trans (clockReplyDeadline_of_rows p23).symm)
  rw [lastReg .rbp,bp,register_view v33,fromHi,register_view v32,mul,register_view v31,input,
    magic,register_view v16,constant,input12,same,lastReg .r12,keep12]
  rfl

end ProvableZdr.Gate.Proof.Sub.SealSite
