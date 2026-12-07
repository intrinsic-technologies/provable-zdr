import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineClockRows
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineClockSample
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SampleKeep

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Helpers X86Proofs CryptoBridge
open CallSetup Census Census.Prov Sub.Kept

/-- The active attempt carries the exact clock reading used in the release registers. -/
def SampledReply (h : List Edge) (due : Nat) : Prop :=
  ∃ i time, ExecIsolation.SampleKeep.Sampled i time (monAt installed h) ∧ due = time + 500200000000

theorem sampledReply_at_branch (spill : SlotCalls.OutputSpill) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40379f) :
    ∃ due, SampledReply h due ∧ due < 2^63 ∧ s.regValue .r12 = BitVec.ofNat 64 due ∧
      s.regValue .rbp = (imulWideResult (s.regValue .r12) (0x112e0be826d694b3 : BitVec 64)).2 := by
  obtain ⟨_,start,origin,rows⟩ := Pid1OpenSites.NoChild.clockRows_at_prepBranch inv src.extra.transfers
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  obtain ⟨pre,e,tail,split,rfl,on,ip,quiet⟩ := origin
  obtain ⟨_,prior⟩ := inv_split inv split
  obtain ⟨_,p8⟩ := rows.prefix 8 (by decide)
  obtain ⟨sign,secs,nanos⟩ := clockRanges_of_rows p8
  let sec := memLoad e.before.external 0x447bb0 64
  let ns := memLoad e.before.external 0x447bb8 64
  let time := sec.toNat * 1000000000 + ns.toNat
  obtain ⟨⟨i,q,active,record,sample⟩,offset⟩ := sampledClockAtContinuation spill prior
    (Pid1OpenSites.NoChild.sourceFacts_at src split) on ip sign (Pid1Prov.timespec_of_clock_words prior on secs nanos)
  obtain ⟨_,arr,act⟩ := Pid1Prov.quietMonitor (split ▸ inv.endpoint.monitor) quiet
  obtain ⟨word,hi⟩ := replyRegisters_of_clockRows rows
  have pos (x : BitVec 64) (lt : x.toNat < 2^63) : x.toInt = (x.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_msb (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega))
  change (s.regValue .r12).toInt = sec.toInt*1000000000 + ns.toInt + _ at word
  rw [pos sec secs,pos ns (by change ns.toNat < 1000000000 at nanos; omega),offset] at word
  change (s.regValue .r12).toInt = (sec.toNat : Int)*1000000000 + ns.toNat + 500200*1000000 at word
  have value : (s.regValue .r12).toInt = ((time + 500200000000 : Nat) : Int) := by
    dsimp [time]; push_cast; omega
  obtain ⟨eq,bound⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
    ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespecProof.ofNat_of_toInt) value
  refine ⟨time+500200000000,⟨i,time,?_,rfl⟩,bound,eq,hi⟩
  rw [split]
  exact ⟨act.trans active,q,arr ▸ record,sample⟩

end ProvableZdr.Gate.Proof.Sub.SealSite
