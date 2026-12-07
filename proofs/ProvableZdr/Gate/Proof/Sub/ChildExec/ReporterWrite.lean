import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterSaved
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerByte
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPending

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

/-- A live gate child's saved write names this incarnation's status fd. The
handler sees one byte, whether the entry is pending or parked in a pipe wait. -/
theorem reporterWrite {h s w pre f tail tid p ph} {entry : SyscallEntry}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail ph s) (measured : ChildWrapperEntry entry)
    (number : (Engine.syscallNumber entry.context).toNat = 1)
    (res : taskResume? s tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩) :
    ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = p.statusFd ∧
    (Engine.syscallArguments entry.context).arg3 = 1 ∧
    descriptorFile? s tid p.statusFd = some (Llama2c.pipeFile p.status 1) := by
  obtain ⟨pc,rip,row⟩ := measured.row
  have only : ∀ x ∈ Coverage.syscallRows, x.2 = 1 → x.1 = 0x40016e := by decide +kernel
  have ip : pc = 0x40016e := BitVec.toNat_inj.mp (only _ row number)
  have ret : entry.returnPoint.rip.toNat = 0x400170 := by rw [rip,ip]; rfl
  have held := walk.last
  cases ph with
  | setup j =>
    rcases setup_pending_site held res rfl with dup | ⟨wrap,mem,atPc,_⟩
    · simp [ret] at dup
    · have otherSite : ∀ w ∈ postWrappers, w.sys + 2 ≠ 0x400170 := by decide +kernel
      exact (otherSite _ mem (atPc.symm.trans ret)).elim
  | reporter j =>
    have saved := reporterSaved inv src other gate cut birth live walk res
    have wr := reporter_write_operands saved.reporterFd saved.markerArgs saved.markerByte res
      (by change entry.returnPoint.rip.toNat ∈ _; rw [ret]; decide +kernel)
    obtain ⟨⟨_,prior⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
    have small := (birth.statusFd_bounds prior origin.machine (CallSetup.last_segment (cut ▸ inv.reached)).1).2
    have fd : (entry.context.get .rdi).toNat = p.statusFd := wr.1
    refine ⟨?_,wr.2.2.1,(held.2.1 _ res).2.2.2.2.2.1⟩
    change ((entry.context.get .rdi).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,fd,Nat.mod_eq_of_lt (by omega)]
  | engine => exact (gate held.2).elim
  | engineExit | loaderDeath | killed | reporterExit => cases held.2.symm.trans res
  | retired => simp [taskResume?,held.2] at res

end ProvableZdr.Gate.Proof.Sub.ChildExec
