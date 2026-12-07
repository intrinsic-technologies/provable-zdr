import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.IoSocket
import ProvableZdr.Gate.Contracts.Reply.RegularWrite

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open IoFrames

private theorem method {c last : Context} {tid table} (d : Files.DescriptorContext c.kernel table)
    (space : AddressSpace) (buf count : BitVec 64) (access : Files.WriteBuffer d buf.toNat count.toNat)
    (plain : Transfers.TransferTarget d.openFile.target) (ready : Files.DeliveryReady c.kernel)
    (usable : usableFiles c.kernel) (vs : OnlyVsockSockets c.kernel) (sel : c.kernel.current = some tid)
    (idle : last.kernel.current = none) (ran : (Files.FileOperations.write d space buf count access).run c = .ok (.exits,last)) :
    Staged c.kernel last.kernel := by
  unfold Files.FileOperations.write at ran
  split at ran
  all_goals first
    | (obtain ⟨v,bad⟩ := Contracts.Reply.regular_write_returns _ _ _ _ ran; cases bad)
    | exact pipe _ _ _ _ _ ready usable ran
    | exact socket _ vs d.openFilePresent (by assumption) ready sel idle ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | contradiction
    | skip
  split at ran
  · obtain ⟨v,m,called,bad⟩ := run_bind_ok ran
    cases bad
  · contradiction

theorem write_body {c last : Context} {tid} (a : Files.Write.Arguments)
    (targets : Transfers.CallerTargets c.kernel) (ready : Files.DeliveryReady c.kernel)
    (usable : usableFiles c.kernel) (vs : OnlyVsockSockets c.kernel) (sel : c.kernel.current = some tid)
    (idle : last.kernel.current = none) (ran : (Files.Write.execute a).run c = .ok (.exits,last)) :
    Staged c.kernel last.kernel := by
  unfold Files.Write.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table,c1,ft,t1⟩ := run_bind_ok tail
  obtain ⟨rfl,tab⟩ := Transfers.run_getFileTable ft
  obtain ⟨space,c2,sp,t2⟩ := run_bind_ok t1
  obtain ⟨d,c3,fd,t3⟩ := run_bind_ok t2
  have kernel := (Walk.Reads.descriptor _ _ _ fd).trans (Walk.Reads.space sp)
  cases d with
  | none => cases t3
  | some d =>
    dsimp only at t3
    have plain := targets table d.descriptor d.entry d.openFile tab d.descriptorPresent d.openFilePresent
    obtain ⟨choice,c4,checked,t4⟩ := run_bind_ok t3
    have same := (Transfers.checkedWrite _ _ _ _ checked).trans kernel
    cases choice with
    | error e => cases t4
    | ok access =>
      change (Files.FileOperations.write d space a.buffer a.count access).run c4 = .ok (.exits,last) at t4
      cases c4 with
      | mk k ans events failed cpu =>
        dsimp only at same
        subst k
        exact method (c := ⟨c1.kernel,ans,events,failed,cpu⟩) d space a.buffer a.count access plain ready usable vs sel idle t4

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
