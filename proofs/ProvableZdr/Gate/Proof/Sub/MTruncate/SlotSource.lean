import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotAnchors
import ProvableZdr.Gate.Proof.Sub.MTruncate.Routed
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryEdges
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryDevices
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryTransfer
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryExec
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryGroupExit
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryKill
import ProvableZdr.Gate.Proof.Pid1Prov.IssueComplete

/-! # The live child's slot from the carried source record

The child-slot step supplies preservation at instructions and kernel edges
outside the measured writers. The source archive supplies the boot and fork
anchors, wait history and machine facts needed by the slot induction.
-/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser CallSetup Extra.KernelStop

private theorem slotWaitHandlers : Extra.KernelStop.Wait4Handler.All := by
  intro h s w tid a r inv mi sig call ran
  let n := (Engine.syscallNumber call.entry.context).toNat
  have sites : ∀ n ∈ childReplyNumbers,
      n ∈ [2,8,34,117,119,158,218] ∨ n ∈ [9,10,11,12,16,228,302,318] ∨ n ∈ [3,33] ∨
      n ∈ [41,42,57,61,230,293] ∨ n ∈ [0,1,19,20] ∨ n = 59 ∨ n = 62 ∨ n = 231 := by decide
  rcases sites n (KernelFrame.pending_census mi call) with admin | vm | fd | devices | io | exec | kill | exiting
  · exact Wait4Handler.admin mi call admin ran
  · exact Wait4Handler.memory mi call vm ran
  · exact Wait4Handler.descriptors mi call fd ran
  · exact Wait4Handler.devices mi call devices ran
  · exact Wait4Handler.TransferRows.transfer mi call io ran
  · exact Wait4Handler.ExecImage.dispatch mi call (BitVec.eq_of_toNat_eq exec) ran
  · exact Wait4Handler.SignalKill.dispatch inv mi call (BitVec.eq_of_toNat_eq kill) ran
  · exact Wait4Handler.GroupExit.dispatch mi sig call (BitVec.eq_of_toNat_eq exiting) ran

theorem noStaleWait_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : Extra.KernelStop.NoStaleWait s.external :=
  (Extra.KernelStop.wait4_history_of_handlers slotWaitHandlers inv src).2

theorem slot_of_source (slot : ChildSlotStep SourceFacts) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) : G h s := by
  have hist := hist_of inv src.machine src.extra.transfers (Pid1Prov.sourceFrameArchive src)
    src (fun split => Sub.Kept.src_prefix src split)
  apply slot_inv_src (Src := SourceFacts) _ h.length (Nat.le_refl _) hist
  refine ⟨slot, fun i r _ => bootSlotClear_at i r,
    fun i r past sel pc _ => forkArmed_at slot i r past sel pc, ?_, ?_, pendingCurrent⟩
  · intro h w e c n tid i r step call who nr arg flags big small got ok
    exact wait_exact_result_at i r.machine r.extra.stop
      (noStaleWait_of_source i r)
      step call who nr arg flags big small got ok
  · intro h s w i r d u es task entry wait step found phase _ other
    exact Extra.KernelStop.wait4_blocked_kept_of_handlers slotWaitHandlers
      i r step found phase other

/-- The load at `0x40040e` sees the live child's PID in the eight-byte slot. -/
theorem mem40040e_of_source (slot : ChildSlotStep SourceFacts) {h s w tid}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (live : Live h tid)
    (sel : Control.selected s) (pc : s.RIP = 0x40040e) : Mem s tid := by
  have ctx := (slot_of_source slot inv src).ctx tid live _ (Control.activeContext sel.1 sel.2)
  have rip : (LinuxUser.Machine.ThreadContext.capture s).RIP.toNat = 0x40040e := by
    change s.RIP.toNat = 0x40040e
    rw [pc]
    rfl
  exact ctx.mem (by rw [rip]; decide) (by rw [rip]; decide) (by rw [rip]; decide)

end ProvableZdr.Gate.Proof.Sub.MTruncate
