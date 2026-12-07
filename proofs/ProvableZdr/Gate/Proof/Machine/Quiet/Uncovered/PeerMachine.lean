import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.PeerControl
import ProvableZdr.Gate.Proof.Machine.Quiet.RestReturnPages
import ProvableZdr.Gate.Proof.Machine.Quiet.RestReplyPages

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Keeping the parent's address space across a peer reply suffices for its image layout.
Its measured read-only bytes persist even when the reply changes the child's backing pages. -/
theorem peer_reply_machine {h s w u es answers} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (target : MachineInv u) (off : s.external.current ≠ some pid1)
    (step : Engine.step P s (.reply answers) = .next u es) (cut : CutArrival h s (.reply answers) u es w) :
    Control.MachineControl (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have pages := peer_reply_memory inv src off step
  have space := pages.space
  let old := inv.endpoint.refined.machine
  let mi := src.machine
  have valid := (InvariantExtra.prefixRest_step inv src target step).1.bssValid
  have frame := BssStep.reply_peer (src.extra.prefixData mi) (ready_of_mi mi) src.extra.noKvmDevice
    (callerTargets_of_mi mi) off (fun _ call _ _ => nrIn_of_mi mi call)
    (fun _ call _ _ hn => vsock_of_mi mi call hn) (fun _ call _ _ hn => ioctlSite_of_mi mi call hn)
    (peerGroup_of_mi mi) (execveShape_of_mi mi) step mi.peerPages.2
  have layout : Control.ImageLayout (h ++ [⟨s,.reply answers,u,es⟩]) u := by
    obtain ⟨arg,cfg,choice,sp,boot,found,bound,segments⟩ := old.images.source
    have atU := space.trans found
    refine ⟨valid.pid1Space,arg,cfg,choice,sp,?_,atU,Nat.le_trans bound frame.cursor,?_⟩
    · cases h <;> exact boot
    intro segment member j inside
    obtain ⟨mapped, original⟩ := segments segment member j inside
    refine ⟨mapped, fun ro file => ?_⟩
    have read := ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.PeerBytes
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.reads_at) sp (segment.vaddr+j)
      (pages.bytes sp found (segment.vaddr+j))).2
    exact read.trans (original ro file)
  obtain ⟨backing,disjoint⟩ := return_pages inv src target step
  have after := (peer_reply_parent inv src off step).1
  exact Successor.machine_of_layout layout (peer_reply_scrub inv src off step cut)
    (peer_reply_dispatcher inv src off step cut)
    ⟨fun sp vm => old.privateWrites.anonymous sp (space.symm.trans vm),
      fun sp vm a m pb mapped _ back => disjoint sp vm a m pb mapped back⟩
    backing (fun sel => (after sel.1).elim) (fun sel => (after sel.1).elim)

end ProvableZdr.Gate.Proof.QuietRest.Uncovered
