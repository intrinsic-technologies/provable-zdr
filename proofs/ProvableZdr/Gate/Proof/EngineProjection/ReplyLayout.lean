import ProvableZdr.Gate.Proof.EngineProjection.ReplyParent
import ProvableZdr.Gate.Proof.EngineProjection.ReplyMappingSteps
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationClosed

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra.EngineReplay

theorem replyImages {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es)
    (target : MachineInv u) (maps : ParentImageMappings s u) :
    Control.ImageLayout (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨arg,cfg,choice,sp,boot,found,bound,segments⟩ := layout.source
  have valid := (InvariantExtra.prefixRest_step inv src target step).1.bssValid
  obtain ⟨next,_,_,nextFound,_⟩ := valid.bssMapping 0x408000 (by decide)
  refine ⟨valid.pid1Space,arg,cfg,choice,next,(Sub.PhaseWindows.first_state h _).trans boot,nextFound,
    Nat.le_trans bound (parentBssReply inv src turn step).cursor,?_⟩
  intro segment member offset inside
  obtain ⟨mapped,original⟩ := segments segment member offset inside
  have same := maps.image segment member offset inside
  simp only [found,nextFound,Option.bind_some] at same
  refine ⟨same.trans mapped,?_⟩
  intro ro file
  obtain ⟨old,_,_,oldFound,_,_,_,_,bytes⟩ := layout.segment member inside
  cases Option.some.inj (oldFound.symm.trans found)
  have was := bytes ro file
  have bounds : ∀ seg ∈ Qemu.image.loads, seg.vaddr + seg.memsz ≤ AddressSpace.userAddressLimit := by decide
  have hi := bounds segment member
  have userAddr : AddressSpace.isUserAddress (segment.vaddr+offset) = true := by
    simp only [AddressSpace.isUserAddress,decide_eq_true_eq]
    omega
  obtain ⟨t,atS,_⟩ := src.machine.pid1.pid1Process.task
  obtain ⟨t',atU,_⟩ := target.pid1.pid1Process.task
  have read : Control.gateByte s (segment.vaddr+offset) = some (Qemu.image.byte (segment.offset+offset)) := by
    simpa [Control.gateByte,atS,layout.taskSpace t atS,oldFound,userAddr] using was
  have newRead := replyReadable inv src turn step read
  simp [Control.gateByte,atU,valid.pid1Space t' atU,nextFound,userAddr] at newRead
  exact newRead.trans (was.symm.trans (original ro file))

theorem replyMachine {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (step : Engine.step P s (.reply answers) = .next u es)
    (edge : EdgeFacts installed ⟨s,.reply answers,u,es⟩) (target : MachineInv u)
    (mon : monAt installed (h ++ [⟨s,.reply answers,u,es⟩]) =
      {monAt installed h with pos := (monAt installed h).pos+1}) (maps : ParentImageMappings s u) :
    Control.MachineControl (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have valid := (InvariantExtra.prefixRest_step inv src target step).1.bssValid
  have isolated := Sub.PhaseWindows.parentIsolation_step inv src src.extra.parentIsolation step
  have off := replyParentOff inv src turn step
  exact Successor.machine_of_layout (replyImages inv src turn step target maps)
    (replyScrub inv src turn step edge mon) (replyDispatcher inv src turn step)
    ⟨maps.anonymous,fun sp lookup a m p mapped _ back => (isolated sp lookup a m p mapped back).2.2⟩
    (fun sp lookup => ⟨valid.allocated sp lookup,valid.unique sp lookup⟩)
    (fun sel => (off sel.1).elim) (fun sel => (off sel.1).elim)

end ProvableZdr.Gate.Proof.EngineProjectionCases
