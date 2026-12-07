import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkReplies

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.KfFields

theorem sinkReaderHeld : Src.SinkReaderHeldSrc := by
  intro h s w d u es v i q tid sink inv src step next actor active record child pipe out alive
  have old := Src.sinkPresentBeforeTurn inv src next active record pipe out alive
  obtain ⟨k,f,_,⟨p,birth,_⟩,pos,_,_,_,_,_,_,window⟩ :=
    Sub.ChildAssembly.aliveWindowWithBirth src next active record out alive
  have bound := (List.getElem?_eq_some_iff.mp pos).1
  simp at bound
  have lt : k < h.length := by
    apply Classical.byContradiction
    intro bad
    have eq : k = h.length := by omega
    have free := birth.1
    simp [eq,out] at free
  have other : tid ≠ pid1 := by
    have big := birth.2.1
    rintro rfl
    change 1 < 1 at big
    omega
  have last : (h ++ [Edge.mk s d u es])[h.length]? = some ⟨s,d,u,es⟩ := by simp
  obtain ⟨t,found⟩ := (window lt last).2.1
  cases d with
  | reply answers =>
    exact Src.sinkAfterParentReply inv src out found actor step old
      (Src.pid1ReadsAfterTurn inv src step next actor active record child pipe out alive)
  | resume who answers =>
    obtain rfl : who = pid1 := Option.some.inj actor
    obtain ⟨_,_,task,entry,wait,_,_,row,blocked,_⟩ := (KernelFrame.resume src.machine step).trace
    have same : u.external.pipes = s.external.pipes := by
      rcases Sub.ChildReadEnds.ForkSlot.pid1ChildWaits inv src other found row blocked with
        ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩
      all_goals exact (Quiet.Retry.keptDescriptions step src.machine.pid1.noKvm
        (.inl (by simp only [Quiet.edgeFootprint,row,Option.bind_some,Task.heldWait,blocked]; rfl))).1
    simpa only [KernelData.pipe?,same] using old
  | run inputs => simpa only [KernelData.pipe?,SinkRun.run_pipes src.machine step] using old
  | schedule who => simpa only [KernelData.pipe?,SinkRun.schedule_pipes src.machine step] using old
  | network | trigger | externalPipeEnd | reapExternal => cases actor

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
