import ProvableZdr.Llama2c.RunState.Machine.Admit
import ProvableZdr.Llama2c.RunState.Machine.Native
import ProvableZdr.Llama2c.RunState.Machine.Machine

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng Musl.Stdio

/-- Instantiate the native proof at the physical state cut. Only the message
    path still needs the pipe writer's continuation. -/
theorem nativeEntry {l s} (site : Here carry l .state s)
    (session : Session) (messageCost : Nat) :
    SatisfiesCalls Img.image "malloc_run_state" (spec messageCost) ∧
    ∃ ds H, (Ladder.trace Spec.P l.initial ds).ending = .exhausted ∧ atPrefix l ds=s ∧ CutState l .state ds H ∧
      (MessagePath (callerAt l s H session) messageCost →
        (spec messageCost).pre (callerAt l s H session) (callAt s).args s.external) ∧
      let t := entryThread s
      let x := launchThread Img.image s l.tid (some t)
      Agrees Img.instrs.lifting x ∧ Running x l.tid t ∧ OnlyTask s l.tid := by
  obtain ⟨ds,H,consumed,rfl,cut⟩ := site.2.1
  have h := admits cut session site.1.1.current site.1.2.1
  exact ⟨linkedNative _,ds,H,consumed,rfl,cut,fun path => ⟨⟨rfl,rfl⟩,h.1,h.2,path⟩,machineEntry site⟩

end ProvableZdr.Llama2c.RunState.Machine
