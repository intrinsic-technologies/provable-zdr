import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ArgumentLiterals
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.FileRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Registers
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Saved

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack CallSetup KernelFrame

/-- Rows of the address space used by the recorded child. After collection
there is no task from which to read the bytes. -/
structure WalkStorage (s : KernelState) (tid : Tid) : Prop where
  memory : ForkMemory s tid
  isolated : PrivateMappings s tid
  regions : ChildRegions s tid
  bytes : ∀ t, s.external.task? tid = some t → ChildBytes s tid
  literals : ∀ t, s.external.task? tid = some t → ArgumentLiterals s tid

namespace WalkStorage

theorem born {pre f tid p w} (inv : Invariant installed pre f.before w) (src : SourceFacts pre f.before)
    (birth : Birth pre f tid p) (step : Engine.step P f.before f.decision = .next f.after f.events)
    (bytes : ChildBytes f.after tid) : WalkStorage f.after tid := by
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,_,_,_⟩ := birth.2.2.2.1
  rcases fork_observation_origin seen rfl rfl with ⟨a,decision,_⟩ | ⟨_,t,en,wait,_,found,blocked,_⟩
  · rcases f with ⟨s,d,u,es⟩
    change d = .reply a at decision
    subst d
    have valid := (src.extra.prefixData src.machine).bssValid
    exact ⟨forkMemory_of_reply inv src.machine valid step seen birth.2.1,
      private_at_fork inv src.machine valid step seen birth.2.1,
      regions_at_fork inv src.machine valid step seen birth.2.1,fun _ _ => bytes,
      fun _ _ => ArgumentLiterals.fork inv src step seen birth.2.1⟩
  · obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at blocked
    contradiction

theorem fileFrame {s u : KernelState} {tid} (old : WalkStorage s tid) (alloc : PageAlloc s.external)
    (other : tid ≠ pid1) (f : ParentFileMemory s.external u.external) : WalkStorage u tid := by
  refine ⟨f.fork_memory alloc other old.regions old.isolated old.memory,
    f.still_private alloc other old.memory old.regions old.isolated,f.still_regions alloc other old.memory old.regions,?_,?_⟩
  all_goals
    intro t found
    obtain ⟨v,was,_⟩ := (f.pages alloc).tasks _ _ found
  · exact (old.bytes v was).of_reads (fun a _ i => f.task_read alloc other old.memory old.regions old.isolated found (a+i.val))
  · exact (old.literals v was).of_reads (fun _ => f.task_read alloc other old.memory old.regions old.isolated found _)

theorem schedule {s u : KernelState} {tid pick es} (old : WalkStorage s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (step : Engine.step P s (.schedule pick) = .next u es) : WalkStorage u tid := by
  have f := KernelFrame.schedule mi step
  have spaces := congrArg KernelData.spaces f.stored.fields
  have backing := congrArg KernelData.backing f.stored.fields
  exact fileFrame old mi.peerPages.2 other (.of_parent (.of_same f.pages ⟨spaces,backing⟩))

theorem network {s u : KernelState} {tid id event es} (old : WalkStorage s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (step : Engine.step P s (.network id event) = .next u es) : WalkStorage u tid := by
  obtain ⟨tasks,spaces,backing,_⟩ := network_child_tables step
  have fs := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.fileSystem)
    (EngineProjection.network_view step)
  exact fileFrame old mi.peerPages.2 other (.of_parent (.of_tables
    (fun _ v row => ⟨v,by simpa only [KernelData.task?,tasks] using row,rfl⟩) spaces fs backing))

end WalkStorage
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
