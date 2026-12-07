import ProvableZdr.Gate.Proof.Machine.Carried
import LinuxUserProofs.Process.KernelAccessPair

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs
open LinuxUserProofs.EngineProjection Extra.EngineReplay

/-- File mappings in this address space have a physical page, including the
partly filled final page of a regular file. -/
def Backed (space : AddressSpace) : Prop :=
  ∀ v m, space.mapping? v = some m → m.pastEnd = false

/-- State the solo invariant on the task's space so it survives descheduling. -/
def TaskBacked (s : KernelState) (tid : Tid) : Prop :=
  ∀ t sp, s.external.task? tid = some t → s.external.space? t.space = some sp → Backed sp

theorem ofChildSpace {rho a b real stand} (pair : ChildSpace rho a b real stand)
    (backed : Backed b) : Backed a := by
  intro v m found
  have same := pair.mappings v
  rw [found] at same
  obtain ⟨n,atPage,view⟩ := Option.map_eq_some_iff.mp same.symm
  have eof := congrArg AddressSpace.Mapping.pastEnd view
  simpa only [mappingView,AddressSpace.Mapping.pastEnd,Option.isNone_map] using
    eof.symm.trans (by simpa [mappingView,AddressSpace.Mapping.pastEnd] using backed v n atPage)

theorem atPending {run past s solo} (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (backed : TaskBacked solo run.tid) :
    Backed (LinuxUserProofs.Memory.space s.external) := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have mode := source.context call.task found (.inr (.inr ⟨_,phase⟩))
  obtain ⟨_,rel,_⟩ := ChildMode.syscall_rel (saved := call.entry) mode (by simp [found,phase])
  obtain ⟨a,b,rho,left,right,pair⟩ := rel.ext.pages
  obtain ⟨t,current,atSpace⟩ := Option.bind_eq_some_iff.mp right
  have row : solo.external.task? run.tid = some t := by
    simpa only [KernelData.currentTask?,rel.ext.soloSelected,Option.bind_some] using current
  simpa only [LinuxUserProofs.Memory.space,left,Option.getD_some] using ofChildSpace pair (backed t b row atSpace)

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
