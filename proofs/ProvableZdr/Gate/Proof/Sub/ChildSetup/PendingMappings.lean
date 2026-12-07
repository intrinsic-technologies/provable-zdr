import ProvableZdr.Gate.Proof.Sub.ChildSetup.SpaceExecSource

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs ChildExecPath Extra.ChildTrack

/-- While the sole child is a gate task, every retained space is file-free. -/
theorem regions_before_exec {h s w tid task} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (row : s.external.task? tid = some task) (gate : childExecutable s tid ≠ some 4)
    {sid sp} (hit : s.external.space? sid = some sp) : NoFileRegions sp := by
  by_cases zero : sid = ⟨0⟩
  · subst sid
    exact src.extra.prefixRest.bssValid.noFileRegions sp hit
  obtain ⟨id,t,child,found,space,_⟩ := (GateSpace.owners inv src sid sp hit).resolve_left zero
  have dom := TaskBound.of_domain inv.endpoint.refined.lifetime.domain
  cases Option.some.inj ((dom _ _ child found).symm.trans (dom _ _ other row))
  cases Option.some.inj (row.symm.trans found)
  apply GateSpace.carried GateSpace.exec zero inv src sp hit
  simpa only [childExecutable,row,Option.bind_some,space,hit] using gate

/-- The kernel's file-mapping test is false for every file at the child's execve entry. -/
theorem fileMapped_of_pending_exec {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59) (file : FileId) : s.external.fileMapped file = false := by
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have numbers := (src.machine.childCalls.engine.pending tid other call engine).1.allowed
    rw [nr] at numbers
    exact absurd numbers (by decide)
  apply List.any_eq_false.mpr
  rintro ⟨sid,sp⟩ member
  have regions := regions_before_exec inv src other (pendingSyscall_lookup call).2.1 gate
    (sid := sid) (sp := sp) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
  intro yes
  obtain ⟨⟨p,r⟩,inside,tag⟩ := List.any_eq_true.mp yes
  have empty := regions p r (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inside)
  simp [empty] at tag

end ProvableZdr.Gate.Proof.Sub.ChildSetup
