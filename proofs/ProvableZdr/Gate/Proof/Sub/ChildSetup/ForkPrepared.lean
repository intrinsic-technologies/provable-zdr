import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkFirstFlag
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPreparation
import ProvableZdr.Gate.Proof.Sub.ForkEndSource.Source

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser CallSetup

/-- Supply the preparation flag, the four installed descriptors, and the two
empty queues from the archived input close of this fork. -/
theorem forkPreparationAtClose {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    ForkPreparationAtClose h s := by
  refine ⟨?_,forkEndSource inv src pending nr,?_⟩
  · intro pre close tail f input fd keys i q split head cont pend ph row size first
    obtain ⟨_,prior⟩ := Pid1FdSources.inv_at inv split
    exact cleanAtClose_of_first cleanBeforeFirst prior (Pid1FdSources.src_at src split) head cont pend ph row size first
  · intro i q pre close tail a f input fd keys old output status cut _ _ second third
    obtain ⟨_,prior⟩ := Pid1FdSources.inv_at inv cut.split
    have before := Pid1FdSources.src_at src cut.split
    exact ⟨(outputFresh_at_close prior before cut.head cut.caller cut.pending cut.phase cut.record
        cut.size cut.first second).2,(statusFresh_at_close prior before cut.head cut.caller cut.pending
        cut.phase cut.record cut.first third).2⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
