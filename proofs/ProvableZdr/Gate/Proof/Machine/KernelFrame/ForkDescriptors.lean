import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedStep
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser

/-- Each installed slot in a reached source state has a live open-file description. -/
theorem all_entries_backed {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    AllEntriesBacked s.external := AllEntriesBacked.of_prefix inv.reached inv src.prefixMachine

/-- The gate's fork site has no dangling PID-1 descriptors, including entries outside stdio. -/
theorem pid1_descriptor_backed_at_fork {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (_active : Control.selected s) (_pc : s.RIP = 0x400214) (_nr : s.regValue .rax = 57)
    {task table fd entry} (_row : s.external.task? pid1 = some task) (tab : s.external.fileTable? task.fileTable = some table)
    (slot : table.descriptors.get? fd = some entry) : (s.external.openFiles.openFiles.get? entry.openFileId).isSome = true :=
  all_entries_backed inv src _ _ tab fd entry slot

/-- The flag used by child setup, including slots whose number is unknown at proof time. -/
theorem pid1_cloexec_at_fork {h s w fd flag} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x400214) (nr : s.regValue .rax = 57)
    (lookup : Extra.descriptorCloexec s pid1 fd = some flag) : flag = true := by
  simp only [Extra.descriptorCloexec, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at lookup
  obtain ⟨task,row,table,tab,entry,slot,rfl⟩ := lookup
  exact src.machine.childFds.parent task table fd entry row tab slot
    (pid1_descriptor_backed_at_fork inv src active pc nr row tab slot)

end ProvableZdr.Gate.Proof.KernelFrame
