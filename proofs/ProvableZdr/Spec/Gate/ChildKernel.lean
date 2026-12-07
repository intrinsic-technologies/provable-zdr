import LinuxUser.KernelState

/-! # The engine child's kernel resources

`Child` and its definitions `Child.keepFile`, `Child.soloTask` and `Child.kernel` are copied word
for word from lean-x86-proofs, `LinuxUserProofs/Process/EngineProjection.lean`
(lines 15–53, namespace `LinuxUserProofs.EngineProjection`; `Child.At` is not copied). Only the
namespace differs. `projectKernel` and `projectStart` in `Spec.Gate.Projection` build the engine's
starting kernel from them, so the gate statements import lean-x86's model only, not lean-x86-proofs.
The gate proofs relate these constants to the upstream ones by `rfl`. -/

namespace ProvableZdr.Spec.Gate.ChildKernel

open LinuxUser

/-- The local kernel resources resolved in the joint state when the child becomes current.
The saved table entries already reflect exec's close-on-exec pass. -/
structure Child where
  tid : Tid
  task : Task
  process : Process
  space : AddressSpace
  descriptors : FileTable
  fs : FsContext

/-- Keep precisely the descriptions referenced by a child descriptor, plus the gate's
read end of the output pipe. In particular the extra description uses no child fd. -/
def Child.keepFile (c : Child) (reader file : OpenFileId) : Bool :=
  file == reader || c.descriptors.descriptors.toList.any (fun e => e.2.openFileId == file)

def Child.soloTask (c : Child) : Task :=
  { c.task with space := ⟨0⟩, fileTable := ⟨0⟩, fsContext := ⟨0⟩ }

/-- The kernel resources of the engine's execution. The frozen parent has no task or process
entry. The allocation cursors and file backing come from the joint state. Both modeled pipe
objects stay so that a blocked writer and EOF from the prefilled input can be observed. -/
def Child.kernel (c : Child) (k : KernelData) (parent : ProcessId) (reader : OpenFileId)
    (input output : PipeId) : KernelData :=
  { k with
    current := some c.tid
    tasks := (∅ : Std.TreeMap Tid Task).insert c.tid c.soloTask
    processes := (∅ : Std.TreeMap ProcessId Process).insert c.task.process
      { c.process with parentThread := none, externalParent := some (.pid (BitVec.ofNat 32 parent.val)) }
    spaces := (∅ : Std.TreeMap AddressSpaceId AddressSpace).insert ⟨0⟩ c.space
    fileTables := (∅ : Std.TreeMap FileTableId FileTable).insert ⟨0⟩ c.descriptors
    fsContexts := (∅ : Std.TreeMap FsContextId FsContext).insert ⟨0⟩ c.fs
    notifyingChild := none, pendingExecs := {}
    openFiles.openFiles := k.openFiles.openFiles.filter (fun f _ => c.keepFile reader f)
    pipes := k.pipes.filter (fun id _ => id == input || id == output)
    ttys := {}, drivers := {}, sockets := .empty }

end ProvableZdr.Spec.Gate.ChildKernel
