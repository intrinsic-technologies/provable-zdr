import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk

namespace ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- When a wait overwrites the selected task, it carries forward the task's credentials. -/
class BodyEdits (F : KernelData → Prop) : Prop where
  tables {k u : KernelData} : F k → u.tasks = k.tasks → u.spaces = k.spaces →
    u.fileSystem = k.fileSystem → u.backing = k.backing → u.hostFacts = k.hostFacts → u.processes = k.processes →
    (∀ file, (u.openFiles.openFiles.get? file).isSome = (k.openFiles.openFiles.get? file).isSome) → u.current = k.current → F u
  task {k : KernelData} {i t a} : F k → k.task? i = some t → a.holdsResources = true →
    a.space = t.space → a.process = t.process → k.current = some i → a.credentials = t.credentials →
    a.exitWork = none → F (k.setTask i a)
  stores {k u} : F k → StoreEdits k u → F u
  queue {k} (id : Tid) (info : Signal.Info) : F k →
    F (k.modifyTask id fun t => {t with pendingSignals := t.pendingSignals ++ [info]})
  fatal {k} (pid proc status) : F k → k.process? pid = some proc →
    F (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid))
  reap {k} (pid parent : ProcessId) (total : ResourceUsage) : F k →
    F ((k.reapProcess pid).modifyProcess parent fun p => {p with reapedUsage := p.reapedUsage.add total})
  grow {k id a n m} : k.mappingAt? id ((a+n)*BackingStore.pageSize) = some m → F k →
    F (StackGrowth.grow k id a n m.permissions m.kind)

instance {F} [p : BodyProperty F] : BodyEdits F where
  tables := p.tables
  task h row live space process selected _ _ := p.task h row live space process selected
  stores := p.stores
  queue := p.queue
  fatal pid proc status h _ := p.fatal pid proc status _ h
  reap := p.reap
  grow := p.grow

/-- Checked release can change open files and the selected task but preserves these tables. -/
class ReleaseTables (F : KernelData → Prop) : Prop where
  tables {k u : KernelData} : F k → u.tasks = k.tasks → u.spaces = k.spaces →
    u.fileSystem = k.fileSystem → u.backing = k.backing → u.hostFacts = k.hostFacts → u.processes = k.processes → F u

instance {F} [p : Property F] : ReleaseTables F := ⟨p.tables⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk
