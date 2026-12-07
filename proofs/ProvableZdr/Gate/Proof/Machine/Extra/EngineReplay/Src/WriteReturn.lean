import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteLayout
import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

private def observedFile (k : KernelData) (id : OpenFileId) :=
  (k.openFiles.openFiles.get? id).map fun f => (f.offset,f.status)

private structure WriteFrame (k u : KernelData) : Prop where
  tables : PipesFilesFrame k u
  observed : ∀ id, observedFile u id = observedFile k id

private theorem WriteFrame.refl (k : KernelData) : WriteFrame k k :=
  ⟨⟨_,_,rfl⟩,fun _ => rfl⟩

/-- Epoll readiness changes only the target of an epoll description. -/
private theorem notifyFrame (k : KernelData) (qs : Std.TreeMap PipeId LinuxUser.Pipe compare)
    (id : PipeId) : WriteFrame k
    (({k with pipes := qs} : KernelData).notifyPipeReaders id (Poll.readableMask.setWidth 32)) := by
  refine ⟨⟨_,_,rfl⟩,?_⟩
  intro fd
  simp only [observedFile, KernelData.notifyPipeReaders, OpenFileTable.mapEpolls,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  cases k.openFiles.openFiles[fd]? with
  | none => rfl
  | some f =>
    simp only [Option.map_some]
    split <;> rfl

private theorem passFrame (k : KernelData) (id : PipeId) (choice : PipePass.Choice) :
    WriteFrame k (choice.kernel k id) := by
  cases choice <;> exact notifyFrame _ _ _

private theorem scalarFrame (k : KernelData) (id : PipeId) (c : PipeWriteChoice) :
    WriteFrame k (c.kernel k id) := by
  cases c with
  | none => exact .refl _
  | some c => exact passFrame _ _ _

private theorem preservedFile {a b : KernelData} {id f}
    (same : observedFile a id = observedFile b id) (found : a.openFiles.openFiles.get? id = some f) :
    ∃ g, b.openFiles.openFiles.get? id = some g ∧ g.offset = f.offset ∧ g.status = f.status := by
  cases dest : b.openFiles.openFiles.get? id with
  | none => simp [observedFile,found,dest, -Std.TreeMap.get?_eq_getElem?] at same
  | some g =>
    simp only [observedFile,found,dest,Option.map_some,Option.some.injEq,Prod.mk.injEq] at same
    exact ⟨g,rfl,same.1.symm,same.2.symm⟩

private theorem WriteFrame.agree {tid} {j s kj ks : KernelData} (joint : WriteFrame j kj)
    (solo : WriteFrame s ks) (files : OpenAgree tid j s) : OpenAgree tid kj ks := by
  obtain ⟨⟨_,_,rfl⟩,jo⟩ := joint
  obtain ⟨⟨_,_,rfl⟩,so⟩ := solo
  exact files.transport (fun t h => ⟨t,h,rfl⟩) (fun t h => ⟨t,h,rfl⟩)
    (fun _ => rfl) (fun _ => rfl)
    (fun id _ h => preservedFile (jo id).symm h) (fun id _ h => preservedFile (so id) h)


/-- Independent pipe choices may keep different inode metadata while preserving
the descriptors, file flags and offsets required by the next child step. -/
theorem writeChoicesLive {run : ChildRun} {j s jt st e answers events next value}
    (site : ChildSyscallSite run j s jt st e) (event : j.Current_Event = .No_Event)
    (a b : PipeWriteChoice)
    (same : SameChildStep run.tid run.sink soloPorts.sink
      ⟨j,.reply answers,replyAfter j run.tid (a.kernel j.external run.sink) jt e value,events⟩
      ⟨s,.reply answers,next,events⟩)
    (afterS : next = replyAfter s run.tid (b.kernel s.external soloPorts.sink) st e value) :
    runSem run (engineSocketView (replyAfter j run.tid (a.kernel j.external run.sink) jt e value)) next := by
  exact pipes_reply_live site event (scalarFrame _ _ a).tables (scalarFrame _ _ b).tables
    ((scalarFrame _ _ a).agree (scalarFrame _ _ b) site.files) same afterS

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
