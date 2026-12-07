import ProvableZdr.Gate.TraceProofs.PrefixReplies
import LinuxUserProofs.Process.ReadonlyFilePair
import LinuxUserProofs.VM.Poll
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadHandler

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- Inserting an updated source row leaves a distinct sink lookup alone. -/
private theorem other_pipe {k : KernelData} {source sink : PipeId} (distinct : source ≠ sink)
    (queue : LinuxUser.Pipe) : ({k with pipes := k.pipes.insert source queue} : KernelData).pipe? sink = k.pipe? sink := by
  simp [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, distinct]

/-- A paired user copy followed by the source queue update preserves the live
pages, tracked inode and sink relation, with the existing cursor frame. -/
theorem liveExternal_source_read {tid : Tid} {j s : KernelData} {jSrc sSrc jSink sSink : PipeId}
    {file : FileId} {ja sa : AddressSpace} {rho : PageRenaming} {jb sb : BackingStore}
    (h : ChildExternal tid jSink sSink (LiveFiles tid file) j s)
    (left : j.currentSpace? = some ja) (right : s.currentSpace? = some sa)
    (jc : j.backing.nextPage ≤ jb.nextPage) (sc : s.backing.nextPage ≤ sb.nextPage)
    (kept : ChildSpace rho ja sa jb sb)
    (distinctJ : jSrc ≠ jSink) (distinctS : sSrc ≠ sSink) (queuedJ queuedS : LinuxUser.Pipe) :
    ChildExternal tid jSink sSink (LiveFiles tid file)
      {j with backing := jb, pipes := j.pipes.insert jSrc queuedJ}
      {s with backing := sb, pipes := s.pipes.insert sSrc queuedS} := by
  have previous := liveExternal_backing (fj := j.openFiles) (fs := s.openFiles) h left right jc sc kept
  have repair := previous.extra.repair
  have inode := previous.extra.inode
  refine ⟨⟨⟨repair.minimum, repair.guardGap, repair.selected⟩,
    ⟨inode.jointAllocated, inode.soloAllocated, inode.aliases⟩,
    previous.extra.jointFds, previous.extra.soloFds⟩,
    previous.jointSelected, previous.soloSelected, previous.phase, previous.faultAddress, ?_, previous.pages⟩
  rw [other_pipe (k := {j with backing := jb}) distinctJ, other_pipe (k := {s with backing := sb}) distinctS]
  exact h.sink

/-- A read updates the backing and source queue, leaving the existing table and
open-description agreement intact. -/
theorem OpenAgree.source_read {tid : Tid} {j s : KernelData} (h : OpenAgree tid j s)
    (jb sb : BackingStore) (jSrc sSrc : PipeId) (jq sq : LinuxUser.Pipe) :
    OpenAgree tid {j with backing := jb, pipes := j.pipes.insert jSrc jq}
      {s with backing := sb, pipes := s.pipes.insert sSrc sq} := by
  exact h.transport (fun t selected => ⟨t, selected, rfl⟩) (fun t selected => ⟨t, selected, rfl⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ f found => ⟨f, found, rfl, rfl⟩)
    (fun _ f found => ⟨f, found, rfl, rfl⟩)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
