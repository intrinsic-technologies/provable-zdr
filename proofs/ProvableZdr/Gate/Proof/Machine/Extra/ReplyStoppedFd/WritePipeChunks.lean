import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteCopies

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- The first chunk of a scalar write may use the last occupied pipe page.
All later chunks take a free slot. lean-x86: queueing a new buffer through an
`O_DIRECT` description (`direct`) on a pipe with an outside reader is a gap (`PipePass.directGap`). -/
def initialPipeChunk (merges direct : Bool) (failure : Option (Nat × Errno × Nat))
    (item : Nat × Nat) (acc : PipeWriteAcc) : SysM (ForInStep PipeWriteAcc) := do
  let (bs,p,placed,stopped) := acc
  let merge := merges && item.2 == 0
  let chosen := (failure.filter fun (i,_) => i == item.2).map Prod.snd
  let error := chosen.map Prod.fst
  if error == some .ENOMEM then
    if merge || p.cachedPages != 0 then throw (.input .invalid)
    return .done (bs,p,placed,error)
  let mut page := p
  unless merge do page := {p with cachedPages := p.cachedPages - 1}
  let some bytes ← Files.readBuffers bs item.1 (chosen.map Prod.snd) | do
    if failure.isSome && error.isNone then throw (.input .invalid)
    unless merge do page := page.recyclePages 1
    return .done (bs,page,placed,some .EFAULT)
  if !merge && page.externalReaders != 0 && direct then throw ProvableZdr.Gate.FrameProofs.PipePass.directGap
  let filled := if merge then page.merge bytes else page.push bytes
  return .yield (Files.advanceBuffers bs item.1,filled,placed + item.1,stopped)

/-- The chunk walk checks only subranges of the original source buffer. With no outside reader, or
a description without `O_DIRECT`, it never reaches the packet gap: no chunk changes the count. -/
theorem initialPipeCopies {k t sp bs count} (pipe : LinuxUser.Pipe) (direct : Bool)
    (failure : Option (Nat × Errno × Nat)) (packet : pipe.externalReaders = 0 ∨ direct = false)
    (current : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (safe : copyRanges k t .read bs 0 count) :
    ReadStep k (forIn (pipe.writeChunks count true).zipIdx ((bs,pipe,0,none) : PipeWriteAcc)
      (initialPipeChunk (pipe.mergeLength count != 0) direct failure)) := by
  let good (acc : PipeWriteAcc) (budget : Nat) := acc.2.2.1 + budget ≤ count ∧
    copyRanges k t .read acc.1 acc.2.2.1 (count - acc.2.2.1) ∧ acc.2.1.externalReaders = pipe.externalReaders
  apply ReadStep.writeChunks _ _ _ good
  · simpa [good,List.zipIdx_map_fst] using And.intro (Procs.Retry.Write.chunks_bound_of_pass pipe count true) safe
  · rintro ⟨size,i⟩ ⟨buffers,p,placed,stopped⟩ rest ⟨bound,ranges,outside⟩
    dsimp only at outside
    have quiet : ∀ merge : Bool, (merge && p.externalReaders != 0 && direct) = false := by
      intro merge
      rcases packet with none | plain
      · rw [outside,none]; simp
      · rw [plain,Bool.and_false]
    unfold initialPipeChunk
    repeat' (try dsimp only) <;> first
      | with_reducible apply ReadStep.buffers current space ranges
      | with_reducible apply ReadStep.of_pure
      | with_reducible apply ReadStep.of_invalid
      | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
      | (simp only [quiet,Bool.false_eq_true,↓reduceIte])
      | split
  · rintro ⟨size,i⟩ ⟨buffers,p,placed,stopped⟩ rest ⟨bound,ranges,outside⟩ c last result
    dsimp only at bound ranges outside
    unfold initialPipeChunk
    dsimp only
    split
    · split <;> intro ran <;> cases ran
    split <;> intro ran <;> (
      obtain ⟨bytes,mid,_,tail⟩ := Contracts.Attempt.run_bind_ok ran
      cases bytes with
      | none => dsimp only at tail; repeat' split at tail <;> cases tail
      | some bytes =>
        dsimp only at tail
        split at tail
        · cases tail
        · cases tail
          have moved := advance_copy_ranges ranges size (by omega)
          refine ⟨by dsimp [good]; omega,by simpa only [Nat.sub_sub] using moved,?_⟩
          dsimp only
          first
            | exact outside
            | (rw [pipe_merge_outside]; exact outside)
            | (split
               · rw [pipe_merge_outside]; exact outside
               · exact outside))

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
