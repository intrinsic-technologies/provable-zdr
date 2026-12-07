import ProvableZdr.Gate.Proof.Machine.Extra.GatherStop
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryBuffers
import ProvableZdr.Gate.TraceProofs.PipeWritePass

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Traverse a write's chunks with their remaining byte budget. Each continued
iteration carries the saved ranges for the buffer suffix passed to the next copy. -/
theorem ReadStep.writeChunks {σ : Type} {k : KernelData}
    (xs : List (Nat × Nat)) (acc : σ) (f : Nat × Nat → σ → SysM (ForInStep σ))
    (good : σ → Nat → Prop) (start : good acc (xs.map Prod.fst).sum)
    (copy : ∀ item st rest, good st (item.1+rest) → ReadStep k (f item st))
    (next : ∀ item st rest, good st (item.1+rest) → ∀ {c last result},
      (f item st).run c = .ok (.yield result,last) → good result rest) :
    ReadStep k (forIn xs acc f) := by
  induction xs generalizing acc with
  | nil => exact ReadStep.of_pure _ _
  | cons item xs ih =>
    rw [List.forIn_cons]
    intro c kernel growth
    have before := copy item acc (xs.map Prod.fst).sum start c kernel growth
    rw [StateT.run_bind]
    cases ran : (f item acc).run c with
    | error why => simpa only [ran,Bind.bind,Except.bind] using before
    | ok pair =>
      obtain ⟨result,mid⟩ := pair
      rw [ran] at before
      cases result with
      | done stopped => exact before
      | yield more =>
        have after := ih more (next item acc _ start ran) mid before.kernel before.activeGrowth
        dsimp only [Bind.bind,Except.bind]
        cases tail : (forIn xs more f).run mid with
        | error why =>
          rw [tail] at after
          exact ⟨after.toCopyStop,fun sid addr n left eq => List.length_pos_iff.mp
            (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (after.packet _ _ _ _ eq)) before.length)⟩
        | ok pair =>
          obtain ⟨result,last⟩ := pair
          rw [tail] at after
          exact ⟨after.kernel,after.activeGrowth,Nat.le_trans after.length before.length⟩


abbrev PipeWriteAcc := List UserBuffer × LinuxUser.Pipe × Nat × Option Errno

/-- Merging bytes into the last page keeps the count of outside readers. -/
theorem pipe_merge_outside (pipe : LinuxUser.Pipe) (bytes : List UInt8) :
    (pipe.merge bytes).externalReaders = pipe.externalReaders := by
  unfold LinuxUser.Pipe.merge
  split <;> rfl

/-- A retry can reuse a cached page for each chunk. The write may fail before
copying a byte, stop on a copy fault, or advance to the next source range.
lean-x86: queueing a new buffer through an `O_DIRECT` description (`direct`) on a
pipe with an outside reader is a gap (`PipePass.directGap`). -/
def pipeWriteChunk (direct : Bool) (failure : Option (Nat × Errno × Nat)) (item : Nat × Nat) (acc : PipeWriteAcc) :
    SysM (ForInStep PipeWriteAcc) := do
  let (bs,pipe,placed,_) := acc
  let chosen := (failure.filter fun (i,_) => i == item.2).map Prod.snd
  let error := chosen.map Prod.fst
  if error == some .ENOMEM then
    if pipe.cachedPages != 0 then throw (.input .invalid)
    return .done (bs,pipe,placed,error)
  let page := {pipe with cachedPages := pipe.cachedPages - 1}
  let some bytes ← Files.readBuffers bs item.1 (chosen.map Prod.snd) | do
    if failure.isSome && error.isNone then throw (.input .invalid)
    return .done (bs,page.recyclePages 1,placed,some .EFAULT)
  if page.externalReaders != 0 && direct then throw ProvableZdr.Gate.FrameProofs.PipePass.directGap
  return .yield (Files.advanceBuffers bs item.1,page.push bytes,placed + item.1,acc.2.2.2)

private def Within (k : KernelData) (task : Task) (written count outside : Nat) (acc : PipeWriteAcc) (budget : Nat) : Prop :=
  acc.2.2.1 + budget ≤ count ∧ copyRanges k task .read acc.1 (written + acc.2.2.1) (count - acc.2.2.1) ∧
    acc.2.1.externalReaders = outside

/-- The retry loop reads only the remaining ranges of the saved iterator. With no outside reader,
or a description without `O_DIRECT`, it never reaches the packet gap. -/
theorem pipe_write_copies {k t sp bs written count} (pipe : LinuxUser.Pipe) (direct : Bool)
    (failure : Option (Nat × Errno × Nat)) (packet : pipe.externalReaders = 0 ∨ direct = false)
    (current : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (safe : copyRanges k t .read bs written count) :
    ReadStep k (forIn (pipe.writeChunks count false).zipIdx ((bs,pipe,0,none) : PipeWriteAcc)
      (pipeWriteChunk direct failure)) := by
  apply ReadStep.writeChunks _ _ _ (Within k t written count pipe.externalReaders)
  · simpa [Within,List.zipIdx_map_fst] using And.intro (Procs.Retry.Write.chunks_bound pipe count) safe
  · rintro ⟨size,i⟩ ⟨buffers,p,placed,stopped⟩ rest ⟨bound,ranges,outside⟩
    dsimp only at outside
    have quiet : (p.externalReaders != 0 && direct) = false := by
      rcases packet with none | plain
      · rw [outside,none]; rfl
      · rw [plain,Bool.and_false]
    unfold pipeWriteChunk
    repeat' (try dsimp only) <;> first
      | with_reducible apply ReadStep.buffers current space ranges
      | with_reducible apply ReadStep.of_pure
      | with_reducible apply ReadStep.of_invalid
      | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
      | (simp only [quiet,Bool.false_eq_true,↓reduceIte])
      | split
  · rintro ⟨size,i⟩ ⟨buffers,p,placed,stopped⟩ rest ⟨bound,ranges,outside⟩ c last result
    dsimp only at bound ranges outside
    unfold pipeWriteChunk
    dsimp only
    split
    · split <;> intro ran <;> cases ran
    · intro ran
      obtain ⟨bytes,mid,_,tail⟩ := Contracts.Attempt.run_bind_ok ran
      cases bytes with
      | none => dsimp only at tail; split at tail <;> cases tail
      | some bytes =>
        dsimp only at tail
        split at tail
        · cases tail
        · cases tail
          have moved := advance_copy_ranges ranges size (by omega)
          refine ⟨by dsimp only; omega,?_,outside⟩
          simpa only [Nat.add_assoc,Nat.sub_sub] using moved

/-- A completed pass has placed at most the requested bytes. Its error slot
can only name one of the two errors tested or produced by the chunk handler. -/
theorem pipe_write_chunk_result {pipe : LinuxUser.Pipe} {direct failure bs count} {c last : Context} {result}
    (ran : (forIn (pipe.writeChunks count false).zipIdx ((bs,pipe,0,none) : PipeWriteAcc)
      (pipeWriteChunk direct failure)).run c = .ok (result,last)) :
    result.2.2.1 ≤ count ∧ ∀ e, result.2.2.2 = some e → e = .ENOMEM ∨ e = .EFAULT := by
  let good (acc : PipeWriteAcc) (budget : Nat) := acc.2.2.1 + budget ≤ count ∧
    ∀ e, acc.2.2.2 = some e → e = .ENOMEM ∨ e = .EFAULT
  apply Procs.Retry.Write.produces_loop _ _ _ good _ _ ran
  · exact ⟨by simpa using Procs.Retry.Write.chunks_bound pipe count,fun _ h => by cases h⟩
  · rintro ⟨size,index⟩ ⟨buffers,p,placed,old⟩ rest ⟨bound,valid⟩ ctx mid outcome step
    dsimp only at bound valid
    unfold pipeWriteChunk at step
    dsimp only at step
    split at step
    · rename_i enom
      split at step
      · cases step
      · cases step
        exact ⟨by dsimp [good]; omega,fun e eq => .inl (Option.some.inj (eq.symm.trans (beq_iff_eq.mp enom)))⟩
    · obtain ⟨bytes,after,_,tail⟩ := Contracts.Attempt.run_bind_ok step
      cases bytes with
      | none =>
        dsimp only at tail
        split at tail <;> cases tail
        exact ⟨by dsimp [good]; omega,fun _ eq => .inr (Option.some.inj eq).symm⟩
      | some bytes =>
        dsimp only at tail
        split at tail
        · cases tail
        · cases tail
          exact ⟨by dsimp [good]; omega,valid⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
