import ProvableZdr.Gate.Proof.EngineProjection.BackedMappings
import ProvableZdr.Gate.Proof.Machine.Extra.GatherStop
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryBuffers
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteCopies

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FirstWrite
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop

/-- The first chunk can be merged into the last pipe page. The remaining chunks allocate or
reuse a page, and recycle it after a copy failure. lean-x86: queueing a new buffer
through an `O_DIRECT` description (`direct`) on a pipe with an outside reader is a gap
(`PipePass.directGap`). -/
def chunk (merges direct : Bool) (failure : Option (Nat × Errno × Nat)) (item : Nat × Nat) (acc : PipeWriteAcc) :
    SysM (ForInStep PipeWriteAcc) := do
  let (bs,pipe,placed,stopped) := acc
  let merge := merges && item.2 == 0
  let chosen := (failure.filter fun (i,_) => i == item.2).map Prod.snd
  let error := chosen.map Prod.fst
  if error == some .ENOMEM then
    if merge || pipe.cachedPages != 0 then throw (.input .invalid)
    return .done (bs,pipe,placed,error)
  let mut page := pipe
  unless merge do page := {pipe with cachedPages := pipe.cachedPages - 1}
  let some bytes ← Files.readBuffers bs item.1 (chosen.map Prod.snd) | do
    if failure.isSome && error.isNone then throw (.input .invalid)
    unless merge do page := page.recyclePages 1
    return .done (bs,page,placed,some .EFAULT)
  if !merge && page.externalReaders != 0 && direct then throw ProvableZdr.Gate.FrameProofs.PipePass.directGap
  let next := if merge then page.merge bytes else page.push bytes
  return .yield (Files.advanceBuffers bs item.1,next,placed + item.1,stopped)

def walk (p : LinuxUser.Pipe) (bs : List UserBuffer) (n : Nat) (direct : Bool) (failure : Option (Nat × Errno × Nat)) :=
  forIn (p.writeChunks n true).zipIdx ((bs,p,0,none) : PipeWriteAcc) (chunk (p.mergeLength n != 0) direct failure)

/-- The mapping bound applies to every buffer suffix, including a partially consumed vector. With no
outside reader, or a description without `O_DIRECT`, the walk never reaches the packet gap. -/
theorem copies {k t sp} (p : LinuxUser.Pipe) (bs : List UserBuffer) (n : Nat) (direct : Bool) (failure)
    (packet : p.externalReaders = 0 ∨ direct = false)
    (row : k.currentTask? = some t) (space : k.currentSpace? = some sp) (backed : BackedFileMappings k t.space) :
    ReadStep k (walk p bs n direct failure) := by
  apply ReadStep.writeChunks _ _ _ (fun (acc : PipeWriteAcc) _ => acc.2.1.externalReaders = p.externalReaders) rfl
  · rintro ⟨size,i⟩ ⟨buffers,pipe,placed,stopped⟩ rest outside
    dsimp only at outside
    have safe : copyRanges k t .read buffers 0 0 := ⟨by decide,fun _ _ _ _ _ => backed.copy _ _ _⟩
    have quiet : ∀ merge : Bool, (merge && pipe.externalReaders != 0 && direct) = false := by
      intro merge
      rcases packet with none | plain
      · rw [outside,none]; simp
      · rw [plain,Bool.and_false]
    unfold chunk
    repeat' (try dsimp only) <;> first
      | with_reducible apply ReadStep.buffers row space safe
      | with_reducible apply ReadStep.of_pure
      | with_reducible apply ReadStep.of_invalid
      | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
      | (simp only [quiet,Bool.false_eq_true,↓reduceIte])
      | split
  · rintro ⟨size,i⟩ ⟨buffers,pipe,placed,stopped⟩ rest outside c last result
    dsimp only at outside
    unfold chunk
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
          dsimp only
          first
            | exact outside
            | (rw [pipe_merge_outside]; exact outside)
            | (split
               · rw [pipe_merge_outside]; exact outside
               · exact outside))

theorem bounds {p bs n direct failure} {c last : Context} {acc}
    (ran : (walk p bs n direct failure).run c = .ok (acc,last)) :
    acc.2.2.1 ≤ n ∧ ∀ e, acc.2.2.2 = some e → e = .ENOMEM ∨ e = .EFAULT := by
  let good (acc : PipeWriteAcc) (budget : Nat) := acc.2.2.1 + budget ≤ n ∧
    ∀ e, acc.2.2.2 = some e → e = .ENOMEM ∨ e = .EFAULT
  apply Procs.Retry.Write.produces_loop _ _ _ good _ _ ran
  · exact ⟨by simpa using Procs.Retry.Write.chunks_bound_of_pass p n true,fun _ h => by cases h⟩
  · rintro ⟨size,index⟩ ⟨buffers,pipe,placed,old⟩ rest ⟨bound,valid⟩ ctx mid out step
    dsimp only at bound valid
    unfold chunk at step
    dsimp only at step
    cases merge : (p.mergeLength n != 0 && index == 0) <;>
      simp only [merge,Bool.false_eq_true,Bool.false_or,Bool.true_or,ite_true,ite_false] at step
    all_goals
      split at step
      · rename_i enom
        first
        | solve | cases step
        | split at step <;> cases step
          exact ⟨by dsimp [good]; omega,fun e eq => .inl (Option.some.inj (eq.symm.trans (beq_iff_eq.mp enom)))⟩
      · obtain ⟨bytes,after,_,tail⟩ := Contracts.Attempt.run_bind_ok step
        cases bytes with
        | none =>
          dsimp only at tail
          split at tail <;> cases tail
          exact ⟨by dsimp [good]; omega,fun _ eq => .inr (Option.some.inj eq).symm⟩
        | some bytes =>
          dsimp only at tail
          first
          | (split at tail
             · cases tail
             · cases tail; exact ⟨by dsimp [good]; omega,valid⟩)
          | (cases tail; exact ⟨by dsimp [good]; omega,valid⟩)

end ProvableZdr.Gate.Proof.EngineProjectionCases.FirstWrite
