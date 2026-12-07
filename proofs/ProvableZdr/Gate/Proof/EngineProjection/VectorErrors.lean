import ProvableZdr.Gate.Proof.EngineProjection.VectorImport

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.VectorImport
open LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private abbrev Ordinary (e : Errno) := Errno.restartCode? e.result = none

private theorem copyError {vec count c last err} (ran : (copyIovecs vec count).run c = .ok (.error err,last)) :
    Ordinary err := by
  have walk {n xs ctx} (h : (copyIovecs.loop vec n xs).run ctx = .ok (.error err,last)) : Ordinary err := by
    induction n generalizing xs ctx with
    | zero => cases h
    | succ n ih =>
      unfold copyIovecs.loop at h
      -- lean-x86 checks the entry's length word, then copies the entry; each early
      -- result is EFAULT or EINVAL, and the last step is the loop on the rest
      repeat' first
        | exact ih h
        | (cases h <;> rfl)
        | (obtain ⟨_,_,_,h⟩ := run_bind_ok h)
        | dsimp only at h
        | split at h
  unfold copyIovecs at ran
  split at ran <;> first | exact walk ran | (cases ran <;> rfl)

set_option quotPrecheck false
local notation "clamp" => privconst% LinuxUser.Syscalls.Files.Iovec LinuxUser.Syscalls.Files.clampIovecs
private theorem clampError {xs n seen err} (hit : clamp xs n seen = .error err) : Ordinary err := by
  induction xs generalizing n seen with
  | nil => rw [clamp_eq] at hit; contradiction
  | cons x rest ih =>
    rw [clamp_eq] at hit
    by_cases valid : AddressSpace.isUserRange x.address x.length = true
    · simp only [valid,↓reduceIte] at hit
      exact ih hit
    · simp [valid,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at hit
      cases hit; rfl

private theorem importError {xs err} (hit : importIovecs xs = .error err) : Ordinary err := by
  unfold importIovecs at hit
  split at hit
  · dsimp +zetaHave only at hit
    split at hit <;> cases hit
    rfl
  · exact clampError hit

/-- The vector importer can report an ordinary errno before dispatching the file or pipe. -/
theorem failed {vector count c last err} (ran : (importUserIovecs vector count).run c = .ok (.failed err,last)) :
    Errno.restartCode? err.result = none := by
  unfold importUserIovecs at ran
  split at ran
  · cases ran; rfl
  split at ran <;> try solve | cases ran
  obtain ⟨alloc,mid,_,ran⟩ := run_bind_ok ran
  cases alloc with
  | outOfMemory => cases ran; rfl
  | available =>
    obtain ⟨copied,after_,got,ran⟩ := run_bind_ok ran
    cases copied with
    | error why => cases ran; exact copyError got
    | ok xs =>
      cases parsed : importIovecs xs with
      | error why => simp only [parsed] at ran; cases ran; exact importError parsed
      | ok q => by_cases zero : q.request = 0 <;> simp only [parsed,zero,ite_true,ite_false] at ran <;> cases ran

def ResultOk : IovecImport → Prop
  | .failed err => Errno.restartCode? err.result = none
  | .empty => True
  | .imported buffers => Valid buffers

theorem result {v n} : Procs.Retry.Write.Produces (importUserIovecs v n) ResultOk := by
  intro c last x ran
  cases x with
  | failed e => exact failed ran
  | empty => trivial
  | imported it => exact valid ran

end ProvableZdr.Gate.Proof.EngineProjectionCases.VectorImport
