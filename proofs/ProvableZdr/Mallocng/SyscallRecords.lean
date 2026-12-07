import ProvableZdr.Mallocng.Reply
import ProvableZdr.Llama2c.Game.TtyEntry

/-! Project the lifted mallocng syscall witnesses onto the frozen claim's syscall
records. The selected task in the witness is the task that Ladder records. -/

namespace ProvableZdr.Mallocng

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec.Llama2c

private theorem syscall_phase (phase : Task.Phase) (h : phase.syscallEntry?.isSome = true) :
    phase = .syscall (phase.syscallEntry?.get h) := by
  cases phase <;> first | rfl | contradiction

theorem record_of_made {s : KernelState} {number : BitVec 64} {a : Syscalls.RawArguments}
    (made : MadeCall s number (· = a)) {answers : List Syscalls.Answer} {c : Ladder.Syscall}
    (record : Ladder.completedSyscall Spec.P s answers = some c) :
    s.external.current = some c.tid ∧ c.number = number.toNat ∧ c.arguments = a := by
  obtain ⟨tid, ref, _, num, args⟩ := made
  have ht : s.external.task? tid = some ref.task := (Option.some_get ref.present).symm
  have hp : ref.task.phase = .syscall ref.entry := syscall_phase _ ref.pending
  unfold Ladder.completedSyscall at record
  simp only [Option.bind_eq_bind, ref.selected, ht, hp, Option.bind_some, Option.pure_def] at record
  split at record <;> try contradiction
  split at record <;> try contradiction
  split at record <;> try contradiction
  split at record <;> try contradiction
  all_goals
    cases record
    exact ⟨ref.selected, by rw [← num, syscallNumber_eq], args⟩

/-- A completed heap call meets the claim, uses one of the four allowed memory
syscalls, and any mmap has the anonymous file descriptor. -/
theorem HeapReply.record {entry r} (h : HeapReply entry r) {answers c}
    (record : Ladder.completedSyscall Spec.P r.1 answers = some c) :
    r.1.external.current = some c.tid ∧ TtyCallOk c.tid r.1 c ∧
      c.number ∈ [SYS_brk, SYS_mmap, SYS_mprotect, SYS_munmap] ∧
      (c.number = SYS_mmap → c.arguments.arg5 = fdNone) := by
  obtain ⟨v, k, call | call | call | call⟩ := h.returned
  all_goals
    obtain ⟨a, ok, made, _⟩ := call
    obtain ⟨current, num, args⟩ := record_of_made made record
    refine ⟨current, ⟨rfl, ?_, ?_⟩, ?_, ?_⟩
    all_goals rw [num]
    all_goals first | (intro eq; exact absurd eq (by decide)) | (decide +kernel) | skip
  · rfl
  · change ttyArgsOk SYS_mmap c.arguments = true
    rw [args]
    obtain ⟨none | rwProt, privateMap | fixedMap, fd, offset⟩ := ok <;>
      simp [ttyArgsOk, mmapOk, *, fdNone, PROT_NONE, PROT_RW, MAP_PRIVATE_ANON, MAP_PRIVATE_ANON_FIXED,
        SYS_read, SYS_write, SYS_open, SYS_close, SYS_lseek, SYS_mmap]
  · intro _; rw [args]; exact ok.2.2.1
  · change ttyArgsOk SYS_mprotect c.arguments = true
    rw [args]
    simp [ttyArgsOk, ok, PROT_RW, SYS_read, SYS_write, SYS_open, SYS_close, SYS_lseek, SYS_mmap, SYS_mprotect]
  · rfl

end ProvableZdr.Mallocng
