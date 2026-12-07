import ProvableZdr.Gate.Proof.Sub.ChildExec.ExecPath
import ProvableZdr.Gate.Proof.Crypto.Memory

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser Extra Sub.ChildExecPath

/-- The trace's eight-byte memory observation at a pending child exec reads `/engine` and
its terminator from the same task and address space used by the handler. -/
theorem execMemory {h s w tid} (inv : Invariant installed h s w) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59) :
    memory s tid (Engine.syscallArguments call.entry.context).arg1.toNat 8 = some ("/engine".toUTF8.push 0) := by
  have src := inv.sourceFacts
  have saved := (pathState_at_exec inv src other call nr).saved src.machine other call nr
  have found := (pendingSyscall_lookup call).2.1
  rw [saved.address call]
  let bytes := pathBytes ++ [0]
  have first := saved.1 0 (by decide)
  cases spaceAt : s.external.space? call.task.space with
  | none => simp [taskByte, found, spaceAt] at first
  | some space =>
    have readBytes := (Crypto.readPrefix_bytes (space := space) (backing := s.external.backing) bytes pathAddress).2 (by
      intro i
      have byte := saved.1 i.val i.isLt
      simp only [taskByte, found, spaceAt, Option.bind_eq_bind, Option.bind_some] at byte
      split at byte
      · exact ⟨by assumption, byte⟩
      · contradiction)
    change (space.readPrefix s.external.backing .read pathAddress 8).bytes = bytes at readBytes
    simp only [memory, found, spaceAt, Option.bind_eq_bind, Option.bind_some, readBytes]
    decide

end ProvableZdr.Gate.Proof.Sub.ChildExec
