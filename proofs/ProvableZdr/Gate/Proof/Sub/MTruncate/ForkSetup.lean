import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkDescriptors
import ProvableZdr.Gate.Proof.Pid1Prov.ForkBytes

/-! # `InvariantExtra.forkSetup_of_source` at the step's source facts

`Extra.ForkSetupAt` at PID 1's fork `SYSCALL` (`0x400214`, `rax = 57`) has four parts:
* (a) `rbx = 0x44e040` and (d) the return word `0x4037aa` at `rsp`. Both come from
  `Pid1Prov.forkBaseReturn_of_table`.
* (c) every PID-1 descriptor close-on-exec. This comes from
  `KernelFrame.pid1_cloexec_at_fork`.
* (b) the descriptor words 2 and 5 at `0x451080` and `0x45108c`, and distinct pipes behind slots 2
  and 5 (`ForkWordsAt`). Routed to `Pid1FdSources.forkWords_of frame inv src`, a by-product of
  the serving-loop ledger induction.

This module sits above `Machine/Extra.lean` and below `Machine/PendingFork.lean` and
`Machine/Invariant.lean`, so it can feed the history induction: everything is taken from the
step's own `SourceFacts`. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- **Routed.** Part (b) of `Extra.ForkSetupAt`, word for word: at PID 1's fork
`SYSCALL` the descriptor words 2 and 5 are at `0x451080` and `0x45108c`, and slots 2 and 5 hold
distinct pipes. -/
def ForkWordsAt (s : KernelState) : Prop :=
  Control.selected s → s.RIP = 0x400214 → s.regValue .rax = 57 →
    Extra.taskBytes s pid1 0x451080 (Extra.leBytes 4 2) ∧
    Extra.taskBytes s pid1 0x45108c (Extra.leBytes 4 5) ∧
    ∀ input output a b, descriptorFile? s pid1 2 = some input →
      descriptorFile? s pid1 5 = some output → input.target = .pipe a →
      output.target = .pipe b → a ≠ b

/-- `Extra.ForkSetupAt` from the step's source facts and part (b). -/
theorem forkSetup_of {h s w} (words : ForkWordsAt s) (inv : Invariant installed h s w)
    (src : SourceFacts h s) : Extra.ForkSetupAt s := by
  intro on pc nr
  obtain ⟨base, ret⟩ := Pid1Prov.forkBaseReturn_of_table inv src.extra.transfers
    src.prefixMachine src.extra.liveFrames on pc
  obtain ⟨w2, w5, distinct⟩ := words on pc nr
  exact ⟨base, ret, w2, w5,
    fun _ _ lookup => KernelFrame.pid1_cloexec_at_fork inv src on pc nr lookup, distinct⟩

end ProvableZdr.Gate.Proof.Sub.MTruncate
