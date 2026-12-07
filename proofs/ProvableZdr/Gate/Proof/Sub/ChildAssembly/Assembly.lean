import ProvableZdr.Gate.Proof.Sub.ChildAssembly.ExitGroup
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.Handlers
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.Prlimit
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.Execve
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.Dup2
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.WritePiece
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ResumePiece

/-!
# Assembly I: `gate_child_handlers` and `gate_child_resume`

A pending call of a child outside `/engine` was issued at a gate wrapper, so its number is one of
`childGateNumbers` (`ChildGateCalls.pending`, `ChildWrapperEntry.allowed`). Each number has its
piece:

* `write` 1: `write_piece` (D), with the edge's `ChildWritesPipe`;
* `dup2` 33: `dup2Piece` (E); `execve` 59: `execvePiece` (F);
* `pause` 34, `setresuid` 117, `setresgid` 119, `prlimit64` 302: G (`Handlers.lean`,
  `Prlimit.lean`); `exit_group` 231: `exitGroupPiece`.

An exit stage of the selected child is `exit_quiet`: `Fit` for PID 1's table
(`fit_at`), and the child is the lone one (`KernelFrame.loneChild`), so `Ready`. The retry of a
blocked call is `resume_piece` (H).

`FatalCalm`, `DispatchCalm` and `FitAt` are proved (`fatal_calm`, `dispatch_calm`, `fit_at`);
`Pid1HoldsSockets` (the ledger fact) is the one premise.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Sub.ChildFit
open ProvableZdr.Gate.Proof.Sub.ExecIsolation (GateChildHandlers GateChildResume)

/-- Piece I: the handlers of a child's calls and its exit stages. -/
theorem gate_child_handlers (held : Pid1HoldsSockets) : GateChildHandlers := by
  intro h s u w answers es tid inv mi child outside selected step pipes
  refine ⟨fun call r pending ran => ?_, fun task work r found phase done => ?_⟩
  · have allowed := (mi.childCalls.gate.pending tid child call outside).allowed
    simp only [childGateNumbers, List.mem_cons, List.not_mem_nil, or_false] at allowed
    rcases allowed with n | n | n | n | n | n | n | n
    · exact Sub.PhaseWindows.write_piece fatal_calm dispatch_calm fit_at held call inv mi child
        outside selected pending (BitVec.eq_of_toNat_eq n) step pipes ran
    · exact dup2Piece dispatch_calm fit_at held call inv mi child outside selected pending (BitVec.eq_of_toNat_eq n) ran
    · exact pausePiece held call inv mi child outside selected pending (BitVec.eq_of_toNat_eq n) ran
    · exact execvePiece fatal_calm dispatch_calm fit_at held call inv mi child outside selected
        pending (BitVec.eq_of_toNat_eq n) ran
    · exact setresuidPiece held call inv mi child outside selected pending (BitVec.eq_of_toNat_eq n) ran
    · exact setresgidPiece held call inv mi child outside selected pending (BitVec.eq_of_toNat_eq n) ran
    · exact exitGroupPiece held call inv mi child outside selected pending (BitVec.eq_of_toNat_eq n) ran
    · exact prlimitPiece held call inv mi child outside selected pending (BitVec.eq_of_toNat_eq n) ran
  · obtain ⟨init, initFound, fit⟩ := fit_at held inv mi child selected
    exact exit_quiet fit (Ready.of_lone (KernelFrame.loneChild mi found child) selected) done

/-- Piece I: the accepted retry of a child's blocked call. -/
theorem gate_child_resume (held : Pid1HoldsSockets) : GateChildResume :=
  Sub.PhaseWindows.resume_piece fatal_calm dispatch_calm fit_at held

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
