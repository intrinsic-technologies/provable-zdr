import ProvableZdr.Gate.TraceProofs.ReplyDispatch
import ProvableZdr.Gate.TraceProofs.RegularReadPair

/-! Replay a regular-file read from an admitted joint reply, including partial copies. -/

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- Invert dispatch on a pending, unfiltered call. Every accepted reply ran its
handler and passed the joint kernel's restartable-sequence area guard. -/
theorem PendingEntry.accepted {j u tid t e answers events}
    (site : PendingEntry j tid t e) (actual : Engine.step P j (.reply answers) = .next u events) :
    ∃ result, Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok result ∧ Rseq.areasKept j.external result.kernel = true := by
  obtain ⟨ref,pending,task,entry⟩ := pendingSyscall?_of site.current site.found site.phase
  simp only [Engine.step,site.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,Engine.seccompVerdict,task,site.filters,entry,syscallNumber_eq] at actual
  cases ran : Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) with
  | error stop => rw [ran] at actual; cases stop <;> contradiction
  | ok result =>
    rw [ran] at actual
    refine ⟨_,rfl,?_⟩
    by_cases kept : Rseq.areasKept j.external result.kernel = true
    · exact kept
    · simp only [Engine.completeSyscall,Rseq.guardTransition,kept] at actual
      contradiction

/-- The kernel after a read changes only the open-file table and the backing store. -/
theorem ReadChoiceView.after_shape {k table} {file : Read.FileTarget.Context k table} {choice : ReadChoiceView}
    {u : KernelData} (h : u = choice.after file u.backing) :
    ∃ files, u = {k with openFiles := files, backing := u.backing} := by
  cases choice with
  | failed => exact ⟨k.openFiles, by rw [h]; rfl⟩
  | transferred => exact ⟨_, by rw [h]; rfl⟩
  | stopped n =>
    by_cases zero : n = 0
    · refine ⟨k.openFiles, ?_⟩
      rw [h]; simp only [ReadChoiceView.after, zero, ↓reduceIte]
    · rw [h]; simp only [ReadChoiceView.after, zero, ↓reduceIte]; exact ⟨_, rfl⟩

end ProvableZdr.Gate.FrameProofs
