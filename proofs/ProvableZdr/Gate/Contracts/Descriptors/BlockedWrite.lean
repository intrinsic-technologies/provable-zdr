import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Contracts.Reply.ForwardDescriptor

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser Syscalls LinuxUserProofs

/-- Freeze the held OFD of the selected blocked write. A PID-1 pending lookup
at the same state would contradict the blocked task's actual phase. -/
theorem WriteFdView.of_blocked {s : KernelState} {task wait entry ofd target}
    (taskAt : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait)
    (held : wait.references.head? = some ofd)
    (opened : ∃ f, s.external.openFiles.openFiles.get? ofd = some f ∧ f.target = target)
    (number : DescriptorNumber) : WriteFdView s entry number ofd target := by
  refine ⟨opened,?_,?_⟩
  · intro t found pending
    cases Option.some.inj (taskAt.symm.trans found)
    rw [phase] at pending
    contradiction
  · intro t reason found blocked
    cases Option.some.inj (taskAt.symm.trans found)
    cases Task.Phase.blocked.inj (phase.symm.trans blocked) |>.2
    exact held

/-- A completed blocked syscall retains the pipe reference in PID 1's actual
task, including the rseq refresh on a descheduling completion. -/
theorem completed_pipe_wait {s u : KernelState} {result : Syscalls.Result} {es ofd}
    (blocked : result.outcome = Syscalls.Outcome.blocked)
    (handled : PipeResult ofd result.kernel .blocked)
    (done : Engine.completeSyscall P s pid1 result = .next u es) :
    ∃ task entry reason, u.external.task? pid1 = some task ∧
      task.phase = .blocked entry reason ∧ PipeWriteWait ofd reason := by
  cases handled with
  | @blocked tid task entry reason cur found phase wait =>
    unfold Engine.completeSyscall Rseq.guardTransition at done
    split at done
    case isFalse => contradiction
    simp only [blocked] at done
    split at done
    · rename_i ok
      have selected := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
      cases Option.some.inj (cur.symm.trans selected)
      cases done
      exact ⟨_,_,_,found,phase,wait⟩
    · split at done
      · split at done
        · contradiction
        · rename_i active
          have selected : result.kernel.current = some pid1 := by simpa [bne_iff_ne] using active
          cases Option.some.inj (cur.symm.trans selected)
          cases done
          refine ⟨_,_,_,?_,show (Rseq.scheduleRefresh _).phase = _ from phase,wait⟩
          unfold Rseq.scheduleRefreshFor KernelData.modifyTask KernelData.task?
          unfold KernelData.task? at found
          simp only [Std.TreeMap.get?_eq_getElem?] at found ⊢
          simp [Std.TreeMap.getElem?_modify,found]
      · contradiction

/-- The first blocked VFS dispatch holds its selected OFD after Linux applies
the result to the scheduler. -/
theorem blocked_pipe_reply {s u : KernelState} {result : Syscalls.Result} {es table raw answers id}
    (d : Files.DescriptorContext s.external table)
    (fd : (raw.arg1.setWidth 32).toNat = d.descriptor)
    (files : s.external.currentFileTable? = some table) (pipe : d.openFile.target = .pipe id)
    (dispatch : Syscalls.execute s.external 1 raw answers (Engine.cpuInfo P) = .ok result)
    (blocked : result.outcome = .blocked)
    (completed : Engine.completeSyscall P s pid1 result = .next u es) :
    ∃ task entry wait, u.external.task? pid1 = some task ∧ task.phase = .blocked entry wait ∧
      PipeWriteWait d.entry.openFileId wait :=
  completed_pipe_wait blocked (blocked_pipe_dispatch d fd files pipe dispatch blocked) completed

end ProvableZdr.Gate.Contracts.Reply
