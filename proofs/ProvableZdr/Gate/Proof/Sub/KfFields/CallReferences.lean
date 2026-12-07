import ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
import ProvableZdr.Gate.Proof.Machine.Extra.RetryReferenceStep

namespace ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Extra.KernelStop

private theorem session_of_file {sending : Bool} {old : Wait} {file}
    (lookup : transferFile? sending old = some file) : ∃ it : SocketTransfer, it.file = file ∧
      (old = .socket (.vsock (.receive it)) ∨ old = .socket (.vsock (.send it))) := by
  cases old <;> try cases lookup
  case socket w =>
    cases w <;> try cases lookup
    rename_i v
    cases v <;> cases sending <;> simp_all [transferFile?]

/-- Reblocking PID 1 preserves the issuing entry, held file and VSOCK direction
through the actual retry. Passive tasks and their slots use the shared kernel frame. -/
theorem resume_of_live_phase {s u es tid answers} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) (fork : ForkPipeStatuses u)
    (recorded : tid = pid1 → ∀ t e, u.external.task? pid1 = some t → t.phase ≠ .syscall e)
    (live : ∀ t e w fd, u.external.task? pid1 = some t → t.phase = .blocked e w →
      Engine.syscallNumber e.context = 1 → w.references.head? = some fd →
      (u.external.openFiles.openFiles.get? fd).isSome = true) : Pid1CallFds u := by
  refine resume_of_rows mi step fork recorded ?_ live ?_
  · rintro rfl t e wait file found blocked nr head
    obtain ⟨g,m,actor,saved,old,pre,post,prior,before,history,trace,around⟩ := (KernelFrame.resume mi step).trace
    obtain rfl := (history.self t found).2.2.1 e (.inl ⟨wait,blocked⟩)
    have refs := pid1_retry_references mi prior before step found blocked
    exact ⟨old,⟨actor,prior,before⟩,refs.1.trans head⟩
  · rintro rfl t e it found (recv | send)
    all_goals obtain ⟨g,m,actor,saved,old,pre,post,prior,before,history,trace,around⟩ := (KernelFrame.resume mi step).trace
    · have eq := (pid1_retry_references mi prior before step found recv).2 false
      obtain ⟨origin,same,kind⟩ := session_of_file eq
      exact same ▸ mi.fds.blockedSession prior (kind.imp (fun h => before.trans (congrArg _ h)) (fun h => before.trans (congrArg _ h)))
    · have eq := (pid1_retry_references mi prior before step found send).2 true
      obtain ⟨origin,same,kind⟩ := session_of_file eq
      exact same ▸ mi.fds.blockedSession prior (kind.imp (fun h => before.trans (congrArg _ h)) (fun h => before.trans (congrArg _ h)))

end ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
