import ProvableZdr.Gate.Contracts.Wire.ReadResumeStep

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs
open LinuxUser.Syscalls.Files

/-- PID 1 either saves the same receive again, or parks its signed return value
with every reported byte readable in its address space. -/
def ReadResumeResult (args : Read.Arguments) (entry : SyscallEntry) (it : SocketTransfer)
    (k : KernelData) : Prop :=
  ∃ t, k.task? pid1 = some t ∧ (t.phase = .blocked entry (.socket (.vsock (.receive it))) ∨
    ∃ v, t.phase = .parked (entry.complete v) ∧ v.toInt.toNat ≤ args.count.toNat ∧
      ReadablePrefix k t.space args.buffer.toNat v.toInt.toNat)

/-- Classify an accepted read-resume step using the scalar iterator saved by
the original read and the connected socket observed at this resume. -/
theorem read_resume_step {ctx last : Context} {task entry it id sock peer q z}
    {args : Read.Arguments} {file flags}
    (found : ctx.kernel.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (away : ctx.kernel.current ≠ some pid1) (quiet : task.signalPending = false)
    (shape : it = Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount))
    (range : args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit)
    (retained : DescriptorRetains ctx.kernel it.file) (noKvm : VM.NoKvm ctx.kernel)
    (conn : Connected {ctx with kernel := resumeKernel ctx.kernel task entry} it id sock peer q)
    (step : (resumeStep pid1).run ctx = .ok (z,last)) :
    last.events = ctx.events ∧ VM.NoKvm last.kernel ∧ ReadResumeResult args entry it last.kernel := by
  obtain ⟨normal,out,raw,handler⟩ := resume_step_receive found blocked away quiet step
  have events := resume_receive_events it false handler
  obtain ⟨⟨⟨bound,_⟩,back⟩,frame⟩ := resume_receive_kernel_checked conn false handler
  let issuing : LinuxUser.Task := {task with phase := .syscall entry}
  have issued : (resumeKernel ctx.kernel task entry).task? pid1 = some issuing := by
    simp [resumeKernel,issuing,task?_setTask]
  cases frame with
  | @returned v tables =>
    obtain ⟨t,present,parked,space,after,spaces,_,opens,kvm⟩ :=
      resume_step_read_return found blocked away normal quiet retained handler tables step
    refine ⟨after.trans events,Attempt.noKvm_of_tables noKvm opens kvm,t,present,.inr ⟨v,parked,?_,?_⟩⟩
    · obtain ⟨w,eq,small⟩ := bound.resolve_left (by intro miss; cases miss)
      cases eq
      exact Nat.le_trans small (by simpa [shape,Socket.Stream.scalar] using Nat.min_le_left args.count.toNat maxRwCount)
    · obtain ⟨_,pages⟩ := back v rfl
      have cursor : ScalarQueueCursor it (resumeKernel ctx.kernel task entry) args.buffer.toNat issuing := by
        rw [shape]
        refine ⟨?_,rfl,?_,fun i hi => nomatch hi⟩
        · change (some pid1).bind (resumeKernel ctx.kernel task entry).task? = _
          exact issued
        · change args.buffer.toNat + 0 + min args.count.toNat maxRwCount ≤ _
          omega
      simpa only [ReadablePrefix,MappedRead,KernelData.space?,space,spaces,issuing] using
        pages _ _ cursor
  | @blocked tid t en selected present phase written =>
    have tidEq : tid = pid1 := Option.some.inj selected.symm
    subst tid
    cases Option.some.inj (present.symm.trans issued)
    cases Task.Phase.syscall.inj phase
    let suspended : LinuxUser.Task := {issuing with phase := .blocked entry (.socket (.vsock (.receive it)))}
    have lookup : raw.kernel.task? pid1 = some suspended := by rw [written]; simp [task?_setTask,suspended]
    have same := resume_step_read_block found blocked away normal quiet handler (written ▸ rfl) lookup
      (show suspended.phase = _ from rfl) step
    rw [same]
    exact ⟨events,Attempt.noKvm_of_tables noKvm (written ▸ rfl) (written ▸ rfl),suspended,lookup,.inl rfl⟩

end ProvableZdr.Gate.Contracts.Wire
