import ProvableZdr.Gate.Contracts.Wire.ReadResumeResult
import ProvableZdr.Gate.Proof.ReplyResult

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs
open LinuxUser.Syscalls.Files

private theorem driver_completion {ctx last : Context} {z task} {post : KernelData → Prop}
    (found : ctx.kernel.task? pid1 = some task)
    (classify : ∀ {v mid}, (resumeStep pid1).run ctx = .ok (v,mid) →
      mid.events = ctx.events ∧ VM.NoKvm mid.kernel ∧ post mid.kernel)
    (finish : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run ctx = .ok (z,last)) :
    last.events = ctx.events ∧ post last.kernel := by
  unfold withDriverReleaseOnCompletion at finish
  simp only [StateT.run_bind,StateT.run_get,pure_bind,found] at finish
  cases step : (resumeStep pid1).run ctx with
  | error why => rw [step] at finish; contradiction
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    obtain ⟨events,noKvm,after⟩ := classify step
    have skip : (Driver.releaseUnheld task.space).run mid = .ok ((),mid) :=
      VM.releaseUnheld_run_of_allKvmReferenced _ _ noKvm.allKvmReferenced
    rw [step] at finish
    simp only [ok_bind] at finish
    split at finish
    · simp only [StateT.run_bind,skip,ok_bind,StateT.run_pure] at finish
      cases finish; exact ⟨events,after⟩
    · cases finish; exact ⟨events,after⟩

private theorem growing_completion {pre post : KernelData → Prop} {ctx last : Context} {z}
    (assumed : pre ctx.kernel)
    (grow : ∀ k id start count perm kind, pre k → pre (StackGrowth.grow k id start count perm kind))
    (classify : ∀ {src v after}, pre src.kernel →
      (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run src = .ok (v,after) →
      after.events = src.events ∧ post after.kernel)
    (ran : (Syscalls.resume pid1).run ctx = .ok (z,last)) : last.events = ctx.events ∧ post last.kernel := by
  unfold Syscalls.resume growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize kEq : ctx.kernel = k at assumed ran
  generalize aEq : ctx.answers = answers at ran
  clear fuelEq kEq aEq
  induction fuel generalizing k answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran <;> try contradiction
      exact ih _ (grow _ _ _ _ _ _ assumed) _ ran
    · rename_i val mid body
      cases ran
      exact classify (after := mid) (src := {ctx with kernel := k, answers := answers, failedGrowths := some []}) assumed body
    · contradiction

/-- A scalar receive's classification survives every growth retry and driver
sweep in the actual PID-1 resume packet. -/
theorem read_resume_dispatch {k task entry it id sock peer q r answers cpu}
    {args : Read.Arguments} {file flags}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (away : k.current ≠ some pid1) (quiet : task.signalPending = false)
    (shape : it = Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount))
    (range : args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit)
    (retained : DescriptorRetains k it.file) (noKvm : VM.NoKvm k)
    (conn : Connected ⟨resumeKernel k task entry,answers,[],none,cpu⟩ it id sock peer q)
    (run : Syscalls.run k answers (Syscalls.resume pid1) cpu = .ok r) :
    r.events = [] ∧ ReadResumeResult args entry it r.kernel := by
  let pre (src : KernelData) := src.task? pid1 = some task ∧ src.current ≠ some pid1 ∧
    DescriptorRetains src it.file ∧ VM.NoKvm src ∧
    Connected ⟨resumeKernel src task entry,answers,[],none,cpu⟩ it id sock peer q
  obtain ⟨v,last,packet,kernel⟩ := Attempt.syscalls_run_ok run
  have result := growing_completion (pre := pre) (post := ReadResumeResult args entry it)
    (ctx := ⟨k,answers,[],none,cpu⟩) ⟨found,away,retained,noKvm,conn⟩ (by
      intro src id start count perm kind before
      unfold StackGrowth.grow
      split <;> exact ⟨before.1,before.2.1,before.2.2.1,Attempt.noKvm_of_tables before.2.2.2.1 rfl rfl,
        before.2.2.2.2.file,before.2.2.2.2.socket,before.2.2.2.2.connection⟩) (by
      intro src value mid before finished
      obtain ⟨lookup,off,held,kvm,stream⟩ := before
      apply driver_completion lookup _ finished
      intro n after step
      exact read_resume_step lookup blocked off quiet shape range held kvm
        ⟨stream.file,stream.socket,stream.connection⟩ step) packet
  have events : r.events = last.events := by
    unfold Syscalls.run runOutcome at run
    rw [StateT.run_map,packet] at run
    simp only [bind,Except.bind,Functor.map,Except.map] at run
    split at run <;> cases run <;> rfl
  exact ⟨events.trans result.1,kernel ▸ result.2⟩

end ProvableZdr.Gate.Contracts.Wire
