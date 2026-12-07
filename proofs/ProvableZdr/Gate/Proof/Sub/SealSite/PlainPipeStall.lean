import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeEffect
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWPipe

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files Contracts

/-- A read that parks or returns EINTR preserves every queue and observable byte. -/
def ReadStallFrame (k u : KernelData) (result : Option Int) : Prop :=
  result = none ∨ result = some (-4) →
    (∀ sink, pipeContent u sink = pipeContent k sink) ∧ ∀ a, gateByteData u a = gateByteData k a

theorem ReadStallFrame.refl (k : KernelData) (result : Option Int) : ReadStallFrame k k result :=
  fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

theorem NonemptyCopy.stall {k u : KernelData} {id q addr len out}
    (body : NonemptyCopy k u id q addr len out) (small : len < 2^63) :
    ReadStallFrame k u (readResult out) := by
  obtain ⟨copied,used,mid,fit,_,le,_,_,_,_,_,_,val⟩ := body
  rw [val]
  intro parked
  by_cases zero : used = 0
  · rw [ite_eq_left zero] at parked
    change some Errno.EFAULT.result.toInt = none ∨ some Errno.EFAULT.result.toInt = some (-4) at parked
    exact (by decide : ¬(some Errno.EFAULT.result.toInt = none ∨ some Errno.EFAULT.result.toInt = some (-4))) parked |>.elim
  · rw [ite_eq_right zero] at parked
    have nat : (BitVec.ofNat 64 used).toNat = used := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rcases parked with parked | parked
    · contradiction
    · have impossible := Option.some.inj parked
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [nat]; omega),nat] at impossible
      omega

private theorem EmptyRead.stall {k u : KernelData} {id q out}
    (body : EmptyRead k u id q out) (found : k.pipe? id = some q)
    (others : ∀ sink, sink ≠ id → u.pipe? sink = k.pipe? sink) :
    ReadStallFrame k u (readResult out) := by
  intro _
  refine ⟨?_,body.2.2.1⟩
  intro sink
  by_cases own : sink = id
  · subst sink; simp only [pipeContent,found,body.2.1]
  · simp only [pipeContent,others sink own]

theorem pipeStall_issue {ctx final : Context} {out : Syscalls.Outcome} {id : PipeId} {q : LinuxUser.Pipe}
    (current : ctx.kernel.current = some pid1) (found : ctx.kernel.pipe? id = some q)
    (file : OpenFileId) (opened : OpenFile) (addr count : BitVec 64)
    (positive : min count.toNat maxRwCount ≠ 0)
    (range : addr.toNat + min count.toNat maxRwCount ≤ AddressSpace.userAddressLimit)
    (ran : (Syscalls.Pipe.read file opened id addr count).run ctx = .ok (out,final)) :
    ReadStallFrame ctx.kernel final.kernel (readResult out) := by
  cases empty : q.isEmpty with
  | false =>
    exact (nonemptyCopy_issue found empty _ _ _ _ positive range ran).stall
      (Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by decide : maxRwCount < 2^63))
  | true =>
    exact (emptyRead_issue current found empty _ _ _ _ positive ran).stall found
      (fun sink => (KfFields.SinkRWPipe.pipeRead_sink sink _ _ _ _ _ ran).1)

theorem pipeStall_retry {ctx final : Context} {out : Syscalls.Outcome} {file opened id}
    (atFile : ctx.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    {q : LinuxUser.Pipe} (current : ctx.kernel.current = some pid1)
    (found : ctx.kernel.pipe? id = some q) (addr len : Nat)
    (range : addr + len ≤ AddressSpace.userAddressLimit) (small : len < 2^63)
    (ran : (Syscalls.Pipe.resumeRead file [⟨addr,len⟩] len).run ctx = .ok (out,final)) :
    ReadStallFrame ctx.kernel final.kernel (readResult out) := by
  cases empty : q.isEmpty with
  | false => exact (nonemptyCopy_retry atFile target found empty _ _ range ran).stall small
  | true =>
    apply (emptyRead_retry atFile target current found empty _ _ ran).stall found
    unfold Syscalls.Pipe.resumeRead at ran
    rw [StateT.run_bind,Extra.KernelStop.held_pipe_run atFile target] at ran
    exact fun sink => (KfFields.SinkRWPipe.readPass_sink sink file opened id [⟨addr,len⟩] len false ran).1

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
