import ProvableZdr.Gate.Contracts.Launch.StatusHandler
import ProvableZdr.Gate.Proof.Sub.KfProvenance.MarkerCopy
import ProvableZdr.Gate.LinuxLemmas.PipeRead

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- The actual scatter of a scalar read and the memory retained after the pipe notifications. -/
def StatusCopy (start : Context) (last : KernelData) (id : PipeId) (addr : BitVec 64) (len : Nat) : Prop :=
  ∃ q copied sc, start.kernel.pipe? id = some q ∧ 0 < copied ∧
    (Contracts.Sink.scatterRead [⟨addr.toNat, len⟩] (q.peek len)).run start = .ok (copied, sc) ∧
    last.spaces = sc.kernel.spaces ∧ last.backing = sc.kernel.backing

private theorem copied_pos {q : LinuxUser.Pipe} {len copied : Nat}
    (value : (1 : BitVec 64) = (if q.consumedLength len copied == 0 then Errno.EFAULT.result
      else BitVec.ofNat 64 (q.consumedLength len copied))) : 0 < copied := by
  have bound := Contracts.Sink.consumedLength_bounds q len copied
  have used : q.consumedLength len copied ≠ 0 := by
    intro noneUsed
    rw [noneUsed] at value
    exact (by decide : (1 : BitVec 64) ≠ Errno.EFAULT.result) value
  omega

set_option quotPrecheck false
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
local notation "GetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf

/-- Task selection and driver release do not change the copied memory on a
returning scalar pipe pass. -/
structure StatusCopyFrame (start last : Context) (id : PipeId) (addr : BitVec 64) (len : Nat) : Prop where
  copy : StatusCopy start last.kernel id addr len
  tasks : last.kernel.tasks = start.kernel.tasks
  current : last.kernel.current = start.kernel.current
  noKvm : LinuxUserProofs.VM.NoKvm start.kernel → LinuxUserProofs.VM.NoKvm last.kernel

private theorem statusCopy_pass {ctx last : Context} {fd file id len first} {addr : BitVec 64}
    {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (ran : (Pass fd file id [⟨addr.toNat, len⟩] len first).run ctx = .ok (.returns 1, last)) :
    StatusCopyFrame ctx last id addr len := by
  have nonempty : q.isEmpty = false := by
    cases emp : q.isEmpty with
    | false => rfl
    | true => exact ((privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler
        ProvableZdr.Gate.Proof.MarkerHistory.empty_pass) found emp ran).elim
  rw [LinuxLemmas.PipeRead.readPass_eq] at ran
  change ((PipeOf id >>= _).run ctx) = _ at ran
  rw [StateT.run_bind, (privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler
    ProvableZdr.Gate.Proof.MarkerHistory.pipe_found) ctx found] at ran
  change ((if q.isEmpty then _ else _ : SysM Outcome).run ctx) = _ at ran
  simp only [nonempty, Bool.false_eq_true, ite_false, StateT.run_bind] at ran
  cases sc : (Contracts.Sink.scatterRead [⟨addr.toNat, len⟩] (q.peek len)).run ctx with
  | error err => rw [sc] at ran; contradiction
  | ok pair =>
    obtain ⟨copied, after⟩ := pair
    rw [sc] at ran
    let used := q.consumedLength len copied
    let rem := q.consume used
    let saved := {after with kernel.pipes := after.kernel.pipes.insert id rem}
    change ((if q.isFull && decide (rem.buffers.length < q.buffers.length)
      then _ else _ : SysM Outcome).run saved) = _ at ran
    let woke := {saved with kernel := saved.kernel.notifyPipeWriters id (Poll.writableMask.setWidth 32)}
    split at ran <;>
      change ((if !first && !rem.isEmpty then _ else _ : SysM Outcome).run _) = _ at ran <;>
      split at ran
    all_goals
      obtain ⟨value, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      have positive := copied_pos (Outcome.returns.inj value).symm
      obtain ⟨_, _, store⟩ := HandlerWalks.positive_scalar_copy
        (show (q.peek len).length ≤ len by simp [LinuxUser.Pipe.peek, Nat.min_le_left]) positive sc
      have kept := (Contracts.Attempt.copyToUser_frame store).1
      refine ⟨⟨q, copied, after, found, positive, sc, rfl, rfl⟩, kept.tasks, kept.current, ?_⟩
      intro clean
      have stored : LinuxUserProofs.VM.NoKvm saved.kernel :=
        ⟨fun i f h => clean.files i f (kept.openFiles ▸ h), kept.kvm ▸ clean.vms⟩
      have woken : LinuxUserProofs.VM.NoKvm woke.kernel := LinuxUserProofs.VM.noKvm_mapEpolls stored _
      first
      | exact stored
      | exact woken
      | exact LinuxUserProofs.VM.noKvm_mapEpolls (k := saved.kernel) stored _
      | exact LinuxUserProofs.VM.noKvm_mapEpolls (k := woke.kernel) woken _

/-- Issuing a scalar read which returns one byte identifies its physical source and copy. -/
theorem statusFrame_issued {ctx last : Context} {fd file id addr count}
    (ran : (Syscalls.Pipe.read fd file id addr count).run ctx = .ok (.returns 1, last)) :
    StatusCopyFrame ctx last id addr (min count.toNat Files.maxRwCount) := by
  obtain ⟨q, found, nonempty, _⟩ := MarkerHistory.issued_status_read ran
  have pos : min count.toNat Files.maxRwCount ≠ 0 := by
    intro zero
    change (if min count.toNat Files.maxRwCount == 0 then pure (Outcome.returns 0)
      else _ : SysM Outcome).run ctx = _ at ran
    rw [zero] at ran
    cases ran
  change (if min count.toNat Files.maxRwCount == 0 then pure (Outcome.returns 0)
    else (PipeOf id >>= _)).run ctx = _ at ran
  rw [ite_eq_right (by simpa only [beq_iff_eq] using pos), StateT.run_bind,
    (privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_found) ctx found] at ran
  simp only [Except.bind, Bind.bind,
    nonempty, Bool.false_and, Bool.false_eq_true, ite_false] at ran
  exact statusCopy_pass found ran

/-- The resumed scalar read uses the retained description and copies from the same pipe head. -/
theorem statusFrame_resumed {ctx last : Context} {fd file id len} {addr : BitVec 64}
    (held : ctx.kernel.openFiles.openFiles.get? fd = some file) (target : file.target = .pipe id)
    (ran : (Syscalls.Pipe.resumeRead fd [⟨addr.toNat, len⟩] len).run ctx = .ok (.returns 1, last)) :
    StatusCopyFrame ctx last id addr len := by
  obtain ⟨q, _, found, _⟩ := MarkerHistory.resumed_status_read held target ran
  have opened : (GetPipe fd).run ctx = .ok ((file, id), ctx) := by
    change ((do let some f := (← get).kernel.openFiles.openFiles.get? fd | throw .heldOpenFileMissing
                match f.target.testPipe with
                | .is n => return (f,n)
                | .isNot | .unknown => throw (.invariant "the open description a blocked pipe call waits on is not a pipe")
              : SysM (OpenFile × PipeId)).run ctx) = _
    simp only [StateT.run_bind, StateT.run_get, pure_bind, held, target]
    rfl
  change ((GetPipe fd >>= _).run ctx) = _ at ran
  rw [StateT.run_bind, opened] at ran
  change (Pass fd file id [⟨addr.toNat, len⟩] len false).run ctx = _ at ran
  exact statusCopy_pass found ran

theorem statusCopy_resumed {ctx last : Context} {fd file id len} {addr : BitVec 64}
    (held : ctx.kernel.openFiles.openFiles.get? fd = some file) (target : file.target = .pipe id)
    (ran : (Syscalls.Pipe.resumeRead fd [⟨addr.toNat, len⟩] len).run ctx = .ok (.returns 1, last)) :
    StatusCopy ctx last.kernel id addr len :=
  (statusFrame_resumed held target ran).copy

end ProvableZdr.Gate.Proof.Sub.KfProvenance
