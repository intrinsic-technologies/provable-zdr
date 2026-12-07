import ProvableZdr.Gate.Contracts.Launch.MarkerReadSource
import ProvableZdr.Gate.Contracts.Launch.MarkerReadHandler
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof.MarkerHistory
open LinuxUser LinuxUser.Syscalls

set_option quotPrecheck false
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
local notation "GetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private theorem pipe_found (ctx : Context) {id p} (found : ctx.kernel.pipe? id = some p) :
    (PipeOf id).run ctx = .ok (p,ctx) := by
  change ((do let some q := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
              return q : SysM LinuxUser.Pipe).run ctx) = _
  simp only [StateT.run_bind,StateT.run_get,pure_bind,found]
  rfl

private theorem pipe_absent (ctx : Context) {id} (absent : ctx.kernel.pipe? id = none) :
    (PipeOf id).run ctx = .error (.gap "pipe target is absent") := by
  change ((do let some q := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
              return q : SysM LinuxUser.Pipe).run ctx) = _
  simp only [StateT.run_bind,StateT.run_get,pure_bind,absent]
  rfl

private theorem block_not_one {ctx final : Context} (w : Wait) :
    (block w).run ctx ≠ .ok (.returns 1,final) := by
  unfold block
  rw [StateT.run_bind]
  cases entry : getSyscallEntry.run ctx with
  | error => intro eq; cases eq
  | ok pair =>
    obtain ⟨_,mid⟩ := pair
    rw [ok_bind,StateT.run_bind]
    generalize (modifyCurrentTask _).run mid = next
    cases next with
    | error => intro eq; cases eq
    | ok pair => obtain ⟨_,_⟩ := pair; intro h; cases h

private theorem empty_pass {ctx final : Context} {id p} {file opened buffers count first}
    (found : ctx.kernel.pipe? id = some p) (empty : p.isEmpty = true) :
    (Pass file opened id buffers count first).run ctx ≠ .ok (.returns 1,final) := by
  change ((PipeOf id >>= _).run ctx) ≠ _
  rw [StateT.run_bind,pipe_found ctx found,ok_bind]
  simp only [empty,ite_true,StateT.run_bind,StateT.run_get,pure_bind]
  cases has : ctx.kernel.pipeHasWriter id with
  | false => intro eq; cases eq
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    split
    · intro h; cases h
    · apply block_not_one

/-- Invert a positive scalar read on the status pipe. A missing pipe, EOF,
a nonblocking failure and an outstanding blocked read cannot produce this return. -/
theorem issued_status_read {ctx final : Context} {file opened id addr count}
    (ran : (Syscalls.Pipe.read file opened id addr count).run ctx = .ok (.returns 1,final)) :
    ∃ p, ctx.kernel.pipe? id = some p ∧ p.isEmpty = false ∧ ∃ byte, p.peek 1 = [byte] := by
  let len := min count.toNat Files.maxRwCount
  have nonzero : len ≠ 0 := by
    intro zero
    change (if len == 0 then pure (Outcome.returns 0) else (PipeOf id >>= _)).run ctx = _ at ran
    rw [zero] at ran
    cases ran
  have original := ran
  change (if len == 0 then pure (Outcome.returns 0) else (PipeOf id >>= _)).run ctx = _ at ran
  simp only [beq_iff_eq,nonzero,ite_false,StateT.run_bind] at ran
  cases found : ctx.kernel.pipe? id with
  | none => rw [pipe_absent ctx found] at ran; contradiction
  | some p =>
    rw [pipe_found ctx found,ok_bind] at ran
    have nonempty : p.isEmpty = false := by
      cases empty : p.isEmpty with
      | false => rfl
      | true =>
        simp only [empty,StateT.run_get,pure_bind] at ran
        split at ran
        · cases ran
        · exact (empty_pass found empty ran).elim
    refine ⟨p,rfl,nonempty,?_⟩
    by_cases one : count = 1
    · subst count
      obtain ⟨b,_,_,peek,_⟩ := status_read_peek_scatter found nonempty original
      exact ⟨b,peek⟩
    obtain ⟨copied,sc,scatter,result,_⟩ :=
      Contracts.Sink.read_nonempty found nonempty file opened addr count nonzero original
    cases contents : p.buffers.flatMap LinuxUser.Pipe.Buffer.bytes with
    | cons b bs => exact ⟨b,by simp [Pipe.peek,contents]⟩
    | nil =>
      simp only [Pipe.peek,contents,List.take_nil] at scatter
      have zero := Contracts.Sink.scatterRead_nil scatter
      subst zero
      have bound := Contracts.Sink.consumedLength_bounds p len 0
      have used : p.consumedLength len 0 = 0 := by omega
      change Outcome.returns 1 = .returns (if p.consumedLength len 0 == 0 then _ else _) at result
      rw [used] at result
      exact (by decide : (1 : BitVec 64) ≠ Errno.EFAULT.result) (Outcome.returns.inj result) |>.elim

private theorem pass_head {ctx final : Context} {id p} {fd file buffers count first}
    (found : ctx.kernel.pipe? id = some p)
    (ran : (Pass fd file id buffers count first).run ctx = .ok (.returns 1,final)) :
    ∃ b, p.peek 1 = [b] := by
  cases contents : p.buffers.flatMap LinuxUser.Pipe.Buffer.bytes with
  | cons b bs => exact ⟨b,by simp [Pipe.peek,contents]⟩
  | nil =>
    have nonempty : p.isEmpty = false := by
      cases empty : p.isEmpty with
      | false => rfl
      | true => exact (empty_pass found empty ran).elim
    change ((PipeOf id >>= _).run ctx) = _ at ran
    rw [StateT.run_bind,pipe_found ctx found,ok_bind] at ran
    have nothing : p.peek count = [] := by simp [Pipe.peek,contents]
    simp only [nonempty,Bool.false_eq_true,ite_false,nothing] at ran
    have noneUsed : p.consumedLength count 0 = 0 := by
      have := Contracts.Sink.consumedLength_bounds p count 0
      omega
    simp only [StateT.run_bind] at ran
    cases rc : readCount.run ctx with
    | error err =>
      rw [rc] at ran
      contradiction
    | ok pair =>
    obtain ⟨n, c1⟩ := pair
    rw [rc,ok_bind] at ran
    cases sc : (Files.scatterWithCount buffers [] n).run c1 with
    | error err =>
      rw [Contracts.Sink.discard_run_error sc] at ran
      contradiction
    | ok pair =>
    obtain ⟨ended, c2⟩ := pair
    rw [Contracts.Sink.discard_run sc,ok_bind] at ran
    dsimp only at ran
    by_cases bounded : n ≤ (p.peek count).length
    case neg =>
      rw [Contracts.Sink.ofCount_run_over bounded] at ran
      contradiction
    have n0 : n = 0 := by
      rw [nothing] at bounded
      exact Nat.le_zero.mp bounded
    subst n0
    rw [Contracts.Sink.ofCount_run bounded,ok_bind] at ran
    simp only [StateT.run_bind,ok_bind,noneUsed] at ran
    split at ran <;> split at ran <;> cases ran

/-- On resume the held open-file description resolves the pipe before any
bytes are consumed. The return supplies a real head byte for any read capacity. -/
theorem resumed_status_read {ctx final : Context} {fd file id buffers count}
    (held : ctx.kernel.openFiles.openFiles.get? fd = some file) (target : file.target = .pipe id)
    (ran : (Syscalls.Pipe.resumeRead fd buffers count).run ctx = .ok (.returns 1,final)) :
    ∃ p b, ctx.kernel.pipe? id = some p ∧ p.peek 1 = [b] := by
  have opened : (GetPipe fd).run ctx = .ok ((file,id),ctx) := by
    change ((do let some f := (← get).kernel.openFiles.openFiles.get? fd | throw .heldOpenFileMissing
                match f.target.testPipe with
                | .is n => return (f,n)
                | .isNot | .unknown => throw (.invariant "the open description a blocked pipe call waits on is not a pipe")
              : SysM (OpenFile × PipeId)).run ctx) = _
    simp only [StateT.run_bind,StateT.run_get,pure_bind,held,target]
    rfl
  change ((GetPipe fd >>= _).run ctx) = _ at ran
  rw [StateT.run_bind,opened,ok_bind] at ran
  change (Pass fd file id buffers count false).run ctx = _ at ran
  cases found : ctx.kernel.pipe? id with
  | none =>
    change ((PipeOf id >>= _).run ctx) = _ at ran
    rw [StateT.run_bind,pipe_absent ctx found] at ran
    contradiction
  | some p =>
    obtain ⟨b,peek⟩ := pass_head found ran
    exact ⟨p,b,rfl,peek⟩

end ProvableZdr.Gate.Proof.MarkerHistory
