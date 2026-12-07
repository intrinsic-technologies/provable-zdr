import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeStorage

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts LinuxUserProofs

set_option quotPrecheck false in
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
set_option quotPrecheck false in
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf

/-- EOF and EAGAIN keep the kernel. A blocked reader changes its task phase and
keeps the pipe and all of PID 1's observed memory. -/
def EmptyRead (k u : KernelData) (id : PipeId) (q : LinuxUser.Pipe) (out : Syscalls.Outcome) : Prop :=
  q.buffers = [] ∧ u.pipe? id = some q ∧
    (∀ a, gateByteData u a = gateByteData k a) ∧
    ((out = .returns 0 ∧ k.pipeHasWriter id = false) ∨ out = .returns Errno.EAGAIN.result ∨ out = .blocked)

private theorem ok_bind' {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

theorem emptyRead_pass {ctx final : Context} {out : Syscalls.Outcome} {id : PipeId} {q : LinuxUser.Pipe}
    (current : ctx.kernel.current = some pid1) (found : ctx.kernel.pipe? id = some q)
    (empty : q.isEmpty = true) (file : OpenFileId) (opened : OpenFile) (addr len : Nat) (first : Bool)
    (ran : (ReadPass file opened id [⟨addr,len⟩] len first).run ctx = .ok (out,final)) :
    EmptyRead ctx.kernel final.kernel id q out := by
  have nil : q.buffers = [] := List.isEmpty_iff.mp empty
  change (PipeOf id >>= _).run ctx = _ at ran
  rw [StateT.run_bind,Extra.KernelStop.pipe_lookup_run found,ok_bind'] at ran
  simp only [empty,ite_true,StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases writer : ctx.kernel.pipeHasWriter id with
  | false =>
    simp only [writer,Bool.not_false,ite_true] at ran
    cases ran
    exact ⟨nil,found,fun _ => rfl,.inl ⟨rfl,writer⟩⟩
  | true =>
    simp only [writer,Bool.not_true,Bool.false_eq_true,ite_false] at ran
    split at ran
    · contradiction
    · obtain ⟨blocked,tid,t,en,cur,atTask,_,changed⟩ := Contracts.Attempt.block_run_frame ran
      cases Option.some.inj (cur.symm.trans current)
      refine ⟨nil,changed ▸ found,?_,.inr (.inr blocked)⟩
      intro a
      rw [changed]
      unfold gateByteData
      rw [task?_setTask]
      simp only [ite_true,KernelData.space?,KernelData.setTask,atTask,Option.bind_eq_bind,Option.bind_some]

theorem emptyRead_issue {ctx final : Context} {out : Syscalls.Outcome} {id : PipeId} {q : LinuxUser.Pipe}
    (current : ctx.kernel.current = some pid1) (found : ctx.kernel.pipe? id = some q)
    (empty : q.isEmpty = true) (file : OpenFileId) (opened : OpenFile) (addr count : BitVec 64)
    (positive : min count.toNat maxRwCount ≠ 0)
    (ran : (Syscalls.Pipe.read file opened id addr count).run ctx = .ok (out,final)) :
    EmptyRead ctx.kernel final.kernel id q out := by
  let len := min count.toNat maxRwCount
  change (if len == 0 then pure (Syscalls.Outcome.returns 0) else (PipeOf id >>= _)).run ctx = _ at ran
  simp only [beq_iff_eq,show len ≠ 0 from positive,ite_false,StateT.run_bind,
    Extra.KernelStop.pipe_lookup_run found,ok_bind',StateT.run_get,pure_bind] at ran
  split at ran
  · cases ran
    exact ⟨List.isEmpty_iff.mp empty,found,fun _ => rfl,.inr (.inl rfl)⟩
  · exact emptyRead_pass current found empty file opened addr.toNat len true ran

theorem emptyRead_retry {ctx final : Context} {out : Syscalls.Outcome} {file opened id}
    (atFile : ctx.kernel.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    {q : LinuxUser.Pipe} (current : ctx.kernel.current = some pid1)
    (found : ctx.kernel.pipe? id = some q) (empty : q.isEmpty = true) (addr len : Nat)
    (ran : (Syscalls.Pipe.resumeRead file [⟨addr,len⟩] len).run ctx = .ok (out,final)) :
    EmptyRead ctx.kernel final.kernel id q out := by
  unfold Syscalls.Pipe.resumeRead at ran
  rw [StateT.run_bind,Extra.KernelStop.held_pipe_run atFile target,ok_bind'] at ran
  exact emptyRead_pass current found empty file opened addr len false ran

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
