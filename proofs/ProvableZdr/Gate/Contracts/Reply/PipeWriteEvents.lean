import ProvableZdr.Gate.Contracts.Reply.PipeSignalEvents

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls HandlerEvents
namespace PipeWriteEvents

private theorem afterGet {α : Type} {f : Context → SysM α} {ctx last : Context} {v}
    (ran : ((get : SysM Context) >>= f).run ctx = .ok (v,last)) : (f ctx).run ctx = .ok (v,last) := ran

local macro "pipe_unfold " name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe name.getId.eraseMacroScopes)))

local macro "pipe_unfold_at " name:ident h:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe name.getId.eraseMacroScopes)) at $h:ident)

private theorem fromLog {α : Type} {op : SysM α} {ctx last : Context} {v}
    (ran : op.run ctx = .ok (v,last)) (quiet : KeepsEvents op) : last.events = ctx.events := quiet ran

private theorem notify (id first) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  pipe_unfold LinuxUser.Syscalls.Pipe.notifyAfterWrite
  pipe_unfold LinuxUser.Syscalls.Pipe.notifyReaders
  pipe_unfold LinuxUser.Syscalls.Pipe.notifyWriters
  unfold modifyKernel
  repeat' handler_event_step

private theorem read (bufs n fault) : KeepsEvents (LinuxUser.Syscalls.Files.readBuffers bufs n fault) := by
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | apply keepAccess | exact keepSpace | refine TransferEvents.keepForIn _ _ _ (fun _ _ => ?_) | handler_event_step

private theorem keepChoice {α : Type} {c : Prop} [Decidable c] {a b : SysM α}
    (left : KeepsEvents a) (right : KeepsEvents b) : KeepsEvents (if c then a else b) := by
  split <;> assumption

private theorem throwBind {α β : Type} (reason : Stop) (f : α → SysM β) :
    KeepsEvents (throw reason >>= f) := by rintro _ _ _ ⟨⟩

private theorem discardAnswer : KeepsEvents (discard readAnswer) := by
  rintro ⟨k,answers,log,g,cpu⟩ _ _ ran
  cases answers <;> cases ran; rfl

set_option maxHeartbeats 3000000 in
private theorem pass {ctx last : Context} {v} (file opened id buffers count written first)
    (root : ctx.kernel.hostFacts.nestedPidNamespace = .known false)
    (caller : ctx.kernel.currentTask?.map Task.process = some .namespaceInit)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first).run ctx = .ok (v,last)) : last.events = ctx.events := by
  pipe_unfold_at LinuxUser.Syscalls.Pipe.writePass ran
  obtain ⟨pipe,mid,lookup,rest⟩ := Attempt.run_bind_ok ran
  have same : mid = ctx := by
    pipe_unfold_at LinuxUser.Syscalls.Pipe.pipeOf lookup
    have actual := afterGet lookup
    split at actual <;> cases actual; rfl
  subst mid
  have tail := afterGet rest
  dsimp only at tail
  by_cases noReader : (!ctx.kernel.pipeHasReader id) = true
  · rw [ite_eq_left noReader] at tail
    obtain ⟨tid,c,current,afterCurrent⟩ := Attempt.run_bind_ok tail
    have same : c = ctx := by
      unfold getCurrent at current
      have actual := afterGet current
      split at actual <;> cases actual; rfl
    subst c
    obtain ⟨receiver,look,task,afterTask⟩ := Attempt.run_bind_ok afterCurrent
    obtain ⟨same,_⟩ := Attempt.getCurrentTask_run task
    subst look
    obtain ⟨out,mid,sent,afterSend⟩ := Attempt.run_bind_ok afterTask
    have events := PipeSignalEvents.send _ _ root caller sent
    obtain ⟨⟨⟩,next,wake,done_⟩ := Attempt.run_bind_ok afterSend
    have quiet := (notify _ _ wake).trans events
    split at done_ <;> cases done_ <;> exact quiet
  · rw [ite_eq_right noReader] at tail
    apply fromLog tail
    repeat' first
      | (apply throwBind; done)
      | with_reducible apply keepChoice
      | apply read
      | apply notify
      | exact discardAnswer
      | apply TransferEvents.blocking
      | refine TransferEvents.keepForIn _ _ _ (fun _ _ => ?_)
      | pipe_unfold LinuxUser.Syscalls.Pipe.notifyReaders
      | pipe_unfold LinuxUser.Syscalls.Pipe.setPipe
      | unfold modifyKernel
      | unfold getCurrentTask
      | handler_event_step

/-- A resuming pipe writer cannot send a socket packet, including when the pipe has lost its readers. -/
theorem resume {ctx last : Context} {v} (file buffers count written)
    (root : ctx.kernel.hostFacts.nestedPidNamespace = .known false)
    (caller : ctx.kernel.currentTask?.map Task.process = some .namespaceInit)
    (ran : (Pipe.resumeWrite file buffers count written).run ctx = .ok (v,last)) : last.events = ctx.events := by
  unfold Pipe.resumeWrite at ran
  obtain ⟨⟨opened,id⟩,mid,got,tail⟩ := Attempt.run_bind_ok ran
  have same : mid = ctx := by
    pipe_unfold_at LinuxUser.Syscalls.Pipe.getPipe got
    have actual := afterGet got
    repeat' first | rfl | contradiction | split at actual | cases actual
  subst mid
  exact pass _ _ _ _ _ _ _ root caller tail

end PipeWriteEvents
end ProvableZdr.Gate.Contracts.Reply
