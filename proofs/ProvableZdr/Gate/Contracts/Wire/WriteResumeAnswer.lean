import ProvableZdr.Gate.Contracts.Wire.ReadResumeStep

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

private theorem send_ops (task entry it) : waitOperations pid1 task entry (.socket (.vsock (.send it))) =
    ⟨.asCurrent (Socket.Vsock.resumeTransfer it true false),some (Socket.Vsock.resumeTransfer it true true),true⟩ := rfl

/-- A stopped resume passes through the driver and stack-growth wrappers unchanged unless it requested stack growth. -/
theorem resume_non_growth_stop {k : KernelData} {task answers cpu stop}
    (found : k.task? pid1 = some task) (other : ∀ space start count rest, stop ≠ .input (.grewStack space start count rest))
    (raw : resumeStep pid1 ⟨k,answers,[],some [],cpu⟩ = .error stop) :
    Syscalls.run k answers (Syscalls.resume pid1) cpu = .error stop := by
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  let body := withDriverReleaseOnCompletion pid1 (resumeStep pid1)
  have wrapped : body.run {ctx with failedGrowths := some []} = .error stop := by
    simp [body,ctx,withDriverReleaseOnCompletion,StateT.run,get,getThe,MonadStateOf.get,StateT.get,
      bind,StateT.bind,Except.bind,pure,Except.pure,found,raw]
  have grew := VM.growingStacks_run_error body ctx _ wrapped other
  change Syscalls.run k answers (growingStacks body) cpu = _
  simp only [Syscalls.run,runOutcome,StateT.run_map,ctx] at grew ⊢
  rw [grew]
  rfl

/-- An invalid or missing resume answer bypasses stack growth and prevents
the engine from accepting the packet. -/
theorem resume_input_refused {k : KernelData} {task answers cpu err}
    (found : k.task? pid1 = some task) (kind : err = ReplyError.missing ∨ err = .invalid)
    (raw : resumeStep pid1 ⟨k,answers,[],some [],cpu⟩ = .error (.input err)) :
    Syscalls.run k answers (Syscalls.resume pid1) cpu = .error (.input err) := by
  apply resume_non_growth_stop found _ raw
  intro _ _ _ _
  rcases kind with rfl | rfl <;> intro impossible <;> cases impossible

/-- A signal-quiet writer cannot accept an interrupt answer on resume. -/
theorem write_resume_ordinary {k : KernelData} {task entry it answers cpu r}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.send it))))
    (away : k.current ≠ some pid1) (quiet : task.signalPending = false)
    (run : Syscalls.run k answers (Syscalls.resume pid1) cpu = .ok r) : answers.head? ≠ some Answer.interrupt := by
  intro interrupt
  cases answers with
  | nil => contradiction
  | cons head rest =>
    cases Option.some.inj interrupt
    have raw : resumeStep pid1 ⟨k,.interrupt :: rest,[],some [],cpu⟩ = .error (.input .invalid) := by
      -- lean-x86: `resumeStep` takes the interrupt answer with `readIfNext`.
      simp [resumeStep,found,blocked,away,send_ops,quiet,readIfNext,peekAnswer?,discard,Functor.mapConst,
        StateT.map,Function.comp_apply,Function.const_apply,get,getThe,MonadStateOf.get,StateT.get,
        bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure,readAnswer,set,MonadStateOf.set,StateT.set,
        StateT.run]
      try rfl
    have refused := resume_input_refused found (.inr rfl) raw
    rw [refused] at run
    contradiction

/-- Propagate an ordinary send's input refusal before completing or
reblocking the original write. -/
theorem write_resume_transfer_refused {k : KernelData} {task entry it answers cpu err}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.send it))))
    (away : k.current ≠ some pid1) (normal : answers.head? ≠ some Answer.interrupt)
    (kind : err = ReplyError.missing ∨ err = .invalid)
    (transfer : (Socket.Vsock.resumeTransfer it true false).run ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ =
      .error (.input err)) : Syscalls.run k answers (Syscalls.resume pid1) cpu = .error (.input err) := by
  apply resume_input_refused found kind
  change Socket.Vsock.resumeTransfer it true false ⟨resumeKernel k task entry,answers,[],some [],cpu⟩ = _ at transfer
  simp only [resumeKernel] at transfer
  simp [resumeStep,found,blocked,away,normal,send_ops,readIfNext,peekAnswer?,discard,Functor.mapConst,
    StateT.map,Function.comp_apply,Function.const_apply,setKernel,get,getThe,MonadStateOf.get,StateT.get,
    bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,
    StateT.modifyGet,StateT.run,transfer]

end ProvableZdr.Gate.Contracts.Wire
