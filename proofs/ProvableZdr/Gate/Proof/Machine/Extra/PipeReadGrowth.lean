import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private def attemptContext (k : KernelData) (packet : List Answer) : Context :=
  ⟨k,packet,[],some [],Engine.cpuInfo P⟩

private def readContext (k : KernelData) (t : Task) (entry : SyscallEntry) (packet : List Answer) : Context :=
  {attemptContext k packet with kernel := {k with current := some pid1}.setTask pid1 {t with phase := .syscall entry}}

/-- When the pipe returned an outcome, the remaining retry work is the task
transition and the checked release of its retained file. -/
def PipeReadCompletion (s : KernelState) (t : Task) (entry : SyscallEntry) (file : OpenFileId)
    (bs : List UserBuffer) (n : Nat) : Prop :=
  ∀ k packet outcome mid why, KernelFrame.Grows s.external k → packet.head? ≠ some .interrupt →
    (Pipe.resumeRead file bs n).run (readContext k t entry packet) = .ok (outcome,mid) →
    (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run (attemptContext k packet) = .error why →
    ReadStop k (attemptContext k packet) why

private theorem pipe_interrupt {k task entry wait file bs n packet}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (off : k.current ≠ some pid1) (quiet : task.signalPending = false) (kind : PipeReadWait file wait bs n)
    (head : packet.head? = some Answer.interrupt) :
    (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run (attemptContext k packet) = .error (.input .invalid) := by
  cases packet with
  | nil => contradiction
  | cons a rest =>
    cases Option.some.inj head
    cases kind <;> simp [attemptContext,withDriverReleaseOnCompletion,resumeStep,waitOperations,found,blocked,
      off,quiet,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.const_apply,Function.comp_apply,
      readAnswer,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,
      Except.bind,Except.pure,throw,throwThe,MonadExceptOf.throw,StateT.lift,set,MonadStateOf.set,StateT.set]

private theorem forward_error {k task entry wait file bs n packet why}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (off : k.current ≠ some pid1) (normal : packet.head? ≠ some Answer.interrupt) (kind : PipeReadWait file wait bs n)
    (failed : (Pipe.resumeRead file bs n).run (readContext k task entry packet) = .error why) :
    (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run (attemptContext k packet) = .error why := by
  change Pipe.resumeRead file bs n ⟨_,packet,[],some [],Engine.cpuInfo P⟩ = _ at failed
  cases kind <;> simp [attemptContext,withDriverReleaseOnCompletion,resumeStep,waitOperations,found,blocked,
    off,normal,readIfNext,peekAnswer?,setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,bind,StateT.bind,
    get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,failed]

/-- Reduce a stopped raw PID-1 pipe read to the case where the inner pipe
operation already succeeded. All packet errors and stack-growth retries are
discharged for both scalar and vectored reads. -/
theorem pipe_read_resume_of_field {h s cursor task entry wait file bs n answers why}
    (inv : Invariant installed h s cursor) (mi : MachineInv s) (field : KernelStop h s)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (off : s.external.current ≠ some pid1) (kind : PipeReadWait file wait bs n)
    (finish : PipeReadCompletion s task entry file bs n)
    (raw : Syscalls.run s.external answers (resume pid1) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  let ctx : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let body := withDriverReleaseOnCompletion pid1 (resumeStep pid1)
  have walk (k packet why) (grown : KernelFrame.Grows s.external k)
      (failed : body.run (attemptContext k packet) = .error why) : ReadStop k (attemptContext k packet) why := by
    have tables := grown.induct_state (A := Contracts.Attempt.SameTables s.external) (.refl _) fun v id a l m _ old =>
      old.trans (Contracts.Attempt.sameTables_grow v id a l m.permissions m.kind)
    have row : k.task? pid1 = some task := by simpa only [KernelData.task?, tables.tasks] using found
    have offNow : k.current ≠ some pid1 := tables.current ▸ off
    by_cases interrupt : packet.head? = some Answer.interrupt
    · have denied := pipe_interrupt row blocked offNow (inv.endpoint.pid1Quiet.not_pending found) kind interrupt
      cases Except.error.inj (denied.symm.trans failed)
      exact ⟨⟨.input _,fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
    cases run : (Pipe.resumeRead file bs n).run (readContext k task entry packet) with
    | error inner =>
      have stopped := forward_error row blocked offNow interrupt kind run
      cases Except.error.inj (stopped.symm.trans failed)
      have ok := pipe_read_stop_of_field inv mi field found blocked kind grown packet run
      exact ⟨ok.toCopyStop,ok.packet⟩
    | ok pair => exact finish k packet pair.1 pair.2 why grown interrupt run failed
  change runOutcome s.external answers (Outcome.returns <$> growingStacks body) (Engine.cpuInfo P) = _ at raw
  simp only [runOutcome,StateT.run_map] at raw
  cases result : (growingStacks body).run ctx with
  | error stopped =>
    change (growingStacks body).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ = _ at result
    rw [result] at raw
    cases raw
    exact retry_stop (ctx := ctx) (fun k packet why grown err => (walk k packet why grown err).quiet)
      (fun k packet sid start n left grown err => by
        have h := walk k packet _ grown err
        exact ⟨h.packet _ _ _ _ rfl,h.upper _ _ _ _ rfl⟩) result
  | ok pair =>
    obtain ⟨_,last⟩ := pair
    change (growingStacks body).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ = _ at result
    rw [result] at raw
    dsimp only [bind,Except.bind,Functor.map,Except.map] at raw
    split at raw <;> cases raw
    exact .input _

end ProvableZdr.Gate.Proof.Extra.KernelStop
