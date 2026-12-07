import ProvableZdr.Gate.Proof.Machine.Extra.TransferRelease
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Syscalls

/-- A close releases a located description and preserves its caller. A last VSOCK
description can emit a close event. The absence of epoll files excludes a waiting scan. -/
theorem close_release {k : KernelData} {file opened} (free : NoKvm k)
    (files : usableFiles k) (_sockets : OnlyVsockSockets k)
    (_row : k.openFiles.openFiles.get? file = some opened) :
    ∃ u es, k.releaseOpenFileCheckedE file = .ok (u,es) ∧ u.current = k.current ∧
      u.tasks = k.tasks ∧ NoKvm u := by
  have gap : k.pipeReleaseGap? file = none := by
    unfold KernelData.pipeReleaseGap?
    rw [transfer_unwatched files file]
    repeat' split
    all_goals first | rfl | contradiction | (simp at *; done) | simp_all
  have kept := KernelData.releaseOpenFile_kept free file
  refine ⟨k.releaseOpenFile file, KernelData.releaseOutputs k (k.releaseOpenFile file), ?_,
    kept.current, kept.tasks, kept.noKvm⟩
  rw [KernelData.releaseOpenFileCheckedE_of_gap gap]
  rfl

open LinuxUser.Syscalls.Files in
/-- Every close packet either fails input validation or returns an ordinary value
with the same pending caller. A VSOCK close can include a socket output event. -/
theorem close_packets {k : KernelData} {task table} (raw : RawArguments)
    (answers : List Answer) (cpu : CpuInfo) (caller : k.currentTask? = some task)
    (htable : k.currentFileTable? = some table) (free : NoKvm k)
    (files : usableFiles k) (sockets : OnlyVsockSockets k) :
    (∃ err, Syscalls.execute k 3 raw answers cpu = .error (.input err)) ∨
      ∃ v u es, Errno.restartCode? v = none ∧ u.current = k.current ∧ u.tasks = k.tasks ∧
        Syscalls.execute k 3 raw answers cpu = .ok ⟨.returns v,u,es⟩ := by
  let body := Outcome.returns <$> Close.execute (Close.Arguments.decode raw)
  change (∃ err, runOutcome k answers (withDriverReleaseOnReturn body) cpu = .error (.input err)) ∨ _
  have finish {u : KernelData} {v es rest} (normal : Errno.restartCode? v = none)
      (cur : u.current = k.current) (tasks : u.tasks = k.tasks) (clean : NoKvm u)
      (ran : body.run ⟨k,answers,[],none,cpu⟩ = .ok (.returns v, ⟨u,rest,es,none,cpu⟩)) :
      (∃ err, runOutcome k answers (withDriverReleaseOnReturn body) cpu = .error (.input err)) ∨
        ∃ v u es, Errno.restartCode? v = none ∧ u.current = k.current ∧ u.tasks = k.tasks ∧
          Syscalls.execute k 3 raw answers cpu = .ok ⟨.returns v,u,es⟩ := by
    have present : u.currentTask?.isSome = true := by
      have same : u.currentTask? = k.currentTask? := by
        unfold KernelData.currentTask? KernelData.task?
        rw [cur, tasks]
      simp [same, caller]
    have released := withDriverReleaseOnReturn_run_returns body _ _ v ran clean.allKvmReferenced present
    simp only [StateT.run] at released
    cases rest with
    | nil =>
      right
      refine ⟨v,u,es,normal,cur,tasks,?_⟩
      change runOutcome k answers (withDriverReleaseOnReturn body) cpu = _
      simp only [runOutcome, StateT.run]
      rw [released]
      rfl
    | cons x xs =>
      left
      refine ⟨.extra, ?_⟩
      simp only [runOutcome, StateT.run]
      rw [released]
      rfl
  let fd := (raw.arg1.setWidth 32).toNat
  have bad (miss : (descriptorContext? k table fd).run ⟨k,answers,[],none,cpu⟩ =
      .ok (none, ⟨k,answers,[],none,cpu⟩)) := finish (v := Errno.EBADF.result) (by decide)
        rfl rfl free (rest := answers) (es := []) (by
          dsimp only [fd] at miss
          simp only [body, Close.execute_eq, Close.executeE, Close.Arguments.decode, getFileTable, StateT.run_map,
            StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, miss]
          rfl)
  cases slot : table.descriptors.get? fd with
  | none => exact bad (descriptorContext_run_none k table fd _ slot)
  | some entry =>
    cases opened : k.openFiles.openFiles.get? entry.openFileId with
    | none => exact bad (descriptorContext_run_dangling k table fd entry _ slot opened)
    | some file =>
      have hctx := descriptorContext_run k table fd entry file ⟨k,answers,[],none,cpu⟩ slot opened
      let closed := k.modifyFileTable task.fileTable (·.erase fd)
      have usable : usableFiles closed := files
      obtain ⟨u,es,release,cur,tasks,clean⟩ := close_release (k := closed) (file := entry.openFileId)
        ⟨free.files,free.vms⟩ usable (fun id sock h => sockets id sock h) opened
      have watch : closed.pipeReleaseGap? entry.openFileId = none :=
        (KernelData.releaseOpenFileCheckedE_ok release).1
      dsimp only [fd] at hctx
      dsimp only [closed, fd] at watch release
      cases answers with
      | nil =>
        left
        refine ⟨.missing, runOutcome_release_error k [] body _ ?_⟩
        simp only [body, Close.execute_eq, Close.executeE, Close.Arguments.decode, getFileTable, StateT.run_map,
          StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hctx]
        simp only [getCurrentTask, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
          StateT.get, caller, pure, StateT.pure, Except.pure, Except.bind, watch]
        rfl
      | cons a rest =>
        by_cases valid : a = .value 0
        · subst a
          apply finish (v := 0) (rest := rest) (es := es) (by decide) cur tasks clean
          simp only [body, Close.execute_eq, Close.executeE, Close.Arguments.decode, getFileTable, StateT.run_map,
            StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hctx]
          simp only [getCurrentTask, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
            StateT.get, caller, pure, StateT.pure, Except.pure, Except.bind, watch]
          simp only [Close.Choice.read, readAnswer, Close.effectE, applyEffect, setKernel,
            bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
            MonadStateOf.set, pure, StateT.pure, Except.pure, Except.bind, Functor.map,
            liftM, monadLift, MonadLift.monadLift, StateT.lift, modify, modifyGet,
            MonadStateOf.modifyGet, StateT.modifyGet, release]
          rfl
        · left
          refine ⟨.invalid, runOutcome_release_error k _ body _ ?_⟩
          simp only [body, Close.execute_eq, Close.executeE, Close.Arguments.decode, getFileTable, StateT.run_map,
            StateT.run_bind, StateT.run_get, pure_bind, htable, StateT.run_pure, hctx]
          simp only [getCurrentTask, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
            StateT.get, caller, pure, StateT.pure, Except.pure, Except.bind, watch]
          simp only [Close.Choice.read, readAnswer, bind, StateT.bind, get, getThe, MonadStateOf.get,
            StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure, Except.pure, Except.bind,
            Functor.map]
          cases a with
          | value n => cases n with
            | zero => exact (valid rfl).elim
            | succ n => rfl
          | _ => rfl

/-- The measured PID-1 close satisfies the packet classifier at every reachable source. -/
theorem pid1_close_packets {h s} (src : SourceFacts h s) (answers : List Answer)
    (call : KernelData.PendingSyscall s.external pid1) :
    (∃ err, Syscalls.execute s.external 3 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .error (.input err)) ∨
    ∃ r, replySafe.Direct pid1 r ∧ Syscalls.execute s.external 3 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r := by
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  have caller : s.external.currentTask? = some call.task := by
    simp [KernelData.currentTask?,selected,found]
  obtain ⟨table, atTable⟩ := Option.isSome_iff_exists.mp (ChildCases.pid1Table src.machine _ found)
  have lookup : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,caller,atTable]
  rcases close_packets (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P)
      caller lookup src.machine.pid1.noKvm src.extra.stop.files src.machine.sockets with refused | ok
  · exact .inl refused
  · obtain ⟨v,u,es,ordinary,current,tasks,ran⟩ := ok
    right
    refine ⟨⟨.returns v,u,es⟩, ?_, ran⟩
    have row : u.task? pid1 = some call.task := by simpa only [KernelData.task?, tasks] using found
    obtain ⟨pending,atPending,same,_⟩ := pendingSyscall?_of (current.trans selected) row phase
    exact ⟨ordinary,pending,atPending,same ▸ src.machine.pid1.pid1Quiet.not_pending found,
      same ▸ src.extra.prefixRest.noNotify _ _ found⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
