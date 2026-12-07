import ProvableZdr.Gate.Proof.Machine.ProcessWait
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk Contracts.Attempt

private inductive WaitReply (t : Task) : Outcome → KernelData → Prop where
  | returns {k} (v) : k.task? pid1 = some t → VM.NoKvm k → WaitReply t (.returns v) k
  | blocked {k} (task e target addr usage) : k.task? pid1 = some task →
      task.phase = .blocked e (.child target addr usage) → target ≠ .stalePid → WaitReply t .blocked k

private abbrev Calling (t : Task) (k : KernelData) : Prop :=
  k.current = some pid1 ∧ k.task? pid1 = some t ∧ VM.NoKvm k

private theorem memory_rows {k u : KernelData} (m : Procs.MemoryFrame k u) :
    u.task? pid1 = k.task? pid1 ∧ u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm := by cases m; exact ⟨rfl,rfl,rfl⟩

private theorem wait_scan_reply {t e} (pending : t.phase = .syscall e) (target addr usage nohang)
    (fresh : target ≠ .stalePid) :
    Execs.Outcomes (Calling t) (WaitReply t)
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
  rintro ctx last out ⟨cur,found,free⟩ ran
  cases Procs.WaitCall.scan ran with
  | unchanged v same => exact .returns v (same ▸ found) (same ▸ free)
  | parked blockRun =>
    obtain ⟨rfl,id,old,en,active,_,_,changed⟩ := block_run_frame blockRun
    cases Option.some.inj (cur.symm.trans active)
    exact .blocked {old with phase := .blocked en _} en target addr usage
      (by rw [changed]; simp only [task?_setTask,ite_true]) rfl fresh
  | reaped v caller id group account _ _ _ _ copies =>
    obtain ⟨tasks,files,kvm⟩ := memory_rows copies
    have kept := (reap_frame ctx.kernel id caller.process
      (fun p => {p with reapedUsage := p.reapedUsage.add account})).2.2.2
    refine .returns v ?_ (noKvm_of_tables free files kvm)
    exact tasks.trans (kept _ _ found (by intro en w bad; rw [pending] at bad; cases bad))

private theorem wait_execute_reply {t e} (pending : t.phase = .syscall e) (raw : RawArguments) :
    Execs.Outcomes (Calling t) (WaitReply t) (Wait4.execute raw) := by
  have scan (target : WaitTarget) (fresh : target ≠ .stalePid) (nohang : Bool) : Execs.Outcomes (Calling t) (WaitReply t)
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
        target raw.arg2 raw.arg4 nohang) :=
    wait_scan_reply pending target _ _ _ fresh
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | (solve | intro ctx last out h act; exact scan .any (by intro bad; cases bad) _ h act)
    | (solve | intro ctx last out h act; exact scan (.pid ⟨(raw.arg1.setWidth 32).toNat⟩) (by intro bad; cases bad) _ h act)
    | with_reducible apply Execs.Outcomes.ret (fun _ h => .returns _ h.2.1 h.2.2)
    | with_reducible apply Execs.Outcomes.stop_bind
    | with_reducible apply Execs.Outcomes.stop
    | split
  all_goals
    intro ctx last out h act
    apply wait_scan_reply pending _ _ _ _ _ h act
    intro bad
    cases bad

private theorem wait_dispatch_reply {s : KernelState} {answers r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external 61 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : WaitReply call.task r.outcome r.kernel := by
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  unfold Syscalls.execute at ran
  rw [show catalog.lookup 61 = some (fun raw => growingStacks (Wait4.execute raw)) from rfl] at ran
  obtain ⟨last,whole,ker⟩ := Walk.runOutcome_ok ran
  rw [ker]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out,mid,body,tail⟩ := run_bind_ok whole
  have h : WaitReply call.task out mid.kernel := by
    apply KernelFrame.stack_retries (Q := WaitReply call.task) _ body
    intro ctx after value grow act
    have tabs := grow.induct_state (A := SameTables s.external) (.refl _) (fun k id a n r _ prior =>
      prior.trans (sameTables_grow k id a n r.permissions r.kind))
    exact wait_execute_reply phase _ ⟨tabs.current.trans cur, (task?_eq_of_tables tabs _).trans found,
      noKvm_of_tables mi.pid1.noKvm tabs.openFiles tabs.kvm⟩ act
  cases h with
  | returns value row free =>
    change (getCurrentTask >>= fun t => Driver.releaseUnheld t.space >>= fun _ =>
      pure (Outcome.returns value)).run mid = .ok (r.outcome,last) at tail
    obtain ⟨task,c1,got,afterGet⟩ := run_bind_ok (a := getCurrentTask) tail
    rw [(run_getCurrentTask got).1] at afterGet
    obtain ⟨_,c2,sweep,afterSweep⟩ := run_bind_ok (a := Driver.releaseUnheld task.space) afterGet
    change Kvm.releaseUnheld task.space mid = .ok (_,_) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ free.allKvmReferenced] at sweep
    cases sweep
    obtain ⟨outcome,rfl⟩ := Prod.mk.inj (Except.ok.inj afterSweep)
    rw [← outcome]
    exact .returns value row free
  | blocked task e target addr usage row phase fresh =>
    obtain ⟨outcome,rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
    rw [← outcome]
    exact .blocked task e target addr usage row phase fresh

/-- A wait4 reply either returns to user execution or saves a freshly formed child wait. -/
theorem wait4_reply_phase {s u : KernelState} {answers r es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 61)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    {t} (found : u.external.task? pid1 = some t) :
    t.phase = .user ∨ ∃ e target addr usage, t.phase = .blocked e (.child target addr usage) ∧ target ≠ .stalePid := by
  rw [number] at ran
  generalize eq : r.outcome = out
  have h := wait_dispatch_reply mi call ran
  rw [eq] at h
  cases h with
  | returns value row _ =>
    obtain ⟨caller,rfl⟩ := complete_returns eq (by
      intro task hit
      cases Option.some.inj (row.symm.trans hit)
      have old := (pendingSyscall_lookup call).2.1
      exact ⟨mi.pid1.pid1Quiet.not_pending old,(mi.pid1.settled _ old).notify⟩) done_
    rw [resumed_external,task?_setTask,ite_eq_left rfl] at found
    cases found
    exact .inl rfl
  | blocked task e target addr usage row phase fresh =>
    right
    refine ⟨e,target,addr,usage,?_,fresh⟩
    simp only [Engine.completeSyscall,eq,Rseq.guardTransition] at done_
    repeat' first | contradiction | split at done_
    all_goals cases done_
    · change r.kernel.task? pid1 = some t at found
      cases Option.some.inj (row.symm.trans found)
      exact phase
    · change (Rseq.scheduleRefreshFor r.kernel pid1).task? pid1 = some t at found
      change (r.kernel.modifyTask pid1 _).task? pid1 = some t at found
      rw [task?_modifyTask,ite_eq_left rfl,row,Option.map_some] at found
      cases found
      exact phase

end ProvableZdr.Gate.Proof.Extra.KernelStop
