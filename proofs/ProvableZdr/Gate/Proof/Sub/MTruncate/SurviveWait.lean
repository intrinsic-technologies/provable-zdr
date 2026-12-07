import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveWalk
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitResult

/-! Process survival through `wait4`.

`doWait` removes one process, the zombie child it selects (`reapProcess`), and then returns
`EFAULT` (a faulting status or usage copy) or that child's PID. So a run either keeps process
`q`, or it reaped `q` (`Reaped`): `q` was a child of the caller, the returned value is `EFAULT`
or `q`'s PID, and every task not blocked in a wait is unchanged. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Attempt

/-- A `wait4` run from `k` to `u` with outcome `out` that reaped process `q`. -/
structure Reaped (q : ProcessId) (k : KernelData) (out : Outcome) (u : KernelData) : Prop where
  value : ∃ v, out = .returns v ∧ (v = Errno.EFAULT.result ∨ v = BitVec.ofNat 64 q.val)
  parent : ∃ caller p, k.currentTask? = some caller ∧ k.process? q = some p ∧
    k.parentProcess? p = some caller.process
  tasks : ∀ x t, k.task? x = some t → (∀ en w, t.phase ≠ .blocked en w) → u.task? x = some t
  current : u.current = k.current

theorem selectChild_mem {α : Type} {f : α → ProcessId} {first : α} {others : List α}
    {ctx mid : Context} {x : α} (ran : (selectChild f first others).run ctx = .ok (x, mid)) :
    x ∈ first :: others := by
  unfold selectChild at ran
  split at ran
  · cases ran
    exact List.mem_cons_self
  · obtain ⟨a, m1, _, ran⟩ := run_bind_ok ran
    split at ran
    · rename_i id
      split at ran
      · rename_i child found
        cases ran
        exact List.mem_of_find?_eq_some found
      · cases ran
    · cases ran

/-- An entry of the zombie list `doWait` selects from is a child of the caller in the table. -/
theorem zombie_child {k : KernelData} {cp : ProcessId} {cands : List (ProcessId × Process)}
    (inTable : ∀ pid p, (pid, p) ∈ cands → k.process? pid = some p)
    {x : ProcessId × Process × ExitStatus}
    (mem : x ∈ (cands.filter fun c => k.parentProcess? c.2 == some cp).filterMap
      (fun c => c.2.exitStatus.map fun st => (c.1, c.2, st))) :
    k.process? x.1 = some x.2.1 ∧ k.parentProcess? x.2.1 = some cp := by
  obtain ⟨⟨pid, p⟩, picked, got⟩ := List.mem_filterMap.mp mem
  obtain ⟨inC, parent⟩ := List.mem_filter.mp picked
  cases st : p.exitStatus with
  | none => simp [st] at got
  | some s =>
    simp only [st, Option.map_some, Option.some.injEq] at got
    subst got
    exact ⟨inTable pid p inC, by simpa using parent⟩

/-- No zombie child: `wait4` returns at once or blocks the caller. -/
private theorem noZombie {q : ProcessId} {c : Prop} [Decidable c] {nohang : Bool} {w : Wait} {a : Outcome}
    {ctx last : Context} {out : Outcome}
    (ran : (if c then pure a else if nohang = true then pure (Outcome.returns 0) else block w : SysM Outcome).run
      ctx = .ok (out, last)) : Keeps q ctx.kernel last.kernel := by
  split at ran
  · obtain ⟨rfl, rfl⟩ := pure_run ran
    exact .refl _ _
  · split at ran
    · obtain ⟨rfl, rfl⟩ := pure_run ran
      exact .refl _ _
    · obtain ⟨_, x, t, en, _, _, _, hk⟩ := block_run_frame ran
      rw [hk]
      exact Keeps.setTask q _ _ _

theorem MemoryFrame.rows {k u : KernelData} (frame : Procs.MemoryFrame k u) :
    u.processes = k.processes ∧ u.tasks = k.tasks ∧ u.current = k.current := by
  cases frame
  exact ⟨rfl, rfl, rfl⟩

/-- The rusage copy after a reap returns `EFAULT` or the PID and keeps both tables. -/
private theorem usageTail {usage : BitVec 64} {bytes : List UInt8} {v : BitVec 64} {ctx last : Context}
    {out : Outcome}
    (ran : (if (usage != 0) = true then (do
        let b ← writeUserBytes usage bytes true
        if b = true then pure (Outcome.returns v) else pure (Outcome.returns Errno.EFAULT.result))
      else pure (Outcome.returns v) : SysM Outcome).run ctx = .ok (out, last)) :
    (out = .returns Errno.EFAULT.result ∨ out = .returns v) ∧
      last.kernel.processes = ctx.kernel.processes ∧ last.kernel.tasks = ctx.kernel.tasks ∧
      last.kernel.current = ctx.kernel.current := by
  split at ran
  · obtain ⟨b, mid, wrote, rest⟩ := run_bind_ok ran
    obtain ⟨p, t, c⟩ := MemoryFrame.rows (Procs.MemoryFrame.write wrote)
    split at rest
    · obtain ⟨rfl, rfl⟩ := pure_run rest
      exact ⟨.inr rfl, p, t, c⟩
    · obtain ⟨rfl, rfl⟩ := pure_run rest
      exact ⟨.inl rfl, p, t, c⟩
  · obtain ⟨rfl, rfl⟩ := pure_run ran
    exact ⟨.inr rfl, rfl, rfl, rfl⟩

theorem doWait_keeps {q : ProcessId} (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool)
    {ctx last : Context} {out : Outcome} (m : Present q ctx.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target address usage
      nohang).run ctx = .ok (out, last)) :
    Present q last.kernel ∨ Reaped q ctx.kernel out last.kernel := by
  rw [doWait_def] at ran
  obtain ⟨caller, m1, r1, ran1⟩ := run_bind_ok (a := getCurrentTask) ran
  clear ran
  obtain ⟨hm, cur⟩ := getCurrentTask_run r1
  subst m1
  obtain ⟨c2, m2, r2, ran⟩ := run_bind_ok ran1
  clear ran1
  cases r2
  dsimp only at ran
  split at ran
  · exact .inl (noZombie ran m)
  · rename_i first others zombies
    obtain ⟨sel, m3, r3, ran3⟩ := run_bind_ok ran
    clear ran
    have k3 := selectChild_keeps _ _ _ _ _ _ r3
    have inList := selectChild_mem r3
    obtain ⟨own, m4, r4, ran4⟩ := run_bind_ok ran3
    clear ran3
    have k4 := readUsage_keeps _ _ _ r4
    split at ran4
    · obtain ⟨_, m5, r5, _⟩ := run_bind_ok ran4
      cases r5
    · obtain ⟨_, m5, r5, ran5⟩ := run_bind_ok ran4
      clear ran4
      have k5 := setKernel_run r5
      have tailP : (out = .returns Errno.EFAULT.result ∨ out = .returns (BitVec.ofNat 64 sel.1.val)) ∧
          last.kernel.processes = m5.kernel.processes ∧ last.kernel.tasks = m5.kernel.tasks ∧
          last.kernel.current = m5.kernel.current := by
        clear k5 r5
        split at ran5
        · obtain ⟨w, m6, r6, ran6⟩ := run_bind_ok ran5
          have k6 := (statusWord_spec r6).1
          obtain ⟨b, m7, r7, ran7⟩ := run_bind_ok ran6
          have f7 := writeUser32_frame r7
          rw [k6] at f7
          split at ran7
          · obtain ⟨rfl, rfl⟩ := pure_run ran7
            exact ⟨.inl rfl, f7.processes, f7.tasks, f7.current⟩
          · obtain ⟨v, p, t, c⟩ := usageTail ran7
            exact ⟨v, p.trans f7.processes, t.trans f7.tasks, c.trans f7.current⟩
        · exact usageTail ran5
      obtain ⟨value, procs, tasks, curs⟩ := tailP
      by_cases same : sel.1 = q
      · right
        refine ⟨?_, ?_, ?_, ?_⟩
        · rcases value with e | e
          · exact ⟨_, e, .inl rfl⟩
          · exact ⟨_, e, .inr (by rw [same])⟩
        · rw [← zombies] at inList
          have zc := zombie_child (k := ctx.kernel) (cp := caller.process) ?_ inList
          · rw [← same]
            exact ⟨caller, sel.2.1, cur, zc.1, zc.2⟩
          · intro i p mem
            cases target with
            | any => exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
            | pid wanted =>
              cases hp : ctx.kernel.process? wanted.toProcessId with
              | none => simp [hp] at mem
              | some p' =>
                simp only [hp, Option.map_some, Option.toList_some, List.mem_singleton,
                  Prod.mk.injEq] at mem
                obtain ⟨rfl, rfl⟩ := mem
                exact hp
            | stalePid => simp at mem
        · intro x t found free
          obtain ⟨_, _, _, rt⟩ := reap_frame ctx.kernel sel.1 caller.process
            (fun parent => {parent with reapedUsage := parent.reapedUsage.add (sel.2.1.reapedUsage.add own)})
          have := rt x t found free
          unfold KernelData.task? at this ⊢
          rw [tasks, k5]
          exact this
        · rw [curs, k5]
          rfl
      · left
        show q ∈ last.kernel.processes
        rw [procs, k5]
        exact Keeps.modifyProcess q _ _ _ (Keeps.reap _ same m)

/-- `Reaped` read from a kernel with the same tables. -/
theorem Reaped.of_same {q : ProcessId} {k k' u : KernelData} {out : Outcome} (same : SameTables k k')
    (r : Reaped q k' out u) : Reaped q k out u := by
  obtain ⟨value, ⟨caller, p, cur, got, parent⟩, tasks, curs⟩ := r
  have ht : k'.task? = k.task? := funext fun x => by simp only [KernelData.task?, same.tasks]
  refine ⟨value, ⟨caller, p, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [KernelData.currentTask?, ht, same.current] using cur
  · simpa only [KernelData.process?, same.processes] using got
  · simpa only [KernelData.parentProcess?, ht] using parent
  · intro x t found free
    exact tasks x t (by simpa only [KernelData.task?, same.tasks] using found) free
  · exact curs.trans same.current

/-- A quiet step after the reap keeps `Reaped`. -/
theorem Reaped.quiet {q : ProcessId} {k u u' : KernelData} {out : Outcome} (r : Reaped q k out u)
    (quiet : Quiet u u') : Reaped q k out u' :=
  ⟨r.value, r.parent, fun x t found free => by
    have := r.tasks x t found free
    simpa only [KernelData.task?, quiet.tasks] using this, quiet.current.trans r.current⟩

theorem execute_keeps {q : ProcessId} (raw : RawArguments) {ctx last : Context} {out : Outcome}
    (m : Present q ctx.kernel) (ran : (Wait4.execute raw).run ctx = .ok (out, last)) :
    Present q last.kernel ∨ Reaped q ctx.kernel out last.kernel := by
  unfold Wait4.execute at ran
  dsimp only at ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := pure_run ran
    exact .inl m
  split at ran
  · obtain ⟨rfl, rfl⟩ := pure_run ran
    exact .inl m
  split at ran
  · obtain ⟨_, _, r, _⟩ := run_bind_ok ran
    cases r
  split at ran
  · obtain ⟨_, _, rt, rest⟩ := run_bind_ok ran
    obtain ⟨rfl, rfl⟩ := pure_run rt
    exact doWait_keeps _ _ _ _ m rest
  split at ran
  · obtain ⟨_, _, rt, rest⟩ := run_bind_ok ran
    obtain ⟨rfl, rfl⟩ := pure_run rt
    exact doWait_keeps _ _ _ _ m rest
  · obtain ⟨_, _, r, _⟩ := run_bind_ok ran
    cases r

/-- A catalog dispatch runs its handler to the result's outcome; the driver sweep after it is quiet. -/
theorem dispatch_exposed {k : KernelData} {nr : BitVec 64} {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    ∃ last, (handler raw).run {kernel := k, answers, cpu} = .ok (result.outcome, last) ∧
      Quiet last.kernel result.kernel := by
  obtain ⟨⟨o, l, run1, quiet⟩, l2, run2⟩ := Walk.dispatch_rel
    (R := fun u => ∃ out last, (handler raw).run {kernel := k, answers, cpu} = .ok (out, last) ∧
      Quiet last.kernel u)
    (post := fun o => ∃ last, (handler raw).run {kernel := k, answers, cpu} = .ok (o, last)) which
    (fun rn => ⟨⟨_, _, rn, .refl _⟩, ⟨_, rn⟩⟩) (fun ⟨o, l, rn, q1⟩ q2 => ⟨o, l, rn, q1.trans q2⟩) done
  rw [run1] at run2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj run2)
  exact ⟨l, run1, quiet⟩

/-- `wait4` keeps process `q`, or it reaped `q`. -/
theorem wait4 {q : ProcessId} {k raw answers cpu r} (m : Present q k)
    (ran : Syscalls.execute k 61 raw answers cpu = .ok r) :
    Present q r.kernel ∨ Reaped q k r.outcome r.kernel := by
  obtain ⟨last, run, quiet⟩ := dispatch_exposed (handler := fun raw => growingStacks (Wait4.execute raw)) rfl ran
  have post := Contracts.Sink.growing_stacks_post (Wait4.execute raw)
    (fun k' => Present q k' ∧ SameTables k k') (fun out k' => Present q k' ∨ Reaped q k out k')
    (fun _ _ _ held body => (execute_keeps raw held.1 body).imp id (Reaped.of_same held.2))
    (fun k' id st cnt pm kd held => ⟨Keeps.stackGrow q k' id st cnt pm kd held.1,
      held.2.trans (sameTables_grow k' id st cnt pm kd)⟩)
    ⟨m, .refl k⟩ run
  rcases post with keep | reaped
  · exact .inl (Keeps.of_quiet quiet keep)
  · exact .inr (reaped.quiet quiet)

/-- A reply to `wait4` keeps the child's process, or it is PID 1's call and records a negative
value or the child's PID. -/
theorem reply_wait {h s w u es answers tid r} {kid : Tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (m : Present kid.toProcessId s.external) (small : kid.val < pidMaxLimit)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = 61)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (rows : ScheduleRows.Kept r.kernel u.external) :
    Present kid.toProcessId u.external ∨ ∃ (c : Call) (n : Int), (Edge.mk s (.reply answers) u es).call = some c ∧
      c.tid = pid1 ∧ c.nr = 61 ∧ c.result = some n ∧ (n < 0 ∨ n = Int.ofNat kid.val) := by
  rw [number] at ran
  rcases wait4 m ran with keep | reaped
  · exact .inl (Keeps.of_rows rows _ keep)
  right
  obtain ⟨found, phase, current⟩ := ref_task call
  have parent : tid = pid1 := by
    refine Classical.byContradiction fun child => ?_
    have listed := mi.childCalls.pending_number child call
    rw [number] at listed
    exact absurd listed (by decide)
  subst tid
  obtain ⟨c, seen⟩ : ∃ c, (Edge.mk s (.reply answers) u es).call = some c := by
    simp [Edge.call, current, pending]
  have who : c.tid = pid1 := by
    rcases Contracts.Attempt.call_cases seen with ⟨_, _, cur⟩ | ⟨_, d⟩
    · exact Option.some.inj (cur.symm.trans current)
    · cases d
  obtain ⟨actor, num, args, rval⟩ := c
  change actor = pid1 at who
  subst actor
  obtain ⟨ref, pend', nr, _, _⟩ := call_reply (e := ⟨s, .reply answers, u, es⟩) rfl seen
  cases Option.some.inj (pend'.symm.trans pending)
  have quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false := by
    intro t got
    have kept := reaped.tasks pid1 call.task found (by rw [phase]; intro e w eq; cases eq)
    cases Option.some.inj (kept.symm.trans got)
    exact inv.endpoint.pid1Quiet.not_pending found
  obtain ⟨v, out, which⟩ := reaped.value
  obtain ⟨value, _⟩ := Cleanup.completed_reply_observation seen out quiet done_
  refine ⟨_, v.toInt, seen, rfl, ?_, value, ?_⟩
  · have nr' : num = (Engine.syscallNumber call.entry.context).toNat := nr
    rw [nr', number]
    rfl
  · rcases which with rfl | rfl
    · exact .inl (errno_toInt_neg _)
    · exact .inr (tid_toInt small)

end ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
