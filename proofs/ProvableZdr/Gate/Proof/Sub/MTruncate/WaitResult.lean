import ProvableZdr.Gate.Contracts.Cleanup.ReturnedWait
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Proof.Sub.MTruncate.Issue

/-! A completed PID-1 `wait4` on an exact PID returns that PID or a negative value.

The exact-PID wait (`Wait4.resume (.pid tid) _ 0`) returns `ECHILD`, `EFAULT` after a reap
whose status copy faults, or the PID; it never returns `0` because it does not poll. A reply
runs this wait once the options and the rusage pointer are zero (PID 1's measured call row).
A resumed wait is blocked on the PID its first argument names with no options
(`KernelStop.waitArgs`); a stale target is ruled out by `Pid1NoStaleWait`. So a nonnegative
recorded result is the PID itself. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Contracts.Attempt

/-- A raw syscall error reads as a negative integer. -/
theorem errno_toInt_neg (e : Errno) : e.result.toInt < 0 := by
  obtain ⟨v, h1, h2⟩ := e
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [Errno.result, BitVec.toNat_ofInt]
  have m : (-Int.ofNat v) % ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) - v := by
    simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
    omega
  split <;> omega

/-- A PID below the PID limit reads as itself. -/
theorem tid_toInt {tid : Tid} (small : tid.val < pidMaxLimit) :
    (BitVec.ofNat 64 tid.val).toInt = Int.ofNat tid.val := by
  unfold pidMaxLimit at small
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
  simp
  omega

/-- The values the exact-PID wait returns: `ECHILD`, `EFAULT`, or the PID. -/
theorem wait_pid_value {ctx after : Context} {tid : Tid} {address v : BitVec 64}
    (ran : (Wait4.resume (.pid tid) address 0).run ctx = .ok (.returns v, after)) :
    v = Errno.ECHILD.result ∨ v = Errno.EFAULT.result ∨ v = BitVec.ofNat 64 tid.val := by
  unfold Wait4.resume at ran
  rw [doWait_def] at ran
  obtain ⟨caller, m1, r1, ran1⟩ := run_bind_ok (a := getCurrentTask) ran
  clear ran
  obtain ⟨hm, _⟩ := getCurrentTask_run r1
  subst m1
  obtain ⟨c2, m2, r2, ran⟩ := run_bind_ok ran1
  clear ran1
  cases r2
  dsimp only at ran
  cases hp : ctx.kernel.process? tid.toProcessId with
  | none =>
    simp only [hp, Option.map_none, Option.toList_none, List.filter_nil, List.filterMap_nil,
      List.isEmpty_nil, ite_true] at ran
    exact .inl (pure_returns_run ran).1.symm
  | some p =>
    simp only [hp, Option.map_some, Option.toList_some] at ran
    by_cases parent : (ctx.kernel.parentProcess? p == some caller.process) = true
    · simp only [List.filter_cons, parent, ite_true, List.filter_nil] at ran
      cases hs : p.exitStatus with
      | none =>
        simp only [hs, Option.map_none, List.filterMap_cons_none, List.filterMap_nil, List.isEmpty_cons,
          Bool.false_eq_true, ite_false] at ran
        cases block_run ran
      | some es =>
        simp only [List.filterMap_cons, hs, Option.map_some, List.filterMap_nil] at ran
        obtain ⟨x, m3, r3, ran⟩ := run_bind_ok ran
        simp only [selectChild, List.isEmpty_nil, ite_true] at r3
        cases r3
        dsimp only at ran
        obtain ⟨own, m4, r4, ran⟩ := run_bind_ok ran
        split at ran
        · obtain ⟨_, m5, r5, _⟩ := run_bind_ok ran
          cases r5
        · obtain ⟨_, m5, r5, ran⟩ := run_bind_ok ran
          split at ran
          · obtain ⟨w, m6, r6, ran⟩ := run_bind_ok ran
            obtain ⟨b, m7, r7, ran⟩ := run_bind_ok ran
            cases b
            · simp only [Bool.not_false, ite_true] at ran
              exact .inr (.inl (pure_returns_run ran).1.symm)
            · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ran
              exact .inr (.inr (pure_returns_run ran).1.symm)
          · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
            exact .inr (.inr (pure_returns_run ran).1.symm)
    · simp only [List.filter_cons, parent, Bool.false_eq_true, ite_false, List.filter_nil,
        List.filterMap_nil, List.isEmpty_nil, ite_true] at ran
      exact .inl (pure_returns_run ran).1.symm

/-- A nonnegative value read from a returning exact-PID wait is the PID. -/
theorem exact_of_run {ctx after : Context} {tid : Tid} {addr v : BitVec 64} {n : Int}
    (small : tid.val < pidMaxLimit)
    (ran : (Wait4.resume (.pid tid) addr 0).run ctx = .ok (.returns v, after))
    (nv : n = v.toInt) (nonneg : 0 ≤ n) : n = Int.ofNat tid.val := by
  rcases wait_pid_value ran with rfl | rfl | rfl
  · have := errno_toInt_neg Errno.ECHILD; omega
  · have := errno_toInt_neg Errno.EFAULT; omega
  · rw [nv]; exact tid_toInt small

/-- A reply to PID 1's `wait4(tid, _, 0, _)` that records a nonnegative value records `tid`. -/
theorem reply_wait_exact {h s w u es answers c} {n : Int} {tid : Tid}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 61) (arg : c.args.arg1 = BitVec.ofNat 64 tid.val)
    (flags : c.args.arg3 = 0) (big : 1 < tid.val) (small : tid.val < pidMaxLimit)
    (res : c.result = some n) (nonneg : 0 ≤ n) : n = Int.ofNat tid.val := by
  obtain ⟨actor,num,raw,rval⟩ := c
  change actor = pid1 at pid
  subst actor
  obtain ⟨ref,_,number,regs,_⟩ := call_reply (e := ⟨s,.reply answers,u,es⟩) rfl call
  obtain ⟨found,phase,selected⟩ := ref_task ref
  obtain ⟨_,_,row,_,_⟩ := mi.pid1Ctx.pending found phase
  obtain ⟨_,usage⟩ := row.wait (number.symm.trans nr)
  rw [← regs] at usage
  obtain ⟨r,dispatch,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call rfl
  rw [nr] at dispatch
  obtain ⟨inner,last,tables,ran,kernel⟩ :=
    execute_wait_run small (by omega) arg flags usage inv.endpoint.noKvm dispatch
  have atTask : inner.kernel.task? pid1 = some ref.task := by
    rw [task?_eq_of_tables tables]; exact found
  rcases (wait_run_frame ran).2.2.2 with ⟨⟨v,out⟩,kept⟩ | ⟨out,x,t,en,wait,cur,lookup,_,blocked⟩
  · have same : r.kernel.task? pid1 = some ref.task := by
      rw [kernel]
      exact kept pid1 ref.task atTask (by rw [phase]; intro e w h; cases h)
    have quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false := by
      intro t get
      cases Option.some.inj (same.symm.trans get)
      exact inv.endpoint.pid1Quiet.not_pending found
    obtain ⟨value,_⟩ := Cleanup.completed_reply_observation call out quiet complete
    rw [out] at ran
    change rval = some v.toInt at value
    change rval = some n at res
    rw [res] at value
    exact exact_of_run small ran (Option.some.inj value) nonneg
  · have chosen : inner.kernel.current = some pid1 := tables.current.trans selected
    have stuck : ∀ t', r.kernel.task? pid1 = some t' → ∃ e w, t'.phase = .blocked e w := by
      intro t' get
      have ident := Option.some.inj (cur.symm.trans chosen)
      subst x
      rw [kernel,blocked,LinuxUserProofs.task?_setTask,if_pos rfl] at get
      cases get
      exact ⟨_,_,rfl⟩
    have noValue := complete_blocked out stuck complete
    obtain ⟨_,_,_,_,value⟩ := call_reply (e := ⟨s,.reply answers,u,es⟩) rfl call
    change rval = some n at res
    rw [res, noValue] at value
    cases value

/-- A resumed PID-1 wait blocked on `tid` with no options that records a nonnegative value
records `tid`. -/
theorem resume_wait_exact {s u : KernelState} {es answers c task entry addr} {n : Int} {tid : Tid}
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c)
    (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry (.child (.pid tid) addr 0))
    (quiet : task.signalPending = false) (noKvm : LinuxUserProofs.VM.NoKvm s.external)
    (small : tid.val < pidMaxLimit) (res : c.result = some n) (nonneg : 0 ≤ n) :
    n = Int.ofNat tid.val := by
  obtain ⟨_,_,_,_,_,_,_,_,value⟩ := call_resume (e := ⟨s,.resume pid1 answers,u,es⟩) rfl call
  obtain ⟨old,_,_,parked⟩ := resumed_wait_tables step found phase quiet noKvm
  obtain ⟨_,_,_,_,legacy⟩ := old
  have obs : (callValue u pid1).map BitVec.toInt = some n := value.symm.trans res
  cases hcv : callValue u pid1 with
  | none => rw [hcv] at obs; cases obs
  | some v' =>
    rw [hcv] at obs
    have nv : n = v'.toInt := (Option.some.inj obs).symm
    unfold callValue at hcv
    cases picked : u.external.task? pid1 with
    | none => rw [picked] at hcv; cases hcv
    | some t =>
      rw [picked] at hcv
      obtain ⟨notUser,_⟩ := legacy t picked
      change (match t.phase with
        | .user => some ((Machine.ThreadContext.capture u).get .rax)
        | .parked saved => some (saved.get .rax)
        | _ => none) = some v' at hcv
      split at hcv
      · exact (notUser (by assumption)).elim
      · rename_i saved mode
        obtain ⟨ctx,after,val,_,ran,savedEq,_⟩ := parked t picked saved mode
        have : v' = val := by
          rw [← Option.some.inj hcv, savedEq]
          exact complete_rax _ _
        subst this
        exact exact_of_run small ran nv nonneg
      · cases hcv

/-- `Pid1WaitExactResult` at one edge, from the machine invariant and the `KernelStop` record at
its source, and the routed no-stale fact. -/
theorem wait_exact_result_at {h : List Edge} {w : Cursor} {e : Edge} {c : Call} {n : Int} {tid : Tid}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (stop : Extra.KernelStop h e.before) (fresh : ∀ (t : Task) (entry : SyscallEntry) (addr usage : BitVec 64),
      e.before.external.task? pid1 = some t → t.phase ≠ .blocked entry (.child .stalePid addr usage))
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 61)
    (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (flags : c.args.arg3 = 0)
    (big : 1 < tid.val) (small : tid.val < pidMaxLimit)
    (res : c.result = some n) (nonneg : 0 ≤ n) : n = Int.ofNat tid.val := by
  rcases Contracts.Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · obtain ⟨s,d,u,es⟩ := e
    change d = .reply a at dec
    subst d
    exact reply_wait_exact inv mi step call pid nr arg flags big small res nonneg
  · rw [pid] at dec
    obtain ⟨_,task,entry,wt,found,phase,number,args,_⟩ := call_resume dec call
    have nr61 : Engine.syscallNumber entry.context = 61 := by
      apply BitVec.eq_of_toNat_eq
      rw [← number, nr]
      rfl
    obtain ⟨target, addr, usage, rfl⟩ := stop.child_of_blocked_wait4 found phase nr61
    obtain ⟨wargs, _⟩ := stop.blocked pid1 task entry _ found phase (.inl rfl)
    obtain ⟨_, _, _, _, zero, _, child', _, _, width, target'⟩ := wargs
    have first : (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 tid.val := by
      rw [← args]; exact arg
    rw [first] at width
    have small32 : tid.val < 2 ^ 32 := by unfold pidMaxLimit at small; omega
    have val : child'.val = tid.val := by
      rw [← width]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small32, Nat.mod_eq_of_lt (by omega : tid.val < 2 ^ 64)]
    have eq : child' = tid := by
      cases child'; cases tid; simp_all
    subst eq zero
    rcases target' with rfl | rfl
    · obtain ⟨s,d,u,es⟩ := e
      change d = .resume pid1 a at dec
      subst d
      exact resume_wait_exact step call found phase (inv.endpoint.pid1Quiet.not_pending found)
        inv.endpoint.noKvm small res nonneg
    · exact (fresh task entry addr 0 found phase).elim

theorem wait_exact_result {h : List Edge} {w : Cursor} {e : Edge} {c : Call} {n : Int} {tid : Tid}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (stop : Extra.KernelStop h e.before) (fresh : Pid1NoStaleWait)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 61)
    (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (flags : c.args.arg3 = 0)
    (big : 1 < tid.val) (small : tid.val < pidMaxLimit)
    (res : c.result = some n) (nonneg : 0 ≤ n) : n = Int.ofNat tid.val :=
  wait_exact_result_at inv mi stop (fresh inv) step call pid nr arg flags big small res nonneg

end ProvableZdr.Gate.Proof.Sub.MTruncate
