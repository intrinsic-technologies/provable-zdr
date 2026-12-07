import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.Machine.EngineForkHistory
import ProvableZdr.Gate.Contracts.Cleanup.ReturnedWait
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.Contracts.Attempt.Premises

/-! (K) A returned PID-1 `wait4` on the tracked child leaves no child task or process.

Cleanup's exact-PID wait either collects the child or fails. A failure can come after a real
reap (the status copy faults) or report that no such child exists. In both cases the
physical tables hold only PID 1 after the edge, whatever the returned value. This covers the
reply edge and the resumed edge of a blocked wait. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A reply to PID 1's `wait4(tid, _, _, _)` on the tracked child leaves only PID 1 in the
tables. The options and the rusage pointer are zero by PID 1's measured call row. -/
theorem reply_wait_alone {h s w u es answers c} {tid : Tid}
    (source : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 61) (returned : c.result.isSome = true)
    (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (tracked : outstandingChild h = some tid) :
    ProcessDomain u.external none := by
  obtain ⟨actor,num,raw,rval⟩ := c
  change actor = pid1 at pid
  subst actor
  obtain ⟨ref,_,number,regs,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply answers,u,es⟩) rfl call
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup ref
  obtain ⟨_,_,row,_,_⟩ := mi.pid1Ctx.pending found phase
  obtain ⟨flags,usage⟩ := row.wait (number.symm.trans nr)
  rw [← regs] at flags usage
  obtain ⟨lo,hi,_⟩ := ChildFds.engine_fork_origin source tracked
  obtain ⟨_,facts⟩ := mi.procs
  have parent := fun p (get : s.external.process? tid.toProcessId = some p) =>
    facts.parents _ p get (fun eq => by have same : tid.val = 1 := congrArg ProcessId.val eq; omega)
  exact Cleanup.returned_wait_reply_domain source step call rfl nr returned
    (Nat.zero_lt_of_lt lo) hi arg flags usage tracked parent (facts.leaders tid) facts.tasks facts.groups

/-- A resumed PID-1 wait blocked on the tracked child's exact PID, with no options, leaves only
PID 1 in the tables once it records a value. -/
theorem resume_wait_alone {h s w u es answers c task entry addr} {tid : Tid}
    (source : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (returned : c.result.isSome = true)
    (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry (.child (.pid tid) addr 0))
    (tracked : outstandingChild h = some tid) :
    ProcessDomain u.external none := by
  obtain ⟨lo,_,_⟩ := ChildFds.engine_fork_origin source tracked
  obtain ⟨_,facts⟩ := mi.procs
  have other : tid ≠ pid1 := fun eq => by have one : tid.val = 1 := congrArg Tid.val eq; omega
  have parent := fun p (get : s.external.process? tid.toProcessId = some p) =>
    facts.parents _ p get (fun eq => by have same : tid.val = 1 := congrArg ProcessId.val eq; omega)
  exact Cleanup.resumed_wait_observation_domain source step call returned found phase tracked
    other parent (facts.leaders tid) facts.tasks facts.groups

/-- Only PID 1 in the tables: no other task. -/
theorem alone_task {k : KernelData} {tid : Tid} (alone : ProcessDomain k none) (other : tid ≠ pid1) :
    k.task? tid = none := by
  cases hit : k.task? tid with
  | none => rfl
  | some t =>
    have impossible := alone.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit))
    exact nomatch impossible.resolve_left other

/-- A PID-1 `wait4` that returns the outstanding child's PID leaves only PID 1 in the tables.
The first argument names the child; a blocked wait is blocked on its exact PID with no
options. -/
theorem reap_alone_tracked {h : List Edge} {w : Cursor} (e : Edge) (tid : Tid)
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (reaps : Contracts.Attempt.Reaps tid e) (tracked : outstandingChild h = some tid)
    (arg : ∀ c, e.call = some c → c.args.arg1 = BitVec.ofNat 64 tid.val)
    (blocked : ∀ t entry w', e.before.external.task? pid1 = some t → t.phase = .blocked entry w' →
      ∃ addr, w' = .child (.pid tid) addr 0) :
    ProcessDomain e.after.external none := by
  obtain ⟨c,call,pid,nr,result⟩ := reaps
  have returned : c.result.isSome = true := by simp [result]
  rcases Contracts.Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · obtain ⟨s,d,u,es⟩ := e
    change d = .reply a at dec
    subst d
    exact reply_wait_alone inv mi step call pid nr returned (arg c call) tracked
  · rw [pid] at dec
    obtain ⟨_,task,entry,w',found,phase,_⟩ := Contracts.Attempt.call_resume dec call
    obtain ⟨addr,rfl⟩ := blocked task entry w' found phase
    obtain ⟨s,d,u,es⟩ := e
    change d = .resume pid1 a at dec
    subst d
    exact resume_wait_alone inv mi step call returned found phase tracked

end ProvableZdr.Gate.Proof.Sub.MTruncate
