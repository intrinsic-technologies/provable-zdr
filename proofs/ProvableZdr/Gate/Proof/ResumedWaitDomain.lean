import ProvableZdr.Gate.Proof.ResumedWaitTables
import ProvableZdr.Gate.Proof.WaitReturnDomain

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls ProvableZdr.Gate.Contracts.Attempt Cleanup

/-- Reselecting the blocked parent changes PID 1's table entry. The original
task and process validity still determine whether the distinct child has gone. -/
private theorem reselected_wait_domain {k initial : KernelData} {task : Task} {entry : SyscallEntry} {tid : Tid}
    {ctx after : Context} {value addr} (tables : SameTables k initial)
    (calling : ctx.kernel = ({initial with current := some pid1} : KernelData).setTask pid1 {task with phase := .syscall entry})
    (different : tid ≠ pid1) (prior : ProcessDomain k (some tid))
    (parent : ∀ p, k.process? tid.toProcessId = some p → p.parentThread = some pid1)
    (leader : ∀ t, k.task? tid = some t → t.process = tid.toProcessId)
    (tasks : k.tasksValid = true) (groups : k.processesValid = true)
    (ran : (Wait4.resume (.pid tid) addr 0).run ctx = .ok (.returns value,after)) : ProcessDomain after.kernel none := by
  let caller := {task with phase := Task.Phase.syscall entry}
  have chosen : ctx.kernel.current = some pid1 := by rw [calling]; rfl
  have found : ctx.kernel.task? pid1 = some caller := by rw [calling,LinuxUserProofs.task?_setTask,if_pos rfl]
  have active : ctx.kernel.currentTask? = some caller := by simp [KernelData.currentTask?,chosen,found]
  have oldGroup (id) : ctx.kernel.process? id = k.process? id := by
    rw [calling]; exact process?_eq_of_tables tables id
  have oldTask (id) (mem : id ∈ ctx.kernel.tasks) : id = pid1 ∨ id ∈ k.tasks := by
    rw [calling] at mem
    rcases Std.TreeMap.mem_insert.mp mem with same | old
    · exact .inl (Std.LawfulEqCmp.eq_of_compare same).symm
    · exact .inr (tables.tasks ▸ old)
  have bounds : ProcessDomain ctx.kernel (some tid) := by
    constructor
    · intro id member
      rcases oldTask id member with init | old
      · exact .inl init
      · exact prior.task _ old
    · intro id member
      rw [calling] at member
      exact prior.group _ (tables.processes ▸ member)
  have absent (old : tid ∉ k.tasks) : tid ∉ ctx.kernel.tasks :=
    fun member => (oldTask tid member).elim different old
  cases child : ctx.kernel.process? tid.toProcessId with
  | none =>
    have missing := (oldGroup _).symm.trans child
    have noTask := absent (missing_wait_leader_absent missing leader tasks)
    have noGroup : tid.toProcessId ∉ ctx.kernel.processes := by
      intro mem
      have present := Std.TreeMap.mem_iff_isSome_getElem?.mp mem
      change (ctx.kernel.process? tid.toProcessId).isSome = true at present
      simp [child] at present
    rw [wait_missing_target active child addr] at ran
    cases ran
    constructor
    · intro id member
      rcases bounds.task id member with init | same
      · exact .inl init
      · exact (noTask (Option.some.inj same ▸ member)).elim
    · intro id member
      rcases bounds.group id member with init | same
      · exact .inl init
      · exact (noGroup (Option.some.inj same ▸ member)).elim
  | some proc =>
    have original := (oldGroup _).symm.trans child
    have owned : ctx.kernel.parentProcess? proc = some caller.process := by
      simp [KernelData.parentProcess?,parent _ original,found]
    cases status : proc.exitStatus with
    | none => have blocked := wait_live_child_blocks active child owned status ran; contradiction
    | some st =>
      have departed := ProcessDomain.departed tasks groups original (by simp [status])
      exact zombie_wait_domain_of_departed addr active child owned status bounds (absent departed) ran

/-- Every value-returning resume of the tracked child's wait leaves only PID 1
in the physical tables. The returned value may be ECHILD or post-reap EFAULT. -/
theorem resumed_wait_domain {s u : KernelState} {events answers task entry tid addr}
    (step : Engine.step P s (.resume pid1 answers) = .next u events)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry (.child (.pid tid) addr 0))
    (quiet : task.signalPending = false) (noKvm : LinuxUserProofs.VM.NoKvm s.external)
    (different : tid ≠ pid1) (prior : ProcessDomain s.external (some tid))
    (parent : ∀ p, s.external.process? tid.toProcessId = some p → p.parentThread = some pid1)
    (leader : ∀ t, s.external.task? tid = some t → t.process = tid.toProcessId)
    (tasks : s.external.tasksValid = true) (groups : s.external.processesValid = true)
    (returned : (callValue u pid1).isSome = true) : ProcessDomain u.external none := by
  obtain ⟨old,initial,tables,parked⟩ := resumed_wait_tables step found phase quiet noKvm
  obtain ⟨_,_,_,_,legacy⟩ := old
  obtain ⟨value,observed⟩ := Option.isSome_iff_exists.mp returned
  unfold callValue at observed
  cases picked : u.external.task? pid1 with
  | none => rw [picked] at observed; cases observed
  | some t =>
    rw [picked] at observed
    obtain ⟨notUser,_⟩ := legacy t picked
    change (match t.phase with
      | .user => some ((Machine.ThreadContext.capture u).get .rax)
      | .parked saved => some (saved.get .rax)
      | _ => none) = some value at observed
    split at observed
    · exact (notUser (by assumption)).elim
    · rename_i saved mode
      obtain ⟨ctx,after,_,calling,ran,_,_,_,_,members,processes⟩ := parked t picked saved mode
      have one := reselected_wait_domain tables calling different prior parent leader tasks groups ran
      exact one.of_domains members processes
    · cases observed

end ProvableZdr.Gate.Proof
