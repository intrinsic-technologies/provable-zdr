import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls ProvableZdr.Gate.Contracts.Attempt

/-- A parked return and its physical table bounds refer to the same inner wait.
Only PID 1's task phase changes between the handler and the parked state. -/
def ParkedWaitTables (initial : KernelData) (task : Task) (entry : SyscallEntry)
    (tid : Tid) (addr : BitVec 64) (last : KernelData) : Prop :=
  ∀ t, last.task? pid1 = some t → ∀ saved, t.phase = .parked saved →
    ∃ (ctx after : Context) (value : BitVec 64), ctx.kernel = ({initial with current := some pid1} : KernelData).setTask pid1
          {task with phase := .syscall entry} ∧
      (Wait4.resume (.pid tid) addr 0).run ctx = .ok (.returns value,after) ∧ saved = entry.complete value ∧
      t.space = task.space ∧ last.spaces = after.kernel.spaces ∧ last.backing = after.kernel.backing ∧
      (∀ id ∈ last.tasks, id ∈ after.kernel.tasks) ∧ (∀ id ∈ last.processes, id ∈ after.kernel.processes)

set_option maxHeartbeats 1000000 in
/-- An exact-child retry that parks its caller has already completed the inner
wait. Installing the parked registers preserves both physical domains. -/
theorem resumeStep_wait_tables {src mid : Context} {v : BitVec 64} {task : Task} {entry : SyscallEntry} {tid : Tid}
    {addr : BitVec 64} (run : (Syscalls.resumeStep pid1).run src = .ok (v,mid))
    (found : src.kernel.task? pid1 = some task) (phase : task.phase = .blocked entry (.child (.pid tid) addr 0))
    (quiet : task.signalPending = false) : ParkedWaitTables src.kernel task entry tid addr mid.kernel := by
  unfold Syscalls.resumeStep at run
  obtain ⟨c0, m0, r0, run1⟩ := run_bind_ok run
  clear run
  cases r0
  simp only [found, phase, Syscalls.waitOperations] at run1
  by_cases notCur : (src.kernel.current == some pid1) = true
  · rw [if_pos notCur] at run1
    obtain ⟨_, _, r, _⟩ := run_bind_ok run1
    cases r
  rw [if_neg notCur] at run1
  -- A quiet caller cannot accept an interrupt answer.
  obtain ⟨ai, m1, rAI, run2⟩ := run_bind_ok run1
  clear run1
  obtain ⟨g, m1', rg, rAI'⟩ := run_bind_ok rAI
  clear rAI
  have aiCases : (∃ b, ai = some b) ∨ (ai = none ∧ m1 = src) := by
    cases g
    · have same := readIfNext_false_run rg
      subst same
      simp only [Bool.not_false, ite_true] at rAI'
      obtain ⟨hv, ha⟩ := pure_run rAI'
      exact .inr ⟨hv, ha⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at rAI'
      obtain ⟨hv, _⟩ := pure_run rAI'
      exact .inl ⟨_, hv⟩
  rcases aiCases with ⟨b, rfl⟩ | ⟨rfl, rfl⟩
  · simp only at run2
    obtain ⟨x, m2, rx, run3⟩ := run_bind_ok run2
    obtain ⟨rfl, rfl⟩ := pure_run rx
    simp only [quiet, Bool.not_false, Bool.and_self, ite_true] at run3
    obtain ⟨_, _, r, _⟩ := run_bind_ok run3
    cases r
  simp only at run2
  obtain ⟨x, m2, rx, run3⟩ := run_bind_ok run2
  clear run2
  obtain ⟨rfl, rfl⟩ := pure_run rx
  simp only [Bool.false_and, Bool.false_eq_true, ite_false] at run3
  obtain ⟨_, m3, rSet, run4⟩ := run_bind_ok run3
  clear run3
  have k3 := setKernel_run rSet
  obtain ⟨o, m4, rWait, run6⟩ := run_bind_ok run4
  clear run4
  obtain ⟨cur4, _, _, outcome⟩ := wait_run_frame rWait
  have cur3 : m3.kernel.current = some pid1 := by rw [k3]; rfl
  have task3 : m3.kernel.task? pid1 = some {task with phase := .syscall entry} := by
    rw [k3, LinuxUserProofs.task?_setTask, if_pos rfl]
  rcases outcome with ⟨⟨value, rfl⟩, keep⟩ | ⟨rfl, x, t, en, w, hx, ht, hph, hk4⟩
  · have task4 : m4.kernel.task? pid1 = some {task with phase := .syscall entry} :=
      keep pid1 _ task3 (by intro en w h; cases h)
    have curTask4 : m4.kernel.currentTask? = some {task with phase := .syscall entry} := by
      unfold KernelData.currentTask?; rw [cur4, cur3]; exact task4
    dsimp only at run6
    have run7 := run6
    clear run6
    cases hrc : Errno.restartCode? value with
    | some code =>
      simp only [hrc, quiet, Bool.not_false, Bool.and_true, ite_true] at run7
      obtain ⟨_, _, r, _⟩ := run_bind_ok run7
      cases r
    | none =>
      simp only [hrc, Bool.false_and, Bool.false_eq_true, ite_false] at run7
      obtain ⟨_, m7, rMod, run8⟩ := run_bind_ok run7
      clear run7
      obtain ⟨x7, t7, cur7, ht7, hk7⟩ := modifyCurrentTask_run rMod
      rw [cur4, cur3] at cur7
      cases cur7
      rw [task4] at ht7
      cases ht7
      obtain ⟨g8, m8, rG, run9⟩ := run_bind_ok run8
      clear run8
      cases rG
      rw [childWait_releaseOrder] at run9
      obtain ⟨_, m9, rRel, rRet⟩ := run_bind_ok run9
      clear run9
      have k9 := release_none_run rRel
      obtain ⟨_, hmid⟩ := pure_run rRet
      subst hmid
      rw [k9]
      intro t observed saved parked
      change m7.kernel.task? pid1 = some t at observed
      rw [hk7,LinuxUserProofs.task?_setTask,if_pos rfl] at observed
      cases observed
      cases parked
      refine ⟨m3,m4,value,k3,rWait,rfl,rfl,?_,?_,?_,?_⟩
      · change m7.kernel.spaces = _
        rw [hk7]; rfl
      · change m7.kernel.backing = _
        rw [hk7]; rfl
      · intro id member
        change id ∈ m7.kernel.tasks at member
        rw [hk7] at member
        rcases Std.TreeMap.mem_insert.mp member with same | previous
        · cases Std.LawfulEqCmp.eq_of_compare same
          exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some task4)
        · exact previous
      · intro id member
        change id ∈ m7.kernel.processes at member
        rw [hk7] at member
        exact member
  · rw [cur3] at hx
    cases hx
    rw [task3] at ht
    cases ht
    dsimp only at run6
    obtain ⟨t4, m6, rT, run7⟩ := run_bind_ok run6
    clear run6
    obtain ⟨hm6, ht4⟩ := getCurrentTask_run rT
    subst m6
    have curTask4 : m4.kernel.currentTask? = some {task with phase := .blocked en w} := by
      unfold KernelData.currentTask?
      rw [cur4, cur3, Option.bind_some, hk4, LinuxUserProofs.task?_setTask, if_pos rfl]
    rw [curTask4] at ht4
    cases ht4
    simp only [quiet, Bool.false_and, Bool.false_eq_true, ite_false] at run7
    obtain ⟨g8, m8, rG, run9⟩ := run_bind_ok run7
    clear run7
    cases rG
    rw [childWait_releaseOrder] at run9
    obtain ⟨_, m9, rRel, rRet⟩ := run_bind_ok run9
    clear run9
    have k9 := release_none_run rRel
    obtain ⟨_, hmid⟩ := pure_run rRet
    subst hmid
    rw [k9]
    intro t observed saved parked
    change m4.kernel.task? pid1 = some t at observed
    rw [hk4,LinuxUserProofs.task?_setTask,if_pos rfl] at observed
    cases observed
    cases parked

/-- Carry the parked witness through the driver's completion sweep. -/
theorem resume_release_wait_tables {k0 : KernelData} {task : Task} {entry : SyscallEntry} {tid : Tid} {addr : BitVec 64}
    (found : k0.task? pid1 = some task) (phase : task.phase = .blocked entry (.child (.pid tid) addr 0))
    (quiet : task.signalPending = false) (noKvm : LinuxUserProofs.VM.NoKvm k0)
    {source next : Context} {value : BitVec 64} (before : SameTables k0 source.kernel)
    (run : (withDriverReleaseOnCompletion pid1 (Syscalls.resumeStep pid1)).run source = .ok (value, next)) :
    ProvableZdr.Gate.Contracts.Attempt.ResumedWait k0 task entry tid addr next.kernel ∧
      ∃ initial, SameTables k0 initial ∧ ParkedWaitTables initial task entry tid addr next.kernel := by
  have foundS : source.kernel.task? pid1 = some task := (task?_eq_of_tables before pid1).trans found
  unfold withDriverReleaseOnCompletion at run
  obtain ⟨g, m0, rG, run1⟩ := run_bind_ok run
  clear run
  cases rG
  simp only [foundS] at run1
  obtain ⟨v, mid, rStep, run2⟩ := run_bind_ok run1
  clear run1
  obtain ⟨files, kvm, previous⟩ := resumeStep_wait rStep foundS phase quiet
  have noKvmMid : LinuxUserProofs.VM.NoKvm mid.kernel :=
    noKvm_of_tables noKvm (files.trans before.openFiles) (kvm.trans before.kvm)
  have nextEq : next = mid := by
    obtain ⟨g2, m2, rG2, run3⟩ := run_bind_ok run2
    clear run2
    cases rG2
    try dsimp only at run3
    split at run3
    · obtain ⟨_, m4, rRel, rRet⟩ := run_bind_ok run3
      have rel := LinuxUserProofs.VM.releaseUnheld_run_of_allKvmReferenced task.space mid noKvmMid.allKvmReferenced
      unfold Driver.releaseUnheld at rRel
      change Kvm.releaseUnheld task.space mid = _ at rRel
      rw [rel] at rRel
      cases rRel
      exact (pure_run rRet).2
    · exact (pure_run run3).2
  subst nextEq
  exact ⟨⟨source.kernel,before,files,kvm,previous⟩,source.kernel,before,resumeStep_wait_tables rStep foundS phase quiet⟩

/-- An accepted whole engine resume includes any successful stack growth,
the inner status copy and the driver sweep before PID 1 parks. -/
theorem resumed_wait_tables {s u : KernelState} {events answers task entry tid addr}
    (step : Engine.step P s (.resume pid1 answers) = .next u events)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry (.child (.pid tid) addr 0))
    (quiet : task.signalPending = false) (noKvm : LinuxUserProofs.VM.NoKvm s.external) :
    ProvableZdr.Gate.Contracts.Attempt.ResumedWait s.external task entry tid addr u.external ∧
      ∃ initial, SameTables s.external initial ∧ ParkedWaitTables initial task entry tid addr u.external := by
  obtain ⟨result,ran,final⟩ := resume_step_run step
  obtain ⟨v,last,run,kernel⟩ := syscalls_run_ok ran
  have closed := growing_stacks_post (withDriverReleaseOnCompletion pid1 (Syscalls.resumeStep pid1))
    (fun k => SameTables s.external k)
    (fun _ k => ProvableZdr.Gate.Contracts.Attempt.ResumedWait s.external task entry tid addr k ∧
      ∃ initial, SameTables s.external initial ∧ ParkedWaitTables initial task entry tid addr k)
    (fun _ _ _ same body => resume_release_wait_tables found phase quiet noKvm same body)
    (fun k id start count perm kind same => same.trans (sameTables_grow k id start count perm kind))
    (SameTables.refl _) run
  simpa only [final,kernel] using closed

end ProvableZdr.Gate.Proof
