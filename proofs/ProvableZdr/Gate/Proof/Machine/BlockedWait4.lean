import ProvableZdr.Gate.Contracts.Coverage.BlockedWait
import ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Attempt

private def BlocksOnChild (op : SysM Outcome) : Prop :=
  ∀ {ctx last : Context}, op.run ctx = .ok (.blocked, last) →
    ∃ tid task entry target status usage, ctx.kernel.current = some tid ∧
      ctx.kernel.task? tid = some task ∧ task.phase = .syscall entry ∧
      last.kernel = ctx.kernel.setTask tid {task with phase := .blocked entry (.child target status usage)}

private theorem child_block (target address usage) : BlocksOnChild (block (.child target address usage)) := by
  intro ctx last run
  obtain ⟨_, tid, t, en, current, found, phase, out⟩ := block_run_frame run
  exact ⟨tid,t,en,target,address,usage,current,found,phase,out⟩

private theorem wait_body (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) :
    BlocksOnChild ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target address usage nohang) := by
  intro ctx last run
  rw [doWait_def] at run
  obtain ⟨caller, mid, got, tail⟩ := run_bind_ok (a := getCurrentTask) run
  clear run
  obtain ⟨same, _⟩ := getCurrentTask_run got
  subst mid
  obtain ⟨_, _, state, run⟩ := run_bind_ok tail
  clear tail
  cases state
  dsimp only at run
  split at run
  · repeat' first | exact child_block _ _ _ run | (solve | cases run) | split at run
  · obtain ⟨⟨pid, child, status⟩, m1, _, selection⟩ := run_bind_ok run
    clear run
    obtain ⟨own, m2, _, account⟩ := run_bind_ok selection
    clear selection
    split at account
    · obtain ⟨_, _, bad, _⟩ := run_bind_ok account
      cases bad
    · obtain ⟨_, _, _, stores⟩ := run_bind_ok account
      clear account
      refine BlockEntry.NeverBlocks.elim ?_ stores
      repeat' nonblocking_step

private theorem wait_entry (raw : RawArguments) : BlocksOnChild (Wait4.execute raw) := by
  intro ctx last run
  unfold Wait4.execute at run
  dsimp only at run
  repeat' first
    | solve | cases run
    | solve | exact wait_body _ _ _ _ run
    | (simp only [pure_bind] at run; exact wait_body _ _ _ _ run)
    | split at run

/-- A blocked wait4 reply can change only the caller's row and installs a child wait.
This applies for every raw PID and options word admitted by the handler. -/
theorem SendWaitNumber.wait4 {k : KernelData} {raw answers cpu r}
    (old : SendWaitNumber k) (ran : Syscalls.execute k 61 raw answers cpu = .ok r)
    (blocked : r.outcome = .blocked) : SendWaitNumber r.kernel := by
  obtain ⟨ctx, last, tables, body, result⟩ := blocked_catalog_body
    (op := Wait4.execute) rfl ran blocked
  obtain ⟨tid,t,e,target,status,usage,_,_,_,eq⟩ := wait_entry raw body
  rintro entry it ⟨task, found, send⟩
  rw [result,eq,task?_setTask] at found
  split at found
  · cases found
    cases send
  · exact old entry it ⟨task, by simpa only [KernelData.task?,tables.tasks] using found, send⟩

end ProvableZdr.Gate.Proof.Coverage
