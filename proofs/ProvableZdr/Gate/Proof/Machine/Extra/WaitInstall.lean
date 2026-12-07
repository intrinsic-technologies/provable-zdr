import ProvableZdr.Gate.Proof.Machine.Extra.WaitOperands
import ProvableZdr.Gate.Proof.Machine.BlockedReply
import ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt

/-- The wait actually installed in the selected task by a blocking handler or retry. -/
def WaitInstalled (shape : Wait → Prop) (op : SysM Outcome) : Prop :=
  ∀ {ctx last : Context}, op.run ctx = .ok (.blocked,last) →
    ∃ tid task e w, last.kernel.current = some tid ∧ last.kernel.task? tid = some task ∧
      task.phase = .blocked e w ∧ shape w

theorem WaitInstalled.block {shape : Wait → Prop} (w : Wait) (fits : shape w) :
    WaitInstalled shape (block w) := by
  intro ctx last ran
  obtain ⟨_,tid,t,e,current,_,_,out⟩ := block_run_frame ran
  rw [out]
  exact ⟨tid,{t with phase := .blocked e w},e,w,current,by simp [task?_setTask],rfl,fits⟩

theorem WaitInstalled.bind {shape : Wait → Prop} {α} {op : SysM α} {tail : α → SysM Outcome}
    (finish : ∀ value, WaitInstalled shape (tail value)) : WaitInstalled shape (op >>= tail) := by
  intro ctx last ran
  obtain ⟨value, _, _, done_⟩ := run_bind_ok ran
  exact finish value done_

theorem WaitInstalled.impossible {shape : Wait → Prop} {op : SysM Outcome}
    (never : BlockEntry.NeverBlocks op) : WaitInstalled shape op := fun ran => (never ran).elim

theorem WaitInstalled.ite {shape : Wait → Prop} (c : Prop) [Decidable c] (a b : SysM Outcome)
    (yes : c → WaitInstalled shape a) (no : ¬ c → WaitInstalled shape b) :
    WaitInstalled shape (if c then a else b) := by split <;> solve_by_elim

/-- The measured PID-1 entries exclude writev on both issue and retry. -/
theorem measured_not_writev {entry} (measured : Coverage.MeasuredEntry entry) :
    Engine.syscallNumber entry.context ≠ 20 := by
  intro number
  obtain ⟨_,_,registers,_,_⟩ := measured
  have allowed := registers.allowed
  rw [number] at allowed
  exact (by decide : (20 : Nat) ∉ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318]) allowed

/-- PID 1 saves the issuing connect entry on a blocked VSOCK connect, including
when stack growth retries the handler before it installs the wait. -/
theorem connect_reply_operands {k answers cpu r task entry file}
    (call : KernelData.PendingSyscall k pid1) (sockets : OnlyVsockSockets k)
    (number : Engine.syscallNumber call.entry.context = 42)
    (ran : Syscalls.execute k 42 (Engine.syscallArguments call.entry.context) answers cpu = .ok r)
    (blocked : r.outcome = .blocked) (row : r.kernel.task? pid1 = some task)
    (phase : task.phase = .blocked entry (.socket (.vsock (.connect file)))) :
    ParentWaitArgs entry (.socket (.vsock (.connect file))) := by
  have saved := (BlockEntry.connect_catalog_block_entry call sockets ran blocked _ _ _ row phase).trans number
  simp [ParentWaitArgs,saved]

private theorem sleep_installs (e : SyscallEntry) (nr : Engine.syscallNumber e.context = 230) :
    WaitInstalled (ParentWaitArgs e) (Time.Nanosleep.execute
      (Time.Nanosleep.Arguments.decode (Engine.syscallArguments e.context))) := by
  unfold Time.Nanosleep.execute
  repeat' (try dsimp only) <;> first
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.throws _)
    | with_reducible apply WaitInstalled.block
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split
  all_goals simp_all [ParentWaitArgs,Time.Nanosleep.Arguments.decode]

private theorem child_block (target : WaitTarget) (addr usage : BitVec 64) :
    WaitInstalled (fun w => w = .child target addr usage) (block (.child target addr usage)) :=
  WaitInstalled.block (shape := fun w => w = .child target addr usage) _ rfl

private theorem wait_body_installs (target : WaitTarget) (addr usage : BitVec 64) (nohang : Bool) :
    WaitInstalled (fun w => w = .child target addr usage)
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
  intro ctx last run
  rw [doWait_def] at run
  obtain ⟨_, _, _, tail⟩ := run_bind_ok (a := getCurrentTask) run
  clear run
  obtain ⟨_, _, _, body⟩ := run_bind_ok tail
  clear tail
  dsimp only at body
  split at body
  · repeat' first
      | exact child_block _ _ _ body
      | solve | cases body
      | split at body
  · obtain ⟨⟨_,_,_⟩,_,_,choice⟩ := run_bind_ok body
    obtain ⟨_,_,_,usage⟩ := run_bind_ok choice
    split at usage
    · obtain ⟨_,_,bad,_⟩ := run_bind_ok usage
      cases bad
    · obtain ⟨_,_,_,stores⟩ := run_bind_ok usage
      apply BlockEntry.NeverBlocks.elim _ stores
      repeat' nonblocking_step

theorem WaitInstalled.widen {a b : Wait → Prop} {op} (frame : WaitInstalled a op)
    (imp : ∀ w, a w → b w) : WaitInstalled b op := by
  intro ctx last run
  obtain ⟨tid,t,e,w,cur,found,phase,fit⟩ := frame run
  exact ⟨tid,t,e,w,cur,found,phase,imp w fit⟩

private theorem wait_entry_installs (e : SyscallEntry) (nr : Engine.syscallNumber e.context = 61) :
    WaitInstalled (ParentWaitArgs e) (Wait4.execute (Engine.syscallArguments e.context)) := by
  have finish (target : WaitTarget) (n : Bool) :
      WaitInstalled (ParentWaitArgs e) ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
        target (Engine.syscallArguments e.context).arg2 (Engine.syscallArguments e.context).arg4 n) :=
    WaitInstalled.widen (wait_body_installs target _ _ n) (fun w eq => by subst w; exact ⟨nr,rfl,rfl⟩)
  unfold Wait4.execute
  repeat' (try dsimp only) <;> first
    | with_reducible exact finish _ _
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | split

/-- A newly blocked clock_nanosleep stores the caller's remainder exactly on a relative sleep. -/
theorem sleep_reply_operands {k answers cpu result} (call : KernelData.PendingSyscall k pid1)
    (nr : Engine.syscallNumber call.entry.context = 230)
    (ran : Syscalls.execute k 230 (Engine.syscallArguments call.entry.context) answers cpu = .ok result)
    (blocked : result.outcome = .blocked) :
    ∃ tid task e w, result.kernel.current = some tid ∧ result.kernel.task? tid = some task ∧
      task.phase = .blocked e w ∧ ParentWaitArgs call.entry w := by
  obtain ⟨_,_,_,body,out⟩ := blocked_catalog_body
    (op := fun raw => Time.Nanosleep.execute (Time.Nanosleep.Arguments.decode raw)) rfl ran blocked
  rw [out]
  exact sleep_installs _ nr body

/-- A newly blocked wait4 saves the two actual output pointers for this invocation. -/
theorem wait4_reply_operands {k answers cpu result} (call : KernelData.PendingSyscall k pid1)
    (nr : Engine.syscallNumber call.entry.context = 61)
    (ran : Syscalls.execute k 61 (Engine.syscallArguments call.entry.context) answers cpu = .ok result)
    (blocked : result.outcome = .blocked) :
    ∃ tid task e w, result.kernel.current = some tid ∧ result.kernel.task? tid = some task ∧
      task.phase = .blocked e w ∧ ParentWaitArgs call.entry w := by
  obtain ⟨_,_,_,body,out⟩ := blocked_catalog_body (op := Wait4.execute) rfl ran blocked
  rw [out]
  exact wait_entry_installs _ nr body

end ProvableZdr.Gate.Proof.Extra.KernelStop
