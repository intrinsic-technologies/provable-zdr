import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetry
import ProvableZdr.Gate.Proof.MachineProcsReturn
import ProvableZdr.Gate.Proof.MachineProcsSleep
import ProvableZdr.Gate.Proof.Machine.ProcessConnect
import ProvableZdr.Gate.Proof.Machine.ProcessDescriptors
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.ProcessExec
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessMappings
import ProvableZdr.Gate.Proof.Machine.ProcessLimits
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ProcessOpen
import ProvableZdr.Gate.Proof.Machine.ProcessSeek
import ProvableZdr.Gate.Proof.Machine.ProcessWrite
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.ProcessResume
import ProvableZdr.Gate.Proof.Machine.ProcessWait
import ProvableZdr.Gate.Proof.Machine.ProcessTaskCalls
import ProvableZdr.Gate.Proof.Machine.ProcessFork
import ProvableZdr.Gate.Proof.MachineProcsRun
import ProvableZdr.Gate.Proof.MachineProcsSwitch
import ProvableZdr.Gate.Proof.MachineProcsTrap
import ProvableZdr.Gate.Proof.Files.CreateRun
import ProvableZdr.Gate.Proof.Files.AttemptProcesses
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame

/-! Forward machine field for process table invariants. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Census.Prov

namespace Fields
namespace Procs

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : ∃ child : Option Tid, Procs.Facts s.external child := by
  exact ⟨none,ProvableZdr.Gate.Proof.Procs.boot loaded⟩

/-- A PID-1 SYSCALL whose saved number is 57 is the measured fork site `0x400214` with all of
RAX equal to 57, where the source fork clearance (`Extra.ForkClearAt`) applies. The program-position inputs are coverage's
`Pid1Phase.run_pid1` and `Pid1Phase.syscall_registers` leaves. -/
theorem fork_entry_clear_of_prior {h s w inputs u es} {after : KernelState} (clear : Extra.ForkClearAt s)
    (inv : Invariant installed h s w) (mi : MachineInv s) (past : CallSetup.PriorTransfers h)
    (table : Control.selected s →
      (Census.Prov.gateTable (Machine.ThreadContext.capture s).RIP.toNat).isSome →
      HoldsAt Census.Prov.gateTable h s (Machine.ThreadContext.capture s))
    (task : KernelData.UserExecution s.external pid1)
    (number : Engine.syscallNumber (Machine.ThreadContext.capture after) = 57)
    (row : ∃ t, u.external.task? pid1 = some t ∧
      t.phase = .syscall ⟨Machine.ThreadContext.capture after⟩)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ProcessDomain s.external none := by
  have source : s.external.task? pid1 = some task.task := Option.get_mem task.present
  have selected : Control.selected s := by
    refine ⟨task.selected,?_⟩
    rw [source]
    simp only [Option.any_some]
    exact task.user
  obtain ⟨t,found,phase⟩ := row
  rcases Census.run_pid1_direct inv selected step t found with
    user | ⟨entry,pending,issued⟩ | ⟨trap,trapped⟩ | ⟨work,exiting⟩
  · rw [phase] at user
    cases user
  · rw [phase] at pending
    cases pending
    obtain ⟨regs,rax⟩ := Pid1Phase.syscall_registers inv mi past
      selected issued.site (table selected (Census.gateTable_row_of_syscall issued.site))
    have saved : (Machine.ThreadContext.capture after).get .rax = s.regValue .rax := issued.rax
    have low : ((s.regValue .rax).setWidth 32).setWidth 64 = 57 := by
      have nr := number
      unfold Engine.syscallNumber at nr
      rw [saved] at nr
      exact nr
    have site := regs.row
    rw [low] at site
    have pc : s.RIP = 0x400214 := by
      apply BitVec.eq_of_toNat_eq
      simp [Coverage.syscallRows] at site
      simpa using site
    exact clear selected pc (rax.trans low)
  · rw [phase] at trapped
    cases trapped
  · rw [phase] at exiting
    cases exiting

/-- An unrepaired PID-1 trap with a default or ignored disposition cannot complete
fatal delivery to global init, including when a child is present. -/
theorem pid1_trapped_facts {h s w inputs after u es trap child} (inv : Invariant installed h s w)
    (mi : MachineInv s) (task : KernelData.UserExecution s.external pid1)
    (ran : Attempt.run P s task inputs = .trap trap after)
    (ref : KernelData.TaskAt after.external pid1) (facts : Procs.Facts after.external child)
    (selected : after.external.current = some pid1)
    (edge : Engine.trapped P after ref trap inputs.failingFrameGrowths = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  obtain ⟨host, groups, threads⟩ := Files.attempt_processes
    ProvableZdr.Gate.FrameProofs.generatedPlatformFrame inputs task (.inr (.inr ⟨trap, ran⟩))
  obtain ⟨init, found, group, _, _⟩ := mi.pid1.pid1Process.task
  have identity := threads pid1
  rw [show after.external.task? pid1 = some ref.task from Option.get_mem ref.present, found] at identity
  exact False.elim ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.trapped_init)
    ref ((Option.some.inj identity).trans group) (host.trans mi.pid1.pid1Process.rootNamespace)
    (fun p lookup => mi.defaultActions .namespaceInit p
      (by simpa only [KernelData.process?, groups] using lookup)) edge)

/-- An accepted unhandled trap stages the child’s group exit. -/
theorem trapped_facts {h s w inputs after u es tid trap child} (inv : Invariant installed h s w)
    (mi : MachineInv s) (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task inputs = .trap trap after)
    (ref : KernelData.TaskAt after.external tid) (facts : Procs.Facts after.external child)
    (selected : after.external.current = some tid)
    (edge : Engine.trapped P after ref trap inputs.failingFrameGrowths = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  by_cases parent : tid = pid1
  · subst parent
    exact pid1_trapped_facts inv mi task ran ref facts selected edge
  · have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
    obtain ⟨_,groups,threads⟩ := Files.attempt_processes platform inputs task (.inr (.inr ⟨trap,ran⟩))
    obtain ⟨init,found,root,_,_⟩ := mi.pid1.pid1Process.task
    have lead := threads pid1
    rw [found] at lead
    obtain ⟨t,row,phase⟩ := ProvableZdr.Gate.Proof.Procs.attempt_trap_phase inputs task ran
    cases Option.some.inj ((Option.get_mem ref.present).symm.trans row)
    cases held : after.external.task? pid1 with
    | none => rw [held] at lead; exact absurd lead (by simp)
    | some top =>
      rw [held] at lead
      have group : top.process = init.process := Option.some.inj lead
      refine ⟨child,ProvableZdr.Gate.Proof.Procs.child_trap_facts ref trap _ facts held (group.trans root)
        parent phase ?_ edge⟩
      intro p present
      exact mi.defaultActions _ p (by simpa only [KernelData.process?,groups] using present)

theorem step_run_of_prior {h s w u es inputs} (clear : Extra.ForkClearAt s)
    (inv : Invariant installed h s w) (mi : MachineInv s) (past : CallSetup.PriorTransfers h)
    (table : Control.selected s →
      (Census.Prov.gateTable (Machine.ThreadContext.capture s).RIP.toNat).isSome →
      HoldsAt Census.Prov.gateTable h s (Machine.ThreadContext.capture s))
    (step : Engine.step P s (.run inputs) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  obtain ⟨child,old⟩ := mi.procs
  rcases ProvableZdr.Gate.Proof.Procs.run_step_or_trapped
      ProvableZdr.Gate.FrameProofs.generatedPlatformFrame old
      (fun task after _ number row => fork_entry_clear_of_prior clear inv mi past table task number row step) step with
    done | ⟨tid,task,after,trap,ref,ran,facts,selected,edge⟩
  · exact ⟨child,done⟩
  · exact trapped_facts inv mi task ran ref facts selected edge

private def preservedCalls : List (BitVec 64) := [2, 3, 8, 9, 10, 11, 12, 33, 34, 35, 41, 42, 117, 119, 218, 228, 230, 293, 302, 318]

open ProvableZdr.Gate.Proof.Procs in
private theorem preserved_call {s u : KernelState} {tid nr raw answers r es child}
    (mi : MachineInv s) (old : Procs.Facts s.external child) (member : nr ∈ preservedCalls)
    (ran : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Procs.Facts u.external child := by
  simp only [preservedCalls, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OpenCall.completed mi old ran done_
  · exact descriptor_completed mi old (.inl rfl) ran done_
  · exact seek_completed mi old ran done_
  · exact MmapCall.completed mi old ran done_
  · exact mappings_completed mi old (.inl rfl) ran done_
  · exact mappings_completed mi old (.inr (.inl rfl)) ran done_
  · exact mappings_completed mi old (.inr (.inr rfl)) ran done_
  · exact descriptor_completed mi old (.inr rfl) ran done_
  · exact pause_completed old ran done_
  · exact sleep_completed mi old (.inl rfl) ran done_
  · exact socket_completed mi old ran done_
  · exact ConnectCall.completed mi old ran done_
  · exact task_setter_completed mi old (.inl rfl) ran done_
  · exact task_setter_completed mi old (.inr (.inl rfl)) ran done_
  · exact task_setter_completed mi old (.inr (.inr rfl)) ran done_
  · exact clock_completed mi old ran done_
  · exact sleep_completed mi old (.inr rfl) ran done_
  · exact pipe_completed mi old ran done_
  · exact prlimit_completed mi old ran done_
  · exact random_completed mi old ran done_

private theorem replyCensus : ∀ n ∈ childReplyNumbers,
    BitVec.ofNat 64 n ∈ preservedCalls ∨
    n = 57 ∨ n = 158 ∨ n = 16 ∨ n = 61 ∨ n = 62 ∨ n = 0 ∨ n = 19 ∨ n = 1 ∨ n = 20 ∨ n = 231 ∨ n = 59 := by
  decide

/-- Every reply except a fork preserves the source process bound. The fork
case exposes the dispatched call so the history can index the new bound by
the actual observed result. -/
theorem reply_facts_with_fork {h s w u es answers child} {goal : Prop} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : Procs.Facts s.external child)
    (selected : s.external.current ≠ none) (step : Engine.step P s (.reply answers) = .next u es)
    (ordinary : Procs.Facts u.external child → goal)
    (forked : ∀ {tid r} (call : KernelData.PendingSyscall s.external tid),
      s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context = 57 →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
        answers (Engine.cpuInfo P) = .ok r → Engine.completeSyscall P s tid r = .next u es → goal) : goal := by
  rcases reply_cases mi.seccomp step with ⟨idle, _⟩ | ⟨tid, current, branches⟩
  · exact (selected idle).elim
  · rcases branches with ⟨c, r, pending, ran, done_⟩ | exitStage | execStage | start
    · have listed : (Engine.syscallNumber c.entry.context).toNat ∈ childReplyNumbers := by
        by_cases init : tid = pid1
        · subst tid
          obtain ⟨_, found, phase⟩ := pendingSyscall_lookup c
          obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending found phase
          exact pid1_reply_census _ regs.1.allowed
        · exact child_reply_census _ (mi.childCalls.pending_number init c)
      rcases replyCensus _ listed with kept | fork | arch | ioctl | wait | kill | read | readv | write | writev | exitGroup | exec
      · exact ordinary (preserved_call mi old (by simpa using kept) ran done_)
      · exact forked c pending (BitVec.eq_of_toNat_eq fork) ran done_
      · exact ordinary (ProvableZdr.Gate.Proof.Procs.arch_completed mi old c (BitVec.eq_of_toNat_eq arch) ran done_)
      · exact ordinary (ProvableZdr.Gate.Proof.Procs.ioctl_completed mi old c (BitVec.eq_of_toNat_eq ioctl) ran done_)
      · exact ordinary (ProvableZdr.Gate.Proof.Procs.WaitCall.completed mi old c (BitVec.eq_of_toNat_eq wait) ran done_)
      · exact ordinary (ProvableZdr.Gate.Proof.Procs.KillCall.completed inv mi old c (BitVec.eq_of_toNat_eq kill) ran done_)
      · have nr : Engine.syscallNumber c.entry.context = 0 := BitVec.eq_of_toNat_eq read
        exact ordinary (ProvableZdr.Gate.Proof.Procs.TransferCall.readCompleted mi old c (nr ▸ ran) done_)
      · have nr : Engine.syscallNumber c.entry.context = 19 := BitVec.eq_of_toNat_eq readv
        exact ordinary (ProvableZdr.Gate.Proof.Procs.TransferCall.readvCompleted mi old c (nr ▸ ran) done_)
      · have nr : Engine.syscallNumber c.entry.context = 1 := BitVec.eq_of_toNat_eq write
        exact ordinary (ProvableZdr.Gate.Proof.Procs.TransferCall.writeCompleted mi old c (nr ▸ ran) done_)
      · have nr : Engine.syscallNumber c.entry.context = 20 := BitVec.eq_of_toNat_eq writev
        exact ordinary (ProvableZdr.Gate.Proof.Procs.TransferCall.writevCompleted mi old c (nr ▸ ran) done_)
      · exact ordinary (ProvableZdr.Gate.Proof.Procs.ExitGroupCall.completed mi old c (BitVec.eq_of_toNat_eq exitGroup) ran done_)
      · exact ordinary (ProvableZdr.Gate.Proof.Procs.ExecCall.completed mi old c (BitVec.eq_of_toNat_eq exec) ran done_)
    · obtain ⟨task, work, r, found, phase, ran, done_⟩ := exitStage
      cases stage : work.stage with
      | cleanup => exact ordinary (ProvableZdr.Gate.Proof.Procs.exit_cleanup_completed old current found phase stage ran done_)
      | release => exact ordinary (ProvableZdr.Gate.Proof.Procs.exit_release_completed mi old current found phase stage ran done_)
      | notify => exact ordinary (ProvableZdr.Gate.Proof.Procs.exit_notify_completed mi old current found phase stage ran done_)
    · obtain ⟨_, _, found, phase, _, _⟩ := execStage
      exact (ChildCases.noExecPhase mi found phase).elim
    · obtain ⟨_, _, _, _, found, phase, ran, done_⟩ := start
      exact ordinary (ProvableZdr.Gate.Proof.Procs.start_completed mi old found phase ran done_)

/-- Changed replies include kernel-changing or non-returning calls and exit stages.
An unchanged-kernel return permits signal delivery and rseq refresh. -/
theorem reply_changed_facts {h s w u es answers child} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : Procs.Facts s.external child)
    (selected : s.external.current ≠ none)
    (changed : ¬ ∃ tid, ∃ c : KernelData.PendingSyscall s.external tid, ∃ value log,
      s.external.pendingSyscall? tid = some c ∧
      Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
        (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) =
        .ok ⟨.returns value,s.external,log⟩ ∧
      c.task.signalPending = false ∧ c.task.rseqNotify = false)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  exact reply_facts_with_fork inv mi old selected step (fun facts => ⟨child,facts⟩)
    (ProvableZdr.Gate.Proof.Procs.fork_completed mi old)

theorem step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  obtain ⟨child,old⟩ := mi.procs
  have reached : ProvableZdr.Gate.Proof.Procs.ReachedFacts s.external child := ⟨old,old.noNotification⟩
  by_cases idle : s.external.current = none
  · rw [reached.idle_reply idle] at step
    contradiction
  by_cases unchanged : ∃ tid, ∃ c : KernelData.PendingSyscall s.external tid, ∃ value log,
      s.external.pendingSyscall? tid = some c ∧
      Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
        (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) =
        .ok ⟨.returns value,s.external,log⟩ ∧
      c.task.signalPending = false ∧ c.task.rseqNotify = false
  · obtain ⟨tid,c,v,log,pending,handler,quiet,refresh⟩ := unchanged
    have filters := mi.seccomp tid c.task (Option.get_mem c.present)
    have allow : Engine.seccompVerdict s.external c = .allow := by simp [Engine.seccompVerdict,filters]
    exact ⟨child,(ProvableZdr.Gate.Proof.Procs.unchanged_reply_facts reached c pending allow handler quiet refresh step).toFacts⟩
  · exact reply_changed_facts inv mi old idle unchanged step

/-- A pause can resume only with a pending signal. Its restart entry changes
the off-CPU task's phase while preserving both process tables' validity. -/
theorem resume_pause_facts {s u : KernelState} {tid t entry answers es child}
    (old : Procs.Facts s.external child) (noKvm : VM.NoKvm s.external)
    (found : s.external.task? tid = some t) (blocked : t.phase = .blocked entry .pause)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Procs.Facts u.external child := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  exact ProvableZdr.Gate.Proof.Procs.resume_pause old noKvm found blocked ran

/-- Expiry or interruption of a sleep, including a write to the remaining-time buffer. -/
theorem resume_sleep_facts {s u : KernelState} {tid t entry timer answers es child}
    (mi : MachineInv s) (old : Procs.Facts s.external child) (found : s.external.task? tid = some t)
    (blocked : t.phase = .blocked entry (.sleep timer))
    (step : Engine.step P s (.resume tid answers) = .next u es) : Procs.Facts u.external child := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  exact ProvableZdr.Gate.Proof.Procs.resume_sleep old mi.pid1.noKvm
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    mi.sockets found blocked ran

/-- Process preservation for retries outside PID 1's quiet sleep. -/
theorem resume_other_facts {h s w u es tid answers child} (inv : Invariant installed h s w)
    (mi : MachineInv s) (old : Procs.Facts s.external child)
    (other : ¬ ∃ task entry sleep, tid = pid1 ∧ s.external.task? pid1 = some task ∧
      task.phase = .blocked entry (.sleep sleep))
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  by_cases paused : ∃ t entry, s.external.task? tid = some t ∧ t.phase = .blocked entry .pause
  · obtain ⟨_, _, found, blocked⟩ := paused
    exact ⟨child, resume_pause_facts old mi.pid1.noKvm found blocked step⟩
  by_cases sleeping : ∃ t e timer, s.external.task? tid = some t ∧ t.phase = .blocked e (.sleep timer)
  · obtain ⟨_, _, _, found, blocked⟩ := sleeping
    exact ⟨child, resume_sleep_facts mi old found blocked step⟩
  · exact resume_retry_facts mi old paused sleeping step

theorem step_resume {h s w u es tid answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  obtain ⟨child,old⟩ := mi.procs
  have reached : ProvableZdr.Gate.Proof.Procs.ReachedFacts s.external child := ⟨old,old.noNotification⟩
  by_cases sleeping : ∃ task entry sleep, tid = pid1 ∧ s.external.task? pid1 = some task ∧
      task.phase = .blocked entry (.sleep sleep)
  · obtain ⟨t,entry,sleep,rfl,found,blocked⟩ := sleeping
    exact ⟨child,(ProvableZdr.Gate.Proof.Procs.pid1_sleep_facts reached mi.pid1.pid1Quiet mi.pid1.noKvm
      found blocked step).toFacts⟩
  · exact resume_other_facts inv mi old sleeping step

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  obtain ⟨child,old⟩ := mi.procs
  exact ⟨child, old.schedule mi.childCalls.gate.noExec
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step⟩

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  obtain ⟨child,old⟩ := mi.procs
  exact ⟨child,ProvableZdr.Gate.Proof.Procs.network_step step old⟩

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    ∃ child : Option Tid, Procs.Facts u.external child := by
  obtain ⟨child,old⟩ := mi.procs
  exact ⟨child,ProvableZdr.Gate.Proof.Procs.reap_step old mi.pid1.pid1Process step⟩

end Procs
end Fields

end ProvableZdr.Gate.Proof
