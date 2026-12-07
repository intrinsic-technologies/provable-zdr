import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupWait
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseOrdinary

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.ChildExitCommitments
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Procs KfSigkill
open Files.WriteActions (KernelKeeps)

theorem tables {k u} (h : ChildExitCommitments k) (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes) :
    ChildExitCommitments u := h.setter (.of_tables tasks groups)

private theorem memory {k u} (h : ChildExitCommitments k) (frame : MemoryFrame k u) : ChildExitCommitments u := by
  cases frame; exact h.tables rfl rfl

private theorem grow (k : KernelData) id addr n perm kind (h : ChildExitCommitments k) :
    ChildExitCommitments (StackGrowth.grow k id addr n perm kind) := by
  unfold StackGrowth.grow; split <;> exact h.tables rfl rfl

private theorem taskEdit (f : Task → Task) (view : ∀ t, taskSignalView (f t) = taskSignalView t) :
    KernelKeeps ChildExitCommitments (modifyCurrentTask f) := by
  intro c l out h ran
  obtain ⟨tid,t,_,row,eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact h.setter (setter_setTask (.refl _) row (view t))

private theorem dispatch {k nr raw answers cpu r handler} (_old : ChildExitCommitments k)
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) → ChildExitCommitments last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ChildExitCommitments r.kernel :=
  (dispatch_rel (R := ChildExitCommitments) (post := fun _ => True) which (fun run => ⟨body run, trivial⟩)
    (fun m q => m.tables q.tasks q.processes) ran).1

theorem returning {k nr raw answers cpu r} (old : ChildExitCommitments k)
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out,last) → ChildExitCommitments last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ChildExitCommitments r.kernel := by
  apply dispatch old which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := returning_run run
  exact body accepted


private theorem wait {k : KernelData} {child raw out l answers cpu}
    (h : ChildExitCommitments k) (facts : Facts k child)
    (ran : (growingStacks (Wait4.execute raw)).run ⟨k,answers,[],none,cpu⟩ = .ok (out,l)) :
    ChildExitCommitments l.kernel := by
  apply KernelFrame.stack_retries (Q := fun _ g => ChildExitCommitments g) _ ran
  intro c last out growing body
  let S := fun g => ExitCommit.Rows g ∧ ∀ q, GroupOpen g q
  let Q := fun (_ : Outcome) g => ChildExitCommitments g
  have scan (target addr usage nohang) : Execs.Outcomes S Q
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
    intro ctx last out prior step
    change ChildExitCommitments last.kernel
    cases WaitCall.scan step with
    | unchanged v same => exact same ▸ prior.1.1
    | parked blocked => exact prior.1.1.setter (SetterFrame.blocking _ blocked)
    | reaped v caller pid g total _ group _ zombie copied =>
      exact (ExitCommit.memory (ExitCommit.reap prior.1 prior.2 group zombie) copied).1
  have execute : Execs.Outcomes S Q (Wait4.execute raw) := by
    unfold Wait4.execute
    repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
      | with_reducible exact scan ..
      | with_reducible apply Execs.Outcomes.ret (fun _ old => old.1.1)
      | with_reducible apply Execs.Outcomes.stop_bind
      | with_reducible apply Execs.Outcomes.stop
      | split
  have quiet := growing.quiet
  exact execute ⟨⟨h.tables quiet.tasks quiet.processes,facts.leaders.of_tables quiet.tasks⟩,
    fun _ => GroupOpen.of_tables quiet.tasks quiet.processes (GroupOpen.of_valid facts.tasks)⟩ body

set_option maxHeartbeats 800000 in
theorem simple {k nr raw answers cpu r child} (m : ChildExitCommitments k) (sockets : OnlyVsockSockets k) (facts : Facts k child)
    (member : nr.toNat ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ChildExitCommitments r.kernel := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show nr = 2 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨tasks,_,_,groups,_⟩ := Files.open_dispatch_process_tables ran
    exact m.tables tasks groups
  · rw [show nr = 3 from BitVec.eq_of_toNat_eq h] at ran
    have eq := (ProcOpen.close_dispatch_frames sockets ran).1
    exact m.tables (congrArg Prod.snd eq) (congrArg (fun x => x.1.1) eq)
  · rw [show nr = 8 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.Seek.dispatch_all ran).1
  · rw [show nr = 9 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.MmapCall.dispatch ran).1
  · rw [show nr = 10 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.VirtualMemory.dispatch (.inl rfl) ran).1
  · rw [show nr = 11 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.VirtualMemory.dispatch (.inr (.inl rfl)) ran).1
  · rw [show nr = 12 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.VirtualMemory.dispatch (.inr (.inr rfl)) ran).1
  · rw [show nr = 33 from BitVec.eq_of_toNat_eq h] at ran
    apply m.setter (dup2_dispatch_from_placement ?_ sockets ran).1
    intro c last v accepted
    rcases Installs.dup2_run _ accepted with same | ⟨table, caller, descriptor, _, _, _, how⟩
    · exact .inl same
    · exact .inr ⟨_,_,_,how⟩
  · rw [show nr = 34 from BitVec.eq_of_toNat_eq h] at ran
    exact dispatch m (handler := fun _ => Pause.execute) rfl (fun r => m.setter (SetterFrame.blocking _ r)) ran
  · rw [show nr = 42 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.VsockCall.dispatch sockets ran)
  · rw [show nr = 61 from BitVec.eq_of_toNat_eq h] at ran
    exact dispatch m (handler := fun a => growingStacks (Wait4.execute a)) rfl
      (fun r => wait m facts r) ran
  · rw [show nr = 117 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨groups,tasks,_⟩ := CredentialFrame.dispatch (.inl rfl) ran
    have same : r.kernel.processes = k.processes := congrArg Prod.fst groups
    exact m.setter ⟨tasks, fun q => by simp only [KernelData.process?, same]⟩
  · rw [show nr = 119 from BitVec.eq_of_toNat_eq h] at ran
    obtain ⟨groups,tasks,_⟩ := CredentialFrame.dispatch (.inr rfl) ran
    have same : r.kernel.processes = k.processes := congrArg Prod.fst groups
    exact m.setter ⟨tasks, fun q => by simp only [KernelData.process?, same]⟩
  · rw [show nr = 218 from BitVec.eq_of_toNat_eq h] at ran
    exact returning m (fun a => SetTidAddress.execute a.arg1) rfl (fun r => tid_address_preserves _ (taskEdit (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl)) m r) ran
  · rw [show nr = 230 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.SleepCall.dispatch ran)
  · rw [show nr = 293 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.PipeCreate.dispatch ran).1
  · rw [show nr = 302 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.prlimit ran).1
  · rw [show nr = 318 from BitVec.eq_of_toNat_eq h] at ran
    exact m.setter (SetterFrame.Random.dispatch ran).1


open Files.WriteActions.KernelKeeps in
private theorem clock (args : Time.ClockGettime.Arguments) :
    KernelKeeps ChildExitCommitments (Time.ClockGettime.execute args) := by
  have readTime (clock : Clock) : Files.WriteActions.KernelKeeps ChildExitCommitments (Time.readTime clock) := by
    intro ctx last v h ran
    obtain ⟨time, kernel⟩ := Contracts.Sink.read_time_kernel ran
    exact kernel ▸ memory h (.update _ _ time rfl)
  have write (addr bytes full) : Files.WriteActions.KernelKeeps ChildExitCommitments (writeUserBytes addr bytes full) :=
    fun h ran => memory h (.write ran)
  have clockRead (id : Nat) : Files.WriteActions.KernelKeeps ChildExitCommitments
      ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) :=
    fun h ran => (privconst% ProvableZdr.Gate.Proof.Machine.ProcessClock ProvableZdr.Gate.Proof.Procs.read_clock) id ran ▸ h
  have accounting (pid : ProcessId) (f : Process → Process) (same : ∀ p, (f p).groupExit = p.groupExit) :
      Files.WriteActions.KernelKeeps ChildExitCommitments (modifyKernel fun k => k.modifyProcess pid f) := by
    rintro ctx _ _ h ⟨⟩; exact h.frame (fun _ => rfl) (fun q => by
      unfold groupExitOf
      rw [SigStep.process?_modifyProcess']
      split
      · cases atP : ctx.kernel.process? q.toProcessId <;> simp_all
      · rfl)
  -- lean-x86: `execute` reads the clock through `Choice.read` (a leading-error answer,
  -- discarded when taken, then `readTime`).
  have reading (c : Clock) : Files.WriteActions.KernelKeeps ChildExitCommitments
      (Time.ClockGettime.Choice.read c) := by
    unfold Time.ClockGettime.Choice.read readLeadingError? peekError? peekAnswer?
    repeat' first
      | with_reducible apply readTime
      | with_reducible apply discarded
      | with_reducible exact KernelKeeps.answer (base := ChildExitCommitments)
      | ((try dsimp only) <;> first
        | with_reducible exact KernelKeeps.getState (base := ChildExitCommitments)
        | with_reducible apply KernelKeeps.ret (base := ChildExitCommitments)
        | with_reducible apply KernelKeeps.stop (base := ChildExitCommitments)
        | with_reducible apply KernelKeeps.branch (base := ChildExitCommitments)
        | with_reducible refine KernelKeeps.seq (base := ChildExitCommitments) ?_ (fun _ => ?_)
        | split)
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply readTime
    | with_reducible apply reading
    | with_reducible apply clockRead
    | with_reducible apply write
    | with_reducible exact taskEdit _ (fun _ => rfl)
    | (with_reducible apply accounting <;> intro <;> rfl)
    | ((try dsimp only) <;> first
      | with_reducible exact KernelKeeps.task (base := ChildExitCommitments)
      | with_reducible exact KernelKeeps.process (base := ChildExitCommitments)
      | with_reducible exact KernelKeeps.getState (base := ChildExitCommitments)
      | with_reducible exact KernelKeeps.answer (base := ChildExitCommitments)
      | with_reducible apply KernelKeeps.ret (base := ChildExitCommitments)
      | with_reducible apply KernelKeeps.stop (base := ChildExitCommitments)
      | with_reducible apply KernelKeeps.branch (base := ChildExitCommitments)
      | with_reducible refine KernelKeeps.seq (base := ChildExitCommitments) ?_ (fun _ => ?_)
      | split)


theorem other {s : KernelState} {tid answers r} (mi : MachineInv s) (old : ChildExitCommitments s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [16,41,158,228])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ChildExitCommitments r.kernel := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h
  · have nr := BitVec.eq_of_toNat_eq (y := 16#64) h
    apply dispatch old (handler := fun raw => growingStacks (Ioctl.execute (.decode raw))) rfl _ (nr ▸ ran)
    exact fun run => (ioctl_body_preserves _ grow memory (fun _ h => h) old (ChildCases.ioctlSite mi call nr) run).1
  · rw [BitVec.eq_of_toNat_eq (y := 41#64) h] at ran
    apply returning old (fun a => Socket.Create.execute (.decode a)) rfl _ ran
    exact fun run => Installs.socket_preserves_at ChildExitCommitments (fun _ _ _ held _ => held)
      (fun _ _ _ _ _ _ _ held _ => held) _ old run
  · obtain ⟨_,rfl | rfl⟩ := arch_result mi call (BitVec.eq_of_toNat_eq h) ran
    · exact old
    · obtain ⟨_,row,ph⟩ := pendingSyscall_lookup call
      exact old.setter (setter_setTask (.refl _) row (by simp [taskSignalView,Task.exitWork,ph]))
  · rw [BitVec.eq_of_toNat_eq (y := 228#64) h] at ran
    apply returning old (fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl _ ran
    exact fun run => KernelFrame.stack_retries (Q := fun _ k => ChildExitCommitments k)
      (fun g body => clock _ (old.tables g.quiet.tasks g.quiet.processes) body) run

end ProvableZdr.Gate.Proof.Extra.EngineReplay.ChildExitCommitments
