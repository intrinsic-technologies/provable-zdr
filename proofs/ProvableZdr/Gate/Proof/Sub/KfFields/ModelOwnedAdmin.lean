import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedResume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerBytes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorWait
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessRandom

namespace ProvableZdr.Gate.Proof.Sub.KfFields.OwnedAdmin
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls Walk OwnerRetry Files.WriteActions.KernelKeeps

theorem start {s : KernelState} (mi : MachineInv s) (old : ModelMappingOwned s.external) : OwnerRetry.State s.external :=
  ⟨old, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩

theorem growth {k u : KernelData} (g : Grows k u) (h : OwnerRetry.State k) : OwnerRetry.State u :=
  g.induct_state h fun _ id a n r hit prev => by
    have owned := grows_owned (.grow .refl id a n r hit) prev.1
    unfold StackGrowth.grow at owned ⊢
    split at owned <;> rename_i eq <;> simp only [eq,ite_true] <;>
      exact ⟨owned,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩

theorem growing {α : Type} {op : SysM α} (keep : OwnerRetry.Keeps op) : OwnerRetry.Keeps (growingStacks op) :=
  fun h ran => stack_retries (Q := fun _ k => OwnerRetry.State k) (fun grew inner => keep (growth grew h) inner) ran

private theorem task (f : Task → Task) (sid : ∀ t, (f t).space = t.space) (phase : ∀ t, (f t).phase = t.phase)
    (group : ∀ t, (f t).process = t.process) : OwnerRetry.Keeps (modifyCurrentTask f) := by
  intro c last v held ran
  obtain ⟨id, t, _, row, eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  refine ⟨owned_set held.1 row (sid t) (fun h => by simpa only [Task.holdsResources,Task.exitWork,phase] using h),
    ⟨held.2.1.root,?_,held.2.1.actions⟩,⟨held.2.2.1.files,held.2.2.1.vms⟩,held.2.2.2⟩
  rw [task?_setTask]
  split
  · subst id; simpa only [row, Option.map_some, group] using held.2.1.init
  · exact held.2.1.init

private theorem wait (raw : RawArguments) : OwnerRetry.Keeps (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact OwnerRetry.doWait _ _ _ _
    | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := OwnerRetry.State)
    | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := OwnerRetry.State)
    | with_reducible refine seq (stop _) (fun _ => ?_)
    | split

private theorem connect (args : Socket.Connect.Arguments) : OwnerRetry.Keeps (Socket.Connect.execute args) := by
  intro c last out held ran
  apply Procs.ConnectCall.body_preserves (S := OwnerRetry.State) (Q := fun _ k => OwnerRetry.State k)
    (fun _ {_} h => h) _ (fun _ => OwnerRetry.block _) args ⟨held,held.2.2.2⟩ ran
  intro id st ctx last v h op
  have sock := Files.PreservesProtocols.setState id st h.2.2.2 op
  cases op; exact tables h (sock := sock)

private theorem randomEffect {k : KernelData} {args bs result} (h : OwnerRetry.State k)
    (ran : Getrandom.complete k args bs = some result) : OwnerRetry.State result.kernel := by
  let u : KernelData := if !args.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k
  have ready : OwnerRetry.State u := by unfold u; split <;> exact tables h
  unfold Getrandom.complete at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ran
  obtain ⟨_, _, rest⟩ := ran
  split at rest <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  · obtain ⟨_, _, rfl⟩ := rest
    exact ready
  · obtain ⟨next, copied, rfl⟩ := rest
    exact stores ready (.copy copied)

private theorem random (args : Getrandom.Arguments) : OwnerRetry.Keeps (Getrandom.execute args) := by
  unfold Getrandom.execute
  repeat' first
    | (with_reducible apply effect; exact randomEffect (by assumption) (by assumption))
    | ((try dsimp only) <;> first
      | with_reducible exact OwnerRetry.read Reads.space
      | with_reducible exact OwnerRetry.read (Reads.fault ..)
      | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.ProcessRandom ProvableZdr.Gate.Proof.Procs.random_bytes) _
      | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.ProcessRandom ProvableZdr.Gate.Proof.Procs.random_choice) _ _
      | with_reducible apply Files.WriteActions.KernelKeeps.access (base := OwnerRetry.State)
      | with_reducible refine Procs.action_inspect _ (fun _ saved => ?_)
      | with_reducible exact answer
      | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := OwnerRetry.State)
      | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := OwnerRetry.State)
      | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := OwnerRetry.State)
      | with_reducible refine seq ?_ (fun _ => ?_)
      | split)

private theorem clock (args : Time.ClockGettime.Arguments) : OwnerRetry.Keeps (Time.ClockGettime.execute args) := by
  have readTime (cl : Clock) : OwnerRetry.Keeps (Time.readTime cl) := by
    intro ctx last v h ran
    obtain ⟨_, eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]; exact tables h
  have write (addr bytes full) : OwnerRetry.Keeps (writeUserBytes addr bytes full) := fun h ran => OwnerRetry.write ran h
  have clockRead (id : Nat) : OwnerRetry.Keeps
      ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) :=
    OwnerRetry.read ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessClock ProvableZdr.Gate.Proof.Procs.read_clock) id)
  have account (pid : ProcessId) (f : Process → Process) (actions : ∀ p, (f p).signalActions = p.signalActions) :
      OwnerRetry.Keeps (modifyKernel fun k => k.modifyProcess pid f) := by
    rintro _ _ _ h ⟨⟩
    exact tables h (ready := (Handled.modifyProcess _ pid f actions).ready h.2.1)
  have sample (v : Option Nat) : OwnerRetry.Keeps (modifyCurrentTask fun t => {t with processCpuSample := v}) := task (fun t => {t with processCpuSample := v}) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL`, then `readTime`
  -- (as ProcessClock's `clock_body_of_writes`).
  have choice (cl : Clock) : OwnerRetry.Keeps (Time.ClockGettime.Choice.read cl) := by
    have discardAnswer : OwnerRetry.Keeps (discard readAnswer : SysM PUnit) := by
      rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
      cases answers <;> cases ran; exact prior
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply readTime
      | with_reducible exact Files.WriteActions.KernelKeeps.peekError
      | exact discardAnswer
      | ((try dsimp only) <;> first
        | with_reducible exact getState
        | with_reducible exact answer
        | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := OwnerRetry.State)
        | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := OwnerRetry.State)
        | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := OwnerRetry.State)
        | with_reducible refine seq ?_ (fun _ => ?_)
        | split)
  unfold Time.ClockGettime.execute
  repeat' (try dsimp only) <;> first
    | with_reducible apply readTime | with_reducible apply clockRead | with_reducible apply choice
    | with_reducible apply write
    | with_reducible exact sample _
    | (with_reducible apply account; intro; rfl)
    | with_reducible exact Files.WriteActions.KernelKeeps.task
    | with_reducible exact process | with_reducible exact getState | with_reducible exact answer
    | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := OwnerRetry.State) | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := OwnerRetry.State) | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := OwnerRetry.State)
    | with_reducible refine seq ?_ (fun _ => ?_) | split

private theorem ownRelease {k u : KernelData} {fd es} (h : OwnerRetry.State k)
    (ok : k.releaseOpenFileCheckedE fd = .ok (u,es)) : OwnerRetry.State u :=
  OwnerRetry.releaseOne h ok

/-- Administrative replies preserve task-space ownership through descriptor replacement,
user copies, wait reaping, task credentials, and checkpoint blocking. -/
theorem dispatch {s : KernelState} {tid answers r} (mi : MachineInv s) (old : ModelMappingOwned s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [3,8,33,42,61,117,119,158,218,228,230,302,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : ModelMappingOwned r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  have h := start mi old
  suffices result : OwnerRetry.State r.kernel from result.1
  have free {k} (g : OwnerRetry.State k) := g.2.2.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n | n | n | n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
    apply dispatch_noKvm free (handler := Handler.returning fun a => Syscalls.Files.Close.execute (.decode a)) rfl _ ran
    intro last out body
    obtain ⟨_, inner, _⟩ := returning_run body
    rcases Files.close_run_selected _ inner with eq | ⟨caller, f, es, _, closed⟩
    · exact eq ▸ h
    · exact ownRelease (tables h) closed
  · rw [show Engine.syscallNumber call.entry.context = 8 from BitVec.eq_of_toNat_eq n] at ran
    apply returning_noKvm h free (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl _ ran
    apply Procs.Seek.body_preserves
    intro k id file h found offset
    exact tables h (free := VM.noKvm_setOpenFileOffset h.2.2.1 id file offset (h.2.2.1.files id file found))
  · rw [show Engine.syscallNumber call.entry.context = 33 from BitVec.eq_of_toNat_eq n] at ran
    apply dispatch_noKvm free (handler := Handler.returning fun a => Syscalls.Files.Dup2.execute (.decode a)) rfl _ ran
    intro last out body
    obtain ⟨_, inner, _⟩ := returning_run body
    rcases Installs.dup2_run _ inner with eq | ⟨_,caller,d,_,_,_,placed | ⟨f,es,closed⟩⟩
    · exact eq ▸ h
    · rw [placed]; exact tables h
    · exact ownRelease (tables h) closed
  · rw [show Engine.syscallNumber call.entry.context = 42 from BitVec.eq_of_toNat_eq n] at ran
    apply dispatch_noKvm free (handler := fun a => growingStacks (Socket.Connect.execute (.decode a))) rfl _ ran
    exact fun body => growing (connect _) h body
  · rw [show Engine.syscallNumber call.entry.context = 61 from BitVec.eq_of_toNat_eq n] at ran
    apply dispatch_noKvm free (handler := fun a => growingStacks (Wait4.execute a)) rfl _ ran
    exact fun body => growing (wait _) h body
  · rw [show Engine.syscallNumber call.entry.context = 117 from BitVec.eq_of_toNat_eq n] at ran
    exact returning_noKvm h free (f := Setresid.execute .user) rfl
      (Procs.setresid_preserves .user raw (fun f => task (fun t => {t with credentials := f t}) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 119 from BitVec.eq_of_toNat_eq n] at ran
    exact returning_noKvm h free (f := Setresid.execute .group) rfl
      (Procs.setresid_preserves .group raw (fun f => task (fun t => {t with credentials := f t}) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) ran
  · obtain ⟨_, rfl | rfl⟩ := Procs.arch_result mi call (BitVec.eq_of_toNat_eq n) ran
    · exact h
    · refine ⟨owned_set old (pendingSyscall_lookup call).2.1 rfl (fun _ => rfl), ?_, ⟨h.2.2.1.files,h.2.2.1.vms⟩,h.2.2.2⟩
      refine ⟨h.2.1.root,?_,h.2.1.actions⟩
      rw [task?_setTask]
      split
      · subst tid; simpa only [(pendingSyscall_lookup call).2.1,Option.map_some] using h.2.1.init
      · exact h.2.1.init
  · rw [show Engine.syscallNumber call.entry.context = 218 from BitVec.eq_of_toNat_eq n] at ran
    exact returning_noKvm h free (f := fun a => SetTidAddress.execute a.arg1) rfl
      (Procs.tid_address_preserves raw.arg1 (task (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 228 from BitVec.eq_of_toNat_eq n] at ran
    exact returning_noKvm h free (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl (growing (clock _)) ran
  · rw [show Engine.syscallNumber call.entry.context = 230 from BitVec.eq_of_toNat_eq n] at ran
    apply dispatch_noKvm free (handler := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl _ ran
    have keep : OwnerRetry.Keeps (Time.Nanosleep.execute (.decode raw)) := Files.NanosleepReturn.body_preserves (S := OwnerRetry.State) (.decode raw) OwnerRetry.block
      (task (fun t => {t with restartBlock := none}) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
      (fun h _ => tables h)
    intro last out body
    exact growing keep h body
  · rw [show Engine.syscallNumber call.entry.context = 302 from BitVec.eq_of_toNat_eq n] at ran
    apply returning_noKvm h free (f := fun a => growingStacks (Prlimit64.execute (.decode a))) rfl _ ran
    apply growing
    exact prlimit_body (fun copied held => stores held (.copy copied))
      (fun k pid res limit h => tables h (ready := (Handled.modifyProcess k pid (fun p => {p with limits := p.limits.insert res limit}) (fun _ => rfl)).ready h.2.1)) _
  · rw [show Engine.syscallNumber call.entry.context = 318 from BitVec.eq_of_toNat_eq n] at ran
    exact returning_noKvm h free (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl (growing (random _)) ran

end ProvableZdr.Gate.Proof.Sub.KfFields.OwnedAdmin
