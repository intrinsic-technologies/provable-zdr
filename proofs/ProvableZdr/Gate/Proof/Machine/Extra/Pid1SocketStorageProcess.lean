import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageCalls
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorWait

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

variable {shape : BootStorage.DescriptorStorage}
local notation "Tracked" => BootStorage.DescriptorStorage.Holds shape

theorem waitScan (target status usage nohang) : Files.WriteActions.KernelKeeps Tracked
    ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target status usage nohang) := by
  intro ctx last out old ran
  cases Procs.WaitCall.scan ran with
  | unchanged v eq => exact eq ▸ old
  | parked parked => exact block _ old parked
  | reaped _ caller pid _ _ _ _ _ _ writes =>
    apply DescriptorStorage.memory _ writes
    have reaped := DescriptorStorage.snapshot old ((privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsCore
      ProvableZdr.Gate.Proof.ForkHistory.Pid1FdsEq.TablesOpenEq.reapProcess) ctx.kernel pid)
    exact reaped

private theorem wait (raw : RawArguments) : Files.WriteActions.KernelKeeps Tracked (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact waitScan ..
    | with_reducible apply Files.WriteActions.KernelKeeps.ret
    | with_reducible apply Files.WriteActions.KernelKeeps.stop
    | with_reducible refine Files.WriteActions.KernelKeeps.seq (Files.WriteActions.KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem wake {k : KernelData} (h : Tracked k) (pid : ProcessId) (tid : Tid) :
    Tracked (k.wakeForSignal pid tid Signal.SIGKILL).1 := by
  unfold KernelData.wakeForSignal
  dsimp only
  repeat first | exact h | split

private theorem killEffect {k m : KernelData} {pid tid} (prior : Tracked k)
    (change : Contracts.Sink.ChildKillEffect k pid tid m) : Tracked m := by
  cases change <;> first | exact prior | exact wake prior _ _

theorem calls {h s w a r} (inv : Invariant installed h s w) (prior : Tracked s.external)
    (c : KernelData.PendingSyscall s.external pid1)
    (member : (Engine.syscallNumber c.entry.context).toNat ∈ [61,62,230])
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) a (Engine.cpuInfo P) = .ok r) : Tracked r.kernel := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n
  · rw [show Engine.syscallNumber c.entry.context = 61 from BitVec.eq_of_toNat_eq n] at ran
    exact dispatch (handler := fun raw => growingStacks (Wait4.execute raw)) rfl
      (fun act => growing (wait _) prior act) ran
  · have nr : Engine.syscallNumber c.entry.context = 62 := BitVec.eq_of_toNat_eq n
    apply dispatch (handler := Kill.execute) rfl _ (nr ▸ ran)
    intro last out act
    obtain ⟨_,_,change⟩ := Procs.KillCall.handlerEffect inv c nr act
    exact killEffect prior change
  · rw [show Engine.syscallNumber c.entry.context = 230 from BitVec.eq_of_toNat_eq n] at ran
    apply dispatch (handler := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl _ ran
    intro last out act
    apply growing _ prior act
    apply Procs.sleep_outcomes (T := fun _ => Tracked) _ (fun _ _ held => held)
    · intro ctx l v h clear
      obtain ⟨_,_,_,_,eq⟩ := run_modifyCurrentTask clear
      exact eq ▸ h
    · intro clock ctx l v h tick
      obtain ⟨_,eq⟩ := Contracts.Sink.read_time_kernel tick
      exact eq ▸ h
    · intro timer ctx l v h parked
      exact block _ h parked

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
