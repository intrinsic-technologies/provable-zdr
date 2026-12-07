import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorUpdates
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Files.NanosleepReturn
import ProvableZdr.Gate.Proof.Machine.ProcessConnect
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessSeek

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Procs

theorem DescriptorOps.block {k reason} : Files.WriteActions.KernelKeeps (DescriptorOps k) (Syscalls.block reason) := by
  intro ctx last v old ran
  obtain ⟨_, _, _, _, _, hit, phase, same⟩ := Contracts.Attempt.block_run_frame ran
  rw [same]
  exact old.setTask _ hit (fun _ => by simp [Task.exitWork, phase])

private theorem reap {origin k : KernelData} (old : DescriptorOps origin k) (pid : ProcessId) :
    DescriptorOps origin (k.reapProcess pid) := by
  apply old.trans
  refine ⟨.same, ?_, ⟨old.free.files, old.free.vms⟩, rfl⟩
  intro id t found active
  simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
  obtain ⟨before, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨before, hit, ?_⟩
  cases phase : before.phase <;> simp [phase, Task.exitWork] at active ⊢

private theorem wait {k : KernelData} (raw : RawArguments) :
    Files.WriteActions.KernelKeeps (DescriptorOps k) (Wait4.execute raw) := by
  have scan (target status usage nohang) : Files.WriteActions.KernelKeeps (DescriptorOps k)
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target status usage nohang) := by
    intro ctx last out old ran
    cases WaitCall.scan ran with
    | unchanged _ eq => exact eq ▸ old
    | parked ran => exact DescriptorOps.block old ran
    | reaped _ caller pid _ _ _ _ _ _ memory =>
      have post := reap old pid
      exact (post.trans (.same post.free)).memory memory
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact scan ..
    | with_reducible apply Files.WriteActions.KernelKeeps.ret
    | with_reducible apply Files.WriteActions.KernelKeeps.stop
    | with_reducible refine Files.WriteActions.KernelKeeps.seq (Files.WriteActions.KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem kill {k u : KernelData} {group tid} (free : VM.NoKvm k)
    (changed : Contracts.Sink.ChildKillEffect k group tid u) : DescriptorOps k u := by
  have wake : DescriptorOps k (k.wakeForSignal group tid Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    dsimp only
    split <;> try exact .refl free
    split
    · exact (DescriptorOps.refl free).modifyTask _ (fun t => {t with sharedSignalWake := true}) (fun _ => rfl)
    · split <;> try exact .refl free
      apply DescriptorOps.modifyTask (f := fun t => {t with sharedSignalWake := true}) _ _ (fun _ => rfl)
      exact .same free
  have queue (q : List Signal.Info) : DescriptorOps k ((k.wakeForSignal group tid Signal.SIGKILL).1.modifyProcess group
      (fun p => {p with sharedPending := q})) := wake.trans (.same wake.free)
  cases changed with
  | unchanged => exact .refl free
  | queued q _ => exact queue q
  | committed q => exact (queue q).trans (.same (queue q).free)

theorem descriptor_process_calls {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [8,9,42,61,62,230])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    DescriptorOps s.external r.kernel := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 8 from BitVec.eq_of_toNat_eq n] at ran
    exact DescriptorOps.returning mi.pid1.noKvm (f := fun raw => Syscalls.Files.Lseek.execute (.decode raw)) rfl
      (Seek.body_preserves (S := DescriptorOps s.external) (fun old found n => old.offset found n) _) ran
  · rw [show Engine.syscallNumber call.entry.context = 9 from BitVec.eq_of_toNat_eq n] at ran
    exact DescriptorOps.returning mi.pid1.noKvm (f := fun raw => Syscalls.Memory.Mmap.execute (.decode raw)) rfl
      (MmapCall.body_preserves (S := DescriptorOps s.external) DescriptorOps.memory DescriptorOps.syncFile _) ran
  · rw [show Engine.syscallNumber call.entry.context = 42 from BitVec.eq_of_toNat_eq n] at ran
    apply DescriptorOps.dispatch (handler := fun raw => growingStacks (Socket.Connect.execute (.decode raw))) rfl _ ran
    intro last out body
    apply Walk.retry_exit (P := fun k => DescriptorOps s.external k ∧ OnlyVsockSockets k)
      (Q := fun _ k => DescriptorOps s.external k) _ _ ⟨.refl mi.pid1.noKvm, mi.sockets⟩ body
    · intro k id a n p kind held
      refine ⟨held.1.grow .., ?_⟩
      unfold StackGrowth.grow
      split <;> exact held.2
    · exact ConnectCall.body_preserves (fun _ {_} h => h)
        (fun _ _ {_ _ _} h ran => by cases ran; exact h.trans (.same h.free))
        (fun _ => DescriptorOps.block) _
  · rw [show Engine.syscallNumber call.entry.context = 61 from BitVec.eq_of_toNat_eq n] at ran
    exact DescriptorOps.dispatch (handler := fun raw => growingStacks (Wait4.execute raw)) rfl
      (fun body => DescriptorOps.growing (wait _) (.refl mi.pid1.noKvm) body) ran
  · have nr : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq n
    have parent : tid = pid1 := by
      apply Classical.byContradiction
      intro off
      have allowed := mi.childCalls.pending_number off call
      rw [nr] at allowed
      exact absurd allowed (by decide)
    subst tid
    rw [nr] at ran
    apply DescriptorOps.dispatch (handler := Kill.execute) rfl _ ran
    intro last out body
    obtain ⟨_, _, changed⟩ := KillCall.handlerEffect inv call nr body
    exact kill mi.pid1.noKvm changed

  · rw [show Engine.syscallNumber call.entry.context = 230 from BitVec.eq_of_toNat_eq n] at ran
    apply DescriptorOps.dispatch (handler := fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) rfl _ ran
    exact fun body => DescriptorOps.growing (Files.NanosleepReturn.body_preserves (S := DescriptorOps s.external) _
      (fun _ => DescriptorOps.block) (DescriptorOps.changingTask (fun t => {t with restartBlock := none}) (fun _ => rfl))
      (fun prior _ => prior.trans (.same prior.free))) (.refl mi.pid1.noKvm) body

theorem engine_descriptor_process {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [8,9,42,61,62,230])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec := by
  have subset : [8,9,42,61,62,230] ⊆ closedReplyNumbers := by decide
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have rows := (Handlers.closed ready mi.sockets (callerTargets mi call) (ioctlSite mi call) (subset member) ran).1
  exact (descriptor_process_calls inv mi call member ran).engine rows.replied exec

end ProvableZdr.Gate.Proof.KernelFrame
