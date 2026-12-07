import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageDriver
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorMemory
import ProvableZdr.Gate.Proof.Machine.ProcessConnect

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame

variable {shape : BootStorage.DescriptorStorage}
local notation "Tracked" => BootStorage.DescriptorStorage.Holds shape

private theorem fill {k : KernelData} (h : Tracked k) (file : FileId) (indices : List Nat) :
    Tracked (k.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := Tracked) _ _ h
  intro v old i _
  repeat first | exact old | split

theorem sync {k : KernelData} (h : Tracked k) (file : FileId) : Tracked (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact h
  · split <;> exact fill h file _

theorem block (w : Wait) : Files.WriteActions.KernelKeeps Tracked (Syscalls.block w) := by
  intro c l v h ran
  obtain ⟨_,_,_,_,_,_,_,changed⟩ := Contracts.Attempt.block_run_frame ran
  exact changed ▸ h

theorem devices {s : KernelState} {tid a r} (mi : MachineInv s) (prior : Tracked s.external)
    (c : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber c.entry.context).toNat ∈ [9,16,34,41,42,228,293,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) a (Engine.cpuInfo P) = .ok r) : Tracked r.kernel := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n | n | n
  · rw [show Engine.syscallNumber c.entry.context = 9 from BitVec.eq_of_toNat_eq n] at ran
    exact returning (f := fun raw => Memory.Mmap.execute (.decode raw)) prior rfl
      (Procs.MmapCall.body_preserves DescriptorStorage.memory (fun h f => sync h f) _) ran
  · have nr : Engine.syscallNumber c.entry.context = 16 := BitVec.eq_of_toNat_eq n
    apply dispatch (handler := fun raw => growingStacks (Ioctl.execute (.decode raw))) rfl _ (nr ▸ ran)
    intro last out act
    exact (Procs.ioctl_body_preserves (S := Tracked) _ (fun _ id a n p kind h => DescriptorStorage.grow h id a n p kind)
      DescriptorStorage.memory (fun _ h => h) prior (ioctlSite mi c nr) act).1
  · have eq := pause_kernel c ((show Engine.syscallNumber c.entry.context = 34 from BitVec.eq_of_toNat_eq n) ▸ ran)
    exact eq.1 ▸ prior
  · rw [show Engine.syscallNumber c.entry.context = 41 from BitVec.eq_of_toNat_eq n] at ran
    apply returning (f := fun raw => Socket.Create.execute (.decode raw)) prior rfl _ ran
    exact Installs.socket_preserves Tracked (fun _ t fd h => shape.reserve _ t fd h)
      (fun k t fd sockets sid status flag h => shape.install {k with sockets} t fd _ flag h) _
  · rw [show Engine.syscallNumber c.entry.context = 42 from BitVec.eq_of_toNat_eq n] at ran
    apply dispatch (handler := fun raw => growingStacks (Socket.Connect.execute (.decode raw))) rfl _ ran
    intro last out act
    apply Walk.retry_exit (P := fun k => Tracked k ∧ OnlyVsockSockets k) (Q := fun _ => Tracked) _ _
      ⟨prior,mi.sockets⟩ act
    · rintro k id a n p kind ⟨h,sockets⟩
      exact ⟨DescriptorStorage.grow h id a n p kind,by unfold StackGrowth.grow; split <;> exact sockets⟩
    · intro ctx next v old run
      apply Procs.ConnectCall.body_preserves (S := Tracked) (Q := fun _ => Tracked)
        (fun _ {_} h => h) _ _ _ old run
      · rintro _ _ _ _ _ h ⟨⟩; exact h
      · intro f ctx next out h a; exact block (.socket (.vsock (.connect f))) h a
  · rw [show Engine.syscallNumber c.entry.context = 228 from BitVec.eq_of_toNat_eq n] at ran
    apply returning (f := fun raw => growingStacks (Time.ClockGettime.execute (.decode raw))) prior rfl _ ran
    apply growing
    apply Procs.clock_body_preserves _ DescriptorStorage.memory (fun _ _ h _ _ => h)
    intro v ctx l result h act
    obtain ⟨_,t,_,_,eq⟩ := run_modifyCurrentTask act
    exact eq ▸ h
  · rw [show Engine.syscallNumber c.entry.context = 293 from BitVec.eq_of_toNat_eq n] at ran
    apply returning (f := fun raw => growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) prior rfl _ ran
    apply growing
    refine Procs.pipe_body_preserves (S := Tracked) (owns := fun _ => True) _ _ (fun _ _ => trivial) ?_ ?_ ?_
    · intro _ _ _ c l v h act
      exact DescriptorStorage.memory h (.write act)
    · rintro t _ fd id status flag _ _ _ h ⟨⟩
      exact shape.install _ t fd _ flag h
    · rintro _ _ _ _ h ⟨⟩; exact h
  · rw [show Engine.syscallNumber c.entry.context = 318 from BitVec.eq_of_toNat_eq n] at ran
    exact returning (f := fun raw => growingStacks (Getrandom.execute (.decode raw))) prior rfl
      (growing (Procs.random_body_preserves DescriptorStorage.memory (fun h => h) _)) ran

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
