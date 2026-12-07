import ProvableZdr.Gate.Proof.Machine.Extra.VsockHolderMemory
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessSeek
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Proof.Machine.PrefixCore
import ProvableZdr.Gate.Proof.Files.SocketClose

namespace ProvableZdr.Gate.Proof.VsockConnect
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs

private theorem waitHandler {k : KernelData} (raw : RawArguments) :
    Files.WriteActions.KernelKeeps (Kept k) (Wait4.execute raw) := by
  have scan (target status usage nohang) : Files.WriteActions.KernelKeeps (Kept k)
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target status usage nohang) := by
    intro ctx last out old ran
    cases WaitCall.scan ran with
    | unchanged _ eq => exact eq ▸ old
    | parked parked =>
      obtain ⟨_,_,_,_,_,_,_,same⟩ := Contracts.Attempt.block_run_frame parked
      rw [same]
      exact old.trans (Kept.set (fun _ held => by cases held))
    | reaped _ caller pid _ _ _ _ _ _ writes =>
      apply Kept.memoryFrame (frame := writes)
      exact (old.trans (Kept.reap _ pid)).trans (Kept.tables rfl)
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact scan ..
    | with_reducible apply Files.WriteActions.KernelKeeps.ret
    | with_reducible apply Files.WriteActions.KernelKeeps.stop
    | with_reducible refine Files.WriteActions.KernelKeeps.seq (Files.WriteActions.KernelKeeps.stop _) (fun _ => ?_)
    | split

/-- Closing and seeking descriptors, mapping memory, and issuing or collecting a
child wait all preserve the set of possible VSOCK connect holders. -/
theorem Kept.ordinaryHandlers {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [3,8,9,61])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Kept s.external r.kernel := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
    apply Kept.dispatchHandler (handler := Handler.returning fun a => Syscalls.Files.Close.execute (.decode a)) rfl _ ran
    intro last out body
    obtain ⟨_,inner,_⟩ := Walk.returning_run body
    rcases Files.close_run_selected _ inner with same | ⟨owner,file,events,_,release⟩
    · exact Kept.tables (same ▸ rfl)
    · exact Kept.tables (Quiet.releaseChecked (by exact mi.sockets) release).tasks
  · rw [show Engine.syscallNumber call.entry.context = 8 from BitVec.eq_of_toNat_eq n] at ran
    exact Kept.returningHandler (f := fun a => Syscalls.Files.Lseek.execute (.decode a)) rfl
      (Seek.body_preserves (S := Kept s.external) (fun old _ _ => old.trans (Kept.tables rfl)) _) ran
  · rw [show Engine.syscallNumber call.entry.context = 9 from BitVec.eq_of_toNat_eq n] at ran
    exact Kept.returningHandler (f := fun a => Memory.Mmap.execute (.decode a)) rfl
      (MmapCall.body_preserves (S := Kept s.external) Kept.memoryFrame
        (fun old file => old.trans (Kept.tables (BssStep.syncFile_meta _ file).1)) _) ran
  · rw [show Engine.syscallNumber call.entry.context = 61 from BitVec.eq_of_toNat_eq n] at ran
    exact Kept.dispatchHandler (handler := fun a => growingStacks (Wait4.execute a)) rfl
      (fun body => Kept.underGrowth (waitHandler _) (.refl _) body) ran

/-- Setting the thread's FS base edits a pending entry. Sleeping clears the
restart block and can install a timer. Neither operation copies a held connect. -/
theorem Kept.archOrSleep {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 158 ∨ Engine.syscallNumber call.entry.context = 230)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Kept s.external r.kernel := by
  rcases number with arch | sleep
  · rcases (arch_result mi call arch ran).2 with rfl | rfl
    · exact .refl _
    · exact .set (fun _ held => by cases held)
  · rw [sleep] at ran
    apply Kept.dispatchHandler (handler := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl _ ran
    intro last out body
    apply Kept.underGrowth _ (Kept.refl _) body
    apply Procs.sleep_outcomes (T := fun _ => Kept s.external) _ (fun _ _ held => held)
    · intro ctx last val held clear
      obtain ⟨id,t,_,found,eq⟩ := run_modifyCurrentTask clear
      rw [eq]
      exact held.trans (Kept.set (fun _ was => ⟨t,found,was⟩))
    · intro clock ctx last value held tick
      obtain ⟨now,eq⟩ := Contracts.Sink.read_time_kernel tick
      rw [eq]
      exact held.trans (Kept.tables rfl)
    · intro timer ctx last value held parked
      obtain ⟨_,id,t,e,_,_,_,eq⟩ := Contracts.Attempt.block_run_frame parked
      rw [eq]
      exact held.trans (Kept.set (fun _ was => by cases was))

end ProvableZdr.Gate.Proof.VsockConnect
