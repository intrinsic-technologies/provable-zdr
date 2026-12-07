import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryAdmin
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistorySignalRetry
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.ProcessClock

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame

theorem Rows.group {base k : KernelData} (old : Rows base k) (pid : ProcessId) (f : Process → Process)
    (keep : ∀ p, (f p).signalActions = p.signalActions) : Rows base (k.modifyProcess pid f) :=
  ⟨old.phase,fun src => (old.disposition src).update pid f keep⟩

theorem memory {s : KernelState} {tid a r} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [9,10,11,12,16,228,302,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r) : Rows s.external r.kernel := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 9 from BitVec.eq_of_toNat_eq n] at ran
    apply Rows.returning (f := fun raw => Memory.Mmap.execute (.decode raw)) rfl _ ran
    apply Procs.MmapCall.body_preserves Rows.memory
    intro k h file
    have q := Handlers.syncFile k file
    exact h.tables q.tasks q.processes
  · rw [show Engine.syscallNumber call.entry.context = 10 from BitVec.eq_of_toNat_eq n] at ran
    exact Rows.returning (f := fun raw => Memory.Mprotect.execute (.decode raw)) rfl
      (Procs.protect_body_preserves Rows.memory _) ran
  · rw [show Engine.syscallNumber call.entry.context = 11 from BitVec.eq_of_toNat_eq n] at ran
    exact Rows.returning (f := fun raw => Memory.Munmap.execute (.decode raw)) rfl
      (Procs.unmap_body_preserves Rows.memory _) ran
  · rw [show Engine.syscallNumber call.entry.context = 12 from BitVec.eq_of_toNat_eq n] at ran
    exact Rows.returning (f := fun raw => Memory.Brk.execute (.decode raw)) rfl
      (Procs.break_body_preserves Rows.memory _) ran
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n
    apply Rows.dispatch (handler := fun raw => growingStacks (Ioctl.execute (.decode raw))) rfl _ (nr ▸ ran)
    intro last out act
    exact (Procs.ioctl_body_preserves _ (fun _ _ _ _ _ _ h => h.grow ..)
      Rows.memory (fun _ h => h.tables) (Rows.refl _) (KernelFrame.ioctlSite mi call nr) act).1
  · rw [show Engine.syscallNumber call.entry.context = 228 from BitVec.eq_of_toNat_eq n] at ran
    apply Rows.returning (f := fun raw => growingStacks (Time.ClockGettime.execute (.decode raw))) rfl _ ran
    apply Rows.growing
    apply Procs.clock_body_preserves _ Rows.memory (fun pid f h _ keep => h.group pid f keep)
    intro v
    exact Rows.modify_phase (fun t => {t with processCpuSample := v}) (fun _ => rfl)
  · rw [show Engine.syscallNumber call.entry.context = 302 from BitVec.eq_of_toNat_eq n] at ran
    exact Rows.returning (f := fun raw => growingStacks (Prlimit64.execute (.decode raw))) rfl
      (Rows.growing (prlimit_body (fun copy h => h.memory (.copy copy)) (fun _ _ _ _ h => h.group _ _ (fun _ => rfl)) _)) ran
  · rw [show Engine.syscallNumber call.entry.context = 318 from BitVec.eq_of_toNat_eq n] at ran
    exact Rows.returning (f := fun raw => growingStacks (Getrandom.execute (.decode raw))) rfl
      (Rows.growing (Procs.random_body_preserves Rows.memory (fun h => h.tables) _)) ran

theorem descriptors {s : KernelState} {tid a r} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [3,33])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r) : Rows s.external r.kernel := by
  have release {k u : KernelData} {f es} (run : k.releaseOpenFileCheckedE f = .ok (u,es))
      (old : Rows s.external k) (sock : OnlyVsockSockets k) : Rows s.external u := by
    have v := ProcOpen.release_checked_tables sock run
    exact old.tables (congrArg Prod.snd v) (congrArg (fun z => z.1.1) v)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n
  · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
    apply Rows.dispatch (handler := Handler.returning fun raw => Syscalls.Files.Close.execute (.decode raw)) rfl _ ran
    intro last out act
    obtain ⟨_,body,_⟩ := Walk.returning_run act
    rcases Files.close_run_selected _ body with eq | ⟨caller,f,es,_,closed⟩
    · exact eq ▸ Rows.refl _
    · exact release closed ((Rows.refl _).tables) mi.sockets
  · rw [show Engine.syscallNumber call.entry.context = 33 from BitVec.eq_of_toNat_eq n] at ran
    apply Rows.dispatch (handler := Handler.returning fun raw => Syscalls.Files.Dup2.execute (.decode raw)) rfl _ ran
    intro last out act
    obtain ⟨_,body,_⟩ := Walk.returning_run act
    rcases Installs.dup2_run _ body with eq | ⟨_,caller,d,_,_,_,placed | ⟨f,es,closed⟩⟩
    · exact eq ▸ Rows.refl _
    · rw [placed]; exact (Rows.refl _).tables
    · exact release closed ((Rows.refl _).tables) mi.sockets

end ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler
