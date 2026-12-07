import ProvableZdr.Gate.Proof.EngineProjection.SeekPosition
import ProvableZdr.Gate.Proof.EngineProjection.Writer
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A network update may change epoll readiness. Inode descriptions have exactly
the same offset and target as their predecessors. -/
theorem network {s u : KernelState} {id event es}
    (accepted : Engine.step P s (.network id event) = .next u es)
    (old : Bounded s.external.openFiles) : Bounded u.external.openFiles := by
  intro key f inode got target
  obtain ⟨prior,row,unchanged⟩ := (Pid1View.network accepted).back key f got
  obtain rfl := unchanged.eq_of_after (fun st bad => by rw [target] at bad; cases bad)
  exact old row target

/-- Reduce offset reachability to the kernel transitions that handle replies and retries. -/
theorem atSourceOf
    (reply : ∀ {h s w u es answers}, Invariant installed h s w → SourceFacts h s →
      Engine.step P s (.reply answers) = .next u es → Bounded s.external.openFiles → Bounded u.external.openFiles)
    (resume : ∀ {h s w u es who answers}, Invariant installed h s w → SourceFacts h s →
      Engine.step P s (.resume who answers) = .next u es → Bounded s.external.openFiles → Bounded u.external.openFiles)
    {h s w} (inv : Invariant installed h s w) : Bounded s.external.openFiles := by
  have walk {g u} (reached : Reached installed g u) :
      ∀ {v}, Invariant installed g u v → Bounded u.external.openFiles := by
    induction reached with
    | boot _ loaded =>
      intro v _ id f inode row target
      exact boot loaded row target
    | @snoc hist before d after_ es _ step ih =>
      intro v here
      let edge : Edge := ⟨before,d,after_,es⟩
      have pos : (hist ++ [edge])[hist.length]? = some edge := by simp
      obtain ⟨cursor,snap⟩ := here.prefix hist.length edge pos
      have prior : Invariant installed hist before cursor := by simpa [edge] using snap
      have src := prior.sourceFacts
      have old : Bounded before.external.openFiles := ih prior
      cases d with
      | run i => rwa [(Pid1Cases.run_frame src.machine step).opened]
      | schedule t => rwa [(KernelFrame.schedule src.machine step).rows.opened]
      | reply a => exact fun {_ _ _} row target => reply prior src step old row target
      | resume t a => exact fun {_ _ _} row target => resume prior src step old row target
      | network id e => exact fun {_ _ _} row target => network step old row target
      | trigger id a =>
        rw [VM.engine_trigger_unarmed id a src.machine.timers.unarmed] at step
        contradiction
      | externalPipeEnd _ => external_pipe_end
      | reapExternal pid =>
        obtain ⟨_,facts⟩ := src.machine.procs
        rw [reapExternal_rejected facts.parents src.machine.pid1.pid1Process] at step
        contradiction
  intro id f inode row target
  exact walk inv.reached inv row target

/-- Apply the joint offset bound at the descriptor actually queried by SEEK_CUR. -/
theorem seekSafe {h s w tid answers n} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = Syscalls.Files.Lseek.number)
    (three : (Engine.syscallArguments call.entry.context).arg1 = 3)
    (eof : fileEndFacts s.external 7 = (false,some n)) (old : Bounded s.external.openFiles) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  apply regularSeekSafe inv image call pending number three eof
  intro f row _ _
  obtain ⟨_,file,_,_,_,opened,_⟩ := engineRegularFile inv image call (by decide : 3 ≤ 3) row eof
  have bound := old file.openFilePresent file.targetIsFile
  rw [← opened]
  apply FrameProofs.seek_normal .current (size := 0) (maximum := 0) (fun _ => ?_) (by nofun)
  change file.openFile.offset ≤ 2^63 - 1 at bound
  omega

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
