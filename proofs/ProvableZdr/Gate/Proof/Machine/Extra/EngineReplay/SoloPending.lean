import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloOpen
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloClose
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloControl
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloGroupExit

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Preserve the standalone process from a live prefix through the raw returning
call, its release sweep, and the final signal and rseq delivery. -/
theorem soloPendingReturn {loaded tid ports past s u es nr raw ans r}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded past s)
    (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (prior : SoloFacts tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (call : KernelData.PendingSyscall s.external tid)
    (number : nr = 2 ∨ nr = 3 ∨ nr = 16 ∨ (nr = 158 ∧ raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS) ∨
      nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218)
    (ran : Syscalls.execute s.external nr raw ans (Engine.cpuInfo P) = .ok r)
    (step : Engine.completeSyscall P s tid r = .next u es) (live : Ladder.exitStatus? es = none) :
    SoloFacts tid u.external := by
  have files : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist before
  have base : SoloRaw tid s.external := ⟨prior,files.nonSocket⟩
  have rawFacts : SoloRaw tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
    rcases number with rfl | rfl | rfl | ⟨rfl,option⟩ | basic
    · exact soloOpen base ran
    · exact soloClose base ran
    · exact soloIoctl base files call.selected ran
    · exact soloArch base call option ran
    · exact soloBasicReply base basic ran
  obtain ⟨after,v,returns⟩ := rawFacts
  exact soloCompleteReturn ordinary after.1 (fun c => SoloNonSocket.terminal after.2 (TaskAt.lookup c.toTaskAt)) returns live step

/-- A single exit-group reply may stage the call or run every cleanup and retirement
step internally. Both paths retain the process condition for subsequent live cuts. -/
theorem soloPendingExit {loaded tid ports past s u es raw ans r}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded past s)
    (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (prior : SoloFacts tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit)
    (ran : Syscalls.execute s.external 231 raw ans (Engine.cpuInfo P) = .ok r)
    (step : Engine.completeSyscall P s tid r = .next u es) : SoloFacts tid u.external := by
  have files : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist before
  obtain ⟨after,exits⟩ := soloExitGroup (tid := tid) ⟨prior,files.nonSocket⟩ ordinary ran
  rw [(completeSyscall_exits exits step).1]
  exact after.1

end ProvableZdr.Gate.Proof.Extra.EngineReplay
