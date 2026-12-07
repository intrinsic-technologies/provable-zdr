import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloPending
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloWrite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Stop

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUser.Syscalls

private theorem soloNumbers {nr : BitVec 64} {raw : RawArguments} (ok : Llama2c.argsOk nr.toNat raw = true) :
    (nr = 0 ∨ nr = 19) ∨ (nr = 1 ∨ nr = 20) ∨ nr = 231 ∨
      nr = 2 ∨ nr = 3 ∨ nr = 16 ∨ (nr = 158 ∧ raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS) ∨
      nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218 := by
  have listed := allowed_of_args ok
  change nr.toNat ∈ [0,1,2,3,8,9,10,11,12,16,19,20,158,218,231] at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  have fs (h : nr.toNat = 158) : raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS := by
    rw [h] at ok
    change (raw.arg1 == Llama2c.ARCH_SET_FS) = true at ok
    rw [beq_iff_eq.mp ok]; rfl
  rcases listed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  all_goals
    have eq := congrArg (BitVec.ofNat 64) n
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
    rw [eq]
    first | (have option := fs n; simp [option]) | simp

/-- The observed witness bounds the saved entry. Preservation uses the raw result
and the completion of the actual packet, which can differ from that witness. -/
theorem soloPendingAllowed {loaded tid ports past s u es nr raw ans r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (h : SoloFacts tid s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (call : KernelData.PendingSyscall s.external tid) (ok : Llama2c.argsOk nr.toNat raw = true)
    (ran : Syscalls.execute s.external nr raw ans (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (step : Engine.step P s (.reply ans) = .next u es)
    (live : Ladder.exitStatus? es = none) : SoloFacts tid u.external := by
  have files : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist before
  have base : SoloRaw tid s.external := ⟨h,files.nonSocket⟩
  rcases soloNumbers ok with read | write | rfl | other
  · obtain ⟨after,shape⟩ := SoloIO.readReply base files call.selected read ran
    exact soloCompleteTransfer after shape ordinary (safe_after_decision safe hist before step).completions live done_
  · obtain ⟨after,shape⟩ := SoloIO.writeReply safe hist before base ordinary call.selected write ran
    exact soloCompleteTransfer after shape ordinary (safe_after_decision safe hist before step).completions live done_
  · exact soloPendingExit safe hist before h ordinary ran done_
  · exact soloPendingReturn safe hist before h ordinary call other ran done_ live

end ProvableZdr.Gate.Proof.Extra.EngineReplay
