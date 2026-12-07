import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Paths

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem pendingOpenArguments {h s} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 2) :
    ((Engine.syscallArguments call.entry.context).arg1.toNat,
      (Engine.syscallArguments call.entry.context).arg2.toNat) ∈ Sub.Pid1OpenSites.openSites := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc,_,ret,measured,_⟩ := Coverage.pid1SiteNumbers_of_ctx src.machine.pid1Ctx _ _ found phase 2 (by rw [nr]; rfl)
  apply Sub.Pid1OpenSites.openArguments_of_table src.machine call nr
  apply (src.extra.pid1Frames.2.2.2.2.2 _ found).2 _ (.inl phase)
  change (Census.Prov.gateTable (call.entry.returnPoint.rip - 2).toNat).isSome
  rw [ret]
  change (Census.Prov.gateTable (pc + 2 - 2).toNat).isSome
  rw [BitVec.add_sub_cancel]
  have rows : ∀ p ∈ Coverage.syscallRows, p.2 = 2 → (Census.Prov.gateTable p.1).isSome := by decide +kernel
  exact rows (pc.toNat,2) measured rfl

theorem pendingOpenString {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 2)
    {c : Context} (same : c.kernel = s.external) :
    (checkUserString (Engine.syscallArguments call.entry.context).arg1.toNat pathMax).run c = .ok ((),c) := by
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup call
  have caller : c.kernel.currentTask? = some call.task := by simp [same,KernelData.currentTask?,cur,found]
  obtain ⟨_,_,_,sp,_,vm,_⟩ := inv.endpoint.refined.machine.images.source
  have space : s.external.space? call.task.space = some sp := by
    rw [inv.endpoint.refined.machine.images.taskSpace _ found]; exact vm
  have args := pendingOpenArguments src call nr
  simp only [Sub.Pid1OpenSites.openSites,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at args
  rcases args with ⟨ptr,_⟩ | ⟨ptr,_⟩ | ⟨ptr,_⟩ | ⟨ptr,_⟩
  all_goals rw [ptr]
  · apply (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.direct_path_check) (p := (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.OpenPath.marker)) caller (show c.kernel.space? call.task.space = some sp by rw [same]; exact space) _ (by decide)
    rw [same]
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.stored_bytes) found space
    exact Boot.literal_at inv.endpoint.refined.machine.images found .markerPath
  · apply (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.direct_path_check) (p := (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.OpenPath.nsm)) caller (show c.kernel.space? call.task.space = some sp by rw [same]; exact space) _ (by decide)
    rw [same]
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.stored_bytes) found space
    exact Boot.literal_at inv.endpoint.refined.machine.images found .nsmPath
  · apply (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.direct_path_check) (p := (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.OpenPath.model)) caller (show c.kernel.space? call.task.space = some sp by rw [same]; exact space) _ (by decide)
    rw [same]
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.stored_bytes) found space
    exact Cleanup.truncate_path_memory inv.endpoint.refined.machine.images call.present
  · apply (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.direct_path_check) (p := (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.OpenPath.model)) caller (show c.kernel.space? call.task.space = some sp by rw [same]; exact space) _ (by decide)
    rw [same]
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.stored_bytes) found space
    exact Cleanup.truncate_path_memory inv.endpoint.refined.machine.images call.present

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
