import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectSite
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Boot

set_option maxRecDepth 8000 in
theorem pendingConnectChain {h s} (mi : MachineInv s) (st : BootState h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 42) :
    callers h = [0x400542, 0x400aa7, 0x40000a] ∨
    callers h = [0x400542, 0x400ac9, 0x40000a] := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have row := (st.rows.2 _ found).2.1 _ phase
  have pc := pendingConnectPC mi call nr
  have routes := bootRow_chain row
  simp only [markerChains, socketChains, List.mem_cons, List.not_mem_nil, or_false] at routes
  rcases routes with h | h | (h | h | h) | (h | h | h | h | h | h) | (h | h | h | h | h | h | h)
  all_goals first
    | exact Or.inl h
    | exact Or.inr h
    | simp [bootRow, h, wrapperRow, mainRow, entryRow, connectRow, heartbeatRow, pc] at row

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
