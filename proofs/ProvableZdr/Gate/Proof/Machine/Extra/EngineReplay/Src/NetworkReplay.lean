import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkClose
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkHeap
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkWrite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkSeek
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkOpen
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkWritev
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkRead

/-! The network premise `NetworkFilePacketsSrc`: an engine reply accepted after a network
step is accepted before it. A network step changes only socket state and epoll payloads
(`network_view`, `network_child_tables`), and no handler of these numbers reads either. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection

/-- N1: `read` (0) on stdin's pipe or the model or tokenizer file. -/
theorem networkRead : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 0 :=
  networkReadProof

/-- N1: `write` (1) on the output pipe. -/
theorem networkWrite : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 1 :=
  NetworkWrite.scalar

/-- N1: `open` (2) of `/m` or `/t`, read-only. -/
theorem networkOpen : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 2 :=
  networkOpenProof

/-- N1: `lseek` (8) of fd 3 with offset 0 and `SEEK_CUR` or `SEEK_END`. -/
theorem networkSeek : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 8 :=
  networkSeekProof

/-- N1: `readv` (19), as `read`. -/
theorem networkReadv : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 19 :=
  networkReadvProof

/-- N1: `writev` (20), as `write`. -/
theorem networkWritev : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 20 :=
  NetworkWritev.frame

/-- N1: read, write, open, close, seek, readv and writev. -/
theorem networkIOFrame :
    NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat ∈ [0,1,2,3,8,19,20] := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule io seek occupied step
  simp only [List.mem_cons,List.not_mem_nil,or_false] at io
  rcases io with n | n | n | n | n | n | n
  · exact networkRead inv src engine selected row phase quiet rule n seek occupied step
  · exact networkWrite inv src engine selected row phase quiet rule n seek occupied step
  · exact networkOpen inv src engine selected row phase quiet rule n seek occupied step
  · exact networkClose inv src engine selected row phase quiet rule n seek occupied step
  · exact networkSeek inv src engine selected row phase quiet rule n seek occupied step
  · exact networkReadv inv src engine selected row phase quiet rule n seek occupied step
  · exact networkWritev inv src engine selected row phase quiet rule n seek occupied step

/-- N2: mmap, brk and exit_group. -/
theorem networkHeapFrame :
    NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat ∈ [9,12,231] :=
  NetworkHeap.frame

/-- N3. -/
theorem networkFilePackets : NetworkFilePacketsSrc := by
  apply networkFilesOfMemory
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule allowed seek occupied
    step answers next events reply
  by_cases io : (Engine.syscallNumber entry.context).toNat ∈ [0,1,2,3,8,19,20]
  · exact networkIOFrame inv src engine selected row phase quiet rule io seek occupied step answers next events reply
  · have heap : (Engine.syscallNumber entry.context).toNat ∈ [9,12,231] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed io ⊢
      omega
    exact networkHeapFrame inv src engine selected row phase quiet rule heap seek occupied step answers next events reply

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
