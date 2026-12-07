import ProvableZdr.Gate.TraceProofs.EntrySchedules
import LinuxUserProofs.Process.SocketProjection

/-! Skip network traffic and schedules of the current child at engine entry. -/

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser ProvableZdr.Gate.Proof LinuxUserProofs.EngineProjection

theorem current_of_socket_view {j s : KernelState} (view : engineSocketView j = engineSocketView s) :
    j.external.current = s.external.current := congrArg (fun v => v.machine.external.current) view

theorem bytes_of_socket_view {j s : KernelState} (view : engineSocketView j = engineSocketView s) (id : PipeId) :
    Llama2c.pipeBytes j id = Llama2c.pipeBytes s id :=
  congrArg (fun v => Llama2c.pipeBytes v.machine id) view

end ProvableZdr.Gate.FrameProofs
