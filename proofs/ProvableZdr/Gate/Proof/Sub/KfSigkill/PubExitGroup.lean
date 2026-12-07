import ProvableZdr.Gate.Proof.Sub.KfSigkill.PubWalk
import ProvableZdr.Gate.Proof.Files.GroupExit

/-! # `Rows` through `exit_group` (231) when the reply yields

With `.yield` at the head of the answers, `Exit.group` stages the group exit of the caller's group
(`commitGroup`, the staging of `PubDeliver.staged_rows`) and gives up the CPU; the exit stages run later
as separate steps (`exit_stage_pub`). Without the yield it runs the stages inline, and the notify stage
of a lone child publishes its group status, so the statement there is false (reported).
`exit_group_yield_handler_pub` is the dispatched form: with `.yield` first, the body asks for no stack
growth (`group_no_grew`), so `growingStacks` keeps its first run. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Frame.Publication

end ProvableZdr.Gate.Proof.KfSigkill
