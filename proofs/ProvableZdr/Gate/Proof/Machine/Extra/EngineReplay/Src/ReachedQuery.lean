import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedEvent
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MissingReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkPackets

/-! # Stream queries on a pipe at a pending site

The main-proof lemma `pipe_query_pair` takes the event latch. Its step lemma `pair_pipe_query` gives
the standalone return first, so the latch comes from `eventOfReturn`. `ioctl(1, TIOCGWINSZ)` and
`lseek` on the input pipe (`Src.ReachedSeek`) are the two queries. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Machine
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- A stream query on a pipe at a pending site of a launch. -/
theorem queryReplyAt {b req weights run loaded j s jt st e past answers finish events}
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSite run j s jt st e)
    (q : StreamQuery (Engine.syscallArguments e.context))
    (number : e.context.get .rax &&& 0xffffffff = q.number)
    (jl : PipeQuerySite j.external (Engine.syscallArguments e.context))
    (sl : PipeQuerySite s.external (Engine.syscallArguments e.context))
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  obtain ⟨_,rfl,_,step,_⟩ := pair_pipe_query site.joint site.solo q number jl sl site.related.ext.sink actual
  exact pipe_query_pair site (eventOfReturn launch ready site hist live site.solo.current step) q number jl sl actual

/-- `ioctl(1, TIOCGWINSZ)` at a pending site, from the two pipe sites of descriptor 1. -/
theorem ioctlReplyAt {b req weights run loaded j s jt st e past answers finish events}
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSite run j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_ioctl)
    (jl : PipeQuerySite j.external (Engine.syscallArguments e.context))
    (sl : PipeQuerySite s.external (Engine.syscallArguments e.context))
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  have args := site.call.args
  rw [nr] at args
  change ((Engine.syscallArguments e.context).arg1 == 1 &&
    (Engine.syscallArguments e.context).arg2 == Llama2c.TIOCGWINSZ) = true at args
  have cmd : (Engine.syscallArguments e.context).arg2 = Llama2c.TIOCGWINSZ :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp args).2
  have request : ((Engine.syscallArguments e.context).arg2.setWidth 32).setWidth 64 = Ioctl.TIOCGWINSZ := by
    rw [cmd]; rfl
  exact queryReplyAt launch ready site (.winsize request)
    ((maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)) jl sl hist live actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
