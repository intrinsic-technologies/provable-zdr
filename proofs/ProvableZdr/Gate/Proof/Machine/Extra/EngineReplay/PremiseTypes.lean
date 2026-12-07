import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.Proof.Machine.Child

/-! Types shared by the source-local replay interface and its original case proofs. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open LinuxUser

/-- The caller's credentials after the exec commit (`ExecRead.Holds.fresh`). -/
def execCredentials (c : Credentials) : Credentials :=
  { c with
    suid := c.euid, sgid := some c.egid, fsuid := c.euid, fsgid := c.egid,
    capabilities := .empty, permittedCapabilities := .empty, keepCaps := false,
    processLimitFlag := .clear }

end ProvableZdr.Gate.Proof.Sub.ExecIsolation

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Extra

/-- The phases of the child's walk before `/engine`: setup and the failure reporter. -/
def PreEngine : ChildTrack.Phase → Prop
  | .setup _ | .reporter _ => True
  | _ => False

end ProvableZdr.Gate.Proof.Sub.ChildAssembly

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser

/-- Every child task is live and has not executed the engine. -/
def EngineFree (s : KernelState) : Prop :=
  ∀ x t, x ≠ pid1 → s.external.task? x = some t → t.exitWork = none ∧ childExecutable s x ≠ some 4

open ProvableZdr.Gate.FrameProofs LinuxUserProofs LinuxUserProofs.EngineProjection

/-- What the paired solo reply of a live engine's call provides: the solo step with the same
events, an exit-free edge after which the engine is live with no fatal status, and the
next-source fields at the two successors. -/
structure ReplyOutcome (run : ChildRun) (j s finish next : KernelState)
    (answers : List Syscalls.Answer) (events : List Event) : Prop where
  solo : Engine.step P s (.reply answers) = .next next events
  same : SameChildStep run.tid run.sink soloPorts.sink ⟨j,.reply answers,finish,events⟩
    ⟨s,.reply answers,next,events⟩
  quiet : Ladder.exitStatus? events = none
  alive : Unkilled finish run.tid
  live : ∀ t, finish.external.task? run.tid = some t → t.exitWork = none
  context : ∀ t, finish.external.task? run.tid = some t →
    (t.phase = .user ∨ (∃ ctx, t.phase = .parked ctx) ∨ (∃ entry, t.phase = .syscall entry)) →
    runSem run (engineSocketView finish) next
  reply : KernelData.PendingSyscall finish.external run.tid → ∀ ans u es,
    Engine.step P finish (.reply ans) = .next u es → ∃ v events, Engine.step P next (.reply ans) = .next v events
  waits : ∀ t entry, finish.external.task? run.tid = some t → ChildWaiting t.phase entry →
    ∃ other, next.external.task? run.tid = some other ∧ ChildWaiting other.phase entry
  trap : ∀ t cause, finish.external.task? run.tid = some t → t.phase = .trapped cause →
    (next.external.task? run.tid).map Task.phase = some (.trapped cause)
  input : ∀ t, finish.external.task? run.tid = some t → (t.phase = .user ∨ ∃ ctx, t.phase = .parked ctx) →
    Llama2c.pipeBytes finish run.source = Llama2c.pipeBytes next soloPorts.source

end ProvableZdr.Gate.Proof.Extra.EngineReplay
