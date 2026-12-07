import ProvableZdr.Gate.TraceProofs.ChildWalk
import ProvableZdr.Gate.TraceProofs.RegularRead
import ProvableZdr.Gate.TraceProofs.MissingDescriptor

/-! # The engine's syscall site in the projection walk

A selected `.reply` decision with the engine current answers the engine's pending call. This
module builds the two `StartupCall.Pending` sites from `childSem` and the site facts, classifies
the call by its number, and reduces `ChildWalkCases.reply` to one handler per number in
`Llama2c.allowedNumbers`.

The site facts come from the frozen machine invariant on the skeleton:

| premise here | `MachineInv` field |
|---|---|
| `EngineCalls.entry` (`EngineEntryFacts`) | `childCalls.engine.pending` (`ChildEngineEntry`, same two fields) |
| `JointSiteFrame.filters` | `seccomp` |
| `JointSiteFrame.kvm` | `pid1.noKvm` |
| `JointSiteFrame.quiet`, `JointSiteFrame.refresh` | not exposed; see below |

`quiet` (no pending signal on the engine at a reply before the SIGKILL delivery cut) and
`refresh` (no rseq notification: the engine never registers rseq) are not fields of
`MachineInv`; they are named premises until a producer exposes them. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUserProofs LinuxUserProofs.Generated LinuxUserProofs.EngineProjection ProvableZdr.Gate.Proof

/-- The two fields of the skeleton's `ChildEngineEntry` (`Proof/Machine/Child.lean`). -/
structure EngineEntryFacts (entry : SyscallEntry) : Prop where
  allowed : (Engine.syscallNumber entry.context).toNat ∈ Llama2c.allowedNumbers
  args : Llama2c.argsOk (Engine.syscallNumber entry.context).toNat
    (Engine.syscallArguments entry.context) = true

/-- Both kernels at the engine's pending call, with the walk relation and the call's facts. -/
structure ChildSyscallSite (run : ChildRun) (j s : KernelState) (jt st : Task) (e : SyscallEntry) : Prop where
  joint : StartupCall.Pending j run.tid jt e
  solo : StartupCall.Pending s run.tid st e
  related : Rel (ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7)) Flags.none j s
  call : EngineEntryFacts e
  files : OpenAgree run.tid j.external s.external

/-- What one handler produces: the solo reply, the paired step, and the relation after it. -/
def ReplyPair (run : ChildRun) (j s finish : KernelState) (answers : List Syscalls.Answer) (events : List Event) : Prop :=
  ∃ next, Engine.step P s (.reply answers) = .next next events ∧
    SameChildStep run.tid run.sink soloPorts.sink ⟨j,.reply answers,finish,events⟩ ⟨s,.reply answers,next,events⟩ ∧
    runSem run (engineSocketView finish) next

/-- The handler for the calls numbered `n`. The site and the live solo prefix are its inputs. -/
def ReplyHandler (run : ChildRun) (loaded : KernelState) (n : Nat) : Prop :=
  ∀ {j s jt st e answers finish events past}, ChildSyscallSite run j s jt st e →
    (Engine.syscallNumber e.context).toNat = n →
    AdmittedEdges loaded past s → (∀ edge ∈ past, Ladder.exitStatus? edge.events = none) →
    Engine.step P j (.reply answers) = .next finish events → ReplyPair run j s finish answers events

end ProvableZdr.Gate.FrameProofs
