import ProvableZdr.Gate.Contracts.Launch.KilledOrLoaderSplit
import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOrder
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base

/-! # `FatalOnlyKills`: statements

The target and the site facts it is proved from.

* Local copies of `Sub/PhaseWindows/ChildOutcome.lean`: `AtFork`, `OutcomeWindows`,
  `FatalOnlyKills`, verbatim apart from the namespace.
* External hypotheses, taken as explicit arguments: `PreExecNoTrap` (`Machine/Invariant.lean`
  `runSafe.gap_child` / `preExecChild_trap_signal`) and `PreExecExecPath`.
* `PreExecWriteReader` is proved here. `StatusFill` and `OutputFill` are the pipe catalogs of
  the loader-death observation. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt

/-- The context at PID 1's fork of an emitting attempt's child. -/
def AtFork (P : List Edge → Attempt → Tid → PipeId → List Edge → Edge → List Edge → Prop) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt} {tid : Tid}
    {status : PipeId} {prior : List Edge} {fork : Edge} {suffix : List Edge} {c : Call},
    Invariant installed h s w → (monAt installed h).attempts[idx]? = some q →
    q.emittedReply.isSome = true → q.child = some tid → q.pipes[2]? = some status →
    attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix → fork.call = some c → c.tid = pid1 →
    c.nr = 57 → c.result = some (Int.ofNat tid.val) → P h q tid status prior fork suffix

/-- The three windows of the pre-exec outcome. -/
def OutcomeWindows (W : List Edge → Prop) (tid : Tid) (status : PipeId) (suffix : List Edge) :
    Prop :=
  (firstPreExecOutcome tid status suffix = none → W suffix) ∧
  (∀ earlier edge later o, suffix = earlier ++ edge :: later →
    (∀ x ∈ earlier, preExecObservation tid status x = none) →
    preExecObservation tid status edge = some o → W (earlier ++ [edge])) ∧
  (∀ earlier edge later, suffix = earlier ++ edge :: later →
    (∀ x ∈ earlier, preExecObservation tid status x = none) →
    preExecObservation tid status edge = some .reporterBlocked → W later)

/-- In each window a fatal signal of the child is SIGKILL or the loader. -/
def FatalOnlyKills : Prop :=
  AtFork fun h q tid status _ _ suffix =>
    OutcomeWindows (FatalOnlyKill ⟨h, none⟩ q tid) tid status suffix

/-- Explicit premise (`Machine/Invariant.lean` `runSafe.gap_child` / `preExecChild_trap_signal`):
a pre-exec child's instructions do not trap. -/
def PreExecNoTrap : Prop :=
  ∀ {h s w} {inputs : StepInputs} {tid : Tid} (owner : KernelData.UserExecution s.external tid)
    {trap : Trap} {after : KernelState}, Invariant installed h s w → tid ≠ pid1 →
    childExecutable s tid ≠ some 4 → LinuxUser.Attempt.run P s owner inputs ≠ .trap trap after

/-- Explicit premise: the child's `execve` names `/engine`, and a
loader death it causes names inode 4. -/
def PreExecExecPath : Prop :=
  ∀ {h s w tid answers u es} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → tid ≠ pid1 → childExecutable s tid ≠ some 4 →
    Engine.syscallNumber call.entry.context = 59 → Engine.step P s (.reply answers) = .next u es →
    memory s tid (Engine.syscallArguments call.entry.context).arg1.toNat 8 =
      some ("/engine".toUTF8.push 0) ∧
    ∀ pid file, Event.execLoaderDeath pid file ∈ es → file = 4

/-- While the status pipe is empty, only the child's marker write fills it. -/
def StatusFill : Prop :=
  AtFork fun _ _ tid status _ _ suffix =>
    ∀ (k : Nat) (e : Edge), suffix[k]? = some e → Llama2c.pipeBytes e.before status = [] →
      Llama2c.pipeBytes e.after status ≠ [] → preExecObservation tid status e = some .markerWritten

/-- While the output pipe is empty, only the engine fills it, after the child's exec. -/
def OutputFill : Prop :=
  AtFork fun _ q tid _ _ _ suffix =>
    ∀ o, q.pipes[1]? = some o → ∀ (k : Nat) (e : Edge), suffix[k]? = some e →
      Llama2c.pipeBytes e.before o = [] → Llama2c.pipeBytes e.after o ≠ [] →
      ∃ j ≤ k, ∃ x, suffix[j]? = some x ∧ executed x tid = true

/-- The observed conditions that justify a loader death and a voluntary exit. -/
structure ExitConditions where
  loader : Prop
  voluntary : Prop

/-- The fatal-signal catalog permits every voluntary exit. -/
instance : Coe Prop ExitConditions := ⟨fun loader => ⟨loader, True⟩⟩

/-- SIGKILL is always permitted. The loader and voluntary conditions determine
whether a core-dumping SIGSEGV or an exit code is permitted. -/
def ConditionalStatus (allowed : ExitConditions) : ExitStatus → Prop
  | .killed sig core => sig = Signal.SIGKILL ∨ (sig = Signal.SIGSEGV ∧ core = true ∧ allowed.loader)
  | .exited _ => allowed.voluntary

theorem ConditionalStatus.mono {a b voluntary : Prop} (imp : a → b) {st : ExitStatus} (good : ConditionalStatus ⟨a, voluntary⟩ st) :
    ConditionalStatus ⟨b, voluntary⟩ st := by
  cases st with
  | killed sig core =>
    rcases good with kill | ⟨segv, core, l⟩
    · exact .inl kill
    · exact .inr ⟨segv, core, imp l⟩
  | exited _ => exact good

end ProvableZdr.Gate.Proof.KfSigkill
