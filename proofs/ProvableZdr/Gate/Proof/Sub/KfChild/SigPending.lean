import ProvableZdr.Gate.Proof.Sub.KfChild.QuietRows
import ProvableZdr.Gate.Proof.Machine.ChildExit

/-! # The `KfSigkill` handler lemmas, as one hypothesis

`SigPending` bundles the statements of the handler `SigStep`s that the reply walk uses and that
this module does not import (`Sub/KfSigkill/SigIO.lean`, `SigExec.lean`, `SigReap.lean`,
`SigExit.lean`). Each conjunct is a verbatim copy of the statement there, in namespace
`ProvableZdr.Gate.Proof.KfSigkill`. With those modules imported, `SigPending` is proved by
`⟨@KfSigkill.handler_0_sig, @KfSigkill.handler_1_sig, @KfSigkill.handler_16_sig,
@KfSigkill.handler_19_sig, @KfSigkill.handler_20_sig, @KfSigkill.handler_59_sig,
@KfSigkill.handler_61_sig, @KfSigkill.exiting_edge_sig⟩`; `ZombiesGone` and
`zombiesGone_of_facts` below are COPIES of `KfSigkill.ZombiesGone` and
`KfSigkill.zombiesGone_of_facts` (`SigReap.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Proof ProvableZdr.Gate.Proof.KfSigkill

/-- Copy of `KfSigkill.ZombiesGone` (`SigReap.lean`). -/
def ZombiesGone (k : KernelData) : Prop :=
  ∀ pid p, k.process? pid = some p → p.exitStatus.isSome = true →
    ∀ q t, k.task? q = some t → t.process ≠ pid

/-- Copy of `KfSigkill.zombiesGone_of_facts` (`SigReap.lean`). -/
theorem zombiesGone_of_facts {k : KernelData} {child : Option Tid} (facts : Procs.Facts k child) :
    ZombiesGone k := by
  intro pid p found zombie q t got same
  have lead := facts.leaders q t got
  rw [lead] at same
  subst same
  exact ProcessDomain.departed facts.tasks facts.groups found zombie
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some got))

set_option linter.unusedVariables false in
/-- The `KfSigkill` handler lemmas, each conjunct verbatim: `handler_0_sig`,
`handler_1_sig`, `handler_19_sig`, `handler_20_sig` (`SigIO.lean`), `handler_16_sig`
(`SigIO.lean`), `handler_59_sig` (`SigExec.lean`), `handler_61_sig` (`SigReap.lean`) and
`exiting_edge_sig` (`SigExit.lean`). -/
def SigPending : Prop :=
  (∀ {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 0 raw answers cpu = .ok r), SigStep owner k r.kernel) ∧
  (∀ {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r), SigStep owner k r.kernel) ∧
  (∀ {owner : Tid} {k : KernelData} {raw : RawArguments} {answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k)
    (site : Transfers.IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r), SigStep owner k r.kernel) ∧
  (∀ {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 19 raw answers cpu = .ok r), SigStep owner k r.kernel) ∧
  (∀ {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 20 raw answers cpu = .ok r), SigStep owner k r.kernel) ∧
  (∀ {owner : Tid} {k : KernelData} {raw answers cpu r} {task : Task} {entry}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (found : k.task? owner = some task) (phase : task.phase = .syscall entry)
    (leader : task.process.leaderTid = owner)
    (alone : ∀ q t, k.task? q = some t → t.process = task.process → q = owner)
    (ran : Syscalls.execute k 59 raw answers cpu = .ok r), SigStep owner k r.kernel) ∧
  (∀ {owner : Tid} {k : KernelData} {raw : RawArguments} {answers cpu r}
    (selected : k.current = some owner) (zombies : ZombiesGone k)
    (ran : Syscalls.execute k 61 raw answers cpu = .ok r), SigStep owner k r.kernel) ∧
  (∀ {s u : KernelState} {answers : List Answer} {r : Result} {es}
    {work : Task.ExitWork} {t : Tid} {task : Task} (sockets : OnlyVsockSockets s.external)
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .exiting work) (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, s.external.process? pid = some g → g.parentThread ≠ some t)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (completed : Engine.completeSyscall P s t r = .next u es),
    SigStep t s.external u.external)

namespace SigPending
variable (pending : SigPending)
include pending

theorem handler_0_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 0 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  pending.1 selected ready sockets targets ran

theorem handler_1_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  pending.2.1 selected ready sockets targets ran

theorem handler_16_sig {owner : Tid} {k : KernelData} {raw : RawArguments} {answers cpu r}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k)
    (site : Transfers.IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  pending.2.2.1 selected ready site ran

theorem handler_59_sig {owner : Tid} {k : KernelData} {raw answers cpu r} {task : Task} {entry}
    (selected : k.current = some owner) (ready : Files.DeliveryReady k) (sockets : OnlyVsockSockets k)
    (found : k.task? owner = some task) (phase : task.phase = .syscall entry)
    (leader : task.process.leaderTid = owner)
    (alone : ∀ q t, k.task? q = some t → t.process = task.process → q = owner)
    (ran : Syscalls.execute k 59 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  pending.2.2.2.2.2.1 selected ready sockets found phase leader alone ran

theorem handler_61_sig {owner : Tid} {k : KernelData} {raw : RawArguments} {answers cpu r}
    (selected : k.current = some owner) (zombies : ZombiesGone k)
    (ran : Syscalls.execute k 61 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  pending.2.2.2.2.2.2.1 selected zombies ran

theorem exiting_edge_sig {s u : KernelState} {answers : List Answer} {r : Result} {es}
    {work : Task.ExitWork} {t : Tid} {task : Task} (sockets : OnlyVsockSockets s.external)
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (phase : task.phase = .exiting work) (group : task.process ≠ .namespaceInit)
    (parents : ∀ pid g, s.external.process? pid = some g → g.parentThread ≠ some t)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (completed : Engine.completeSyscall P s t r = .next u es) :
    SigStep t s.external u.external :=
  pending.2.2.2.2.2.2.2 sockets current found phase group parents ran completed

end SigPending

end ProvableZdr.Gate.Proof.Sub.KfChild
