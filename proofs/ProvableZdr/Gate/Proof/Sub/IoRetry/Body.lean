import ProvableZdr.Gate.Proof.Sub.IoRetry.Defs
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume

/-! # Retried transfers: the two step-local frames

The resume step `growingStacks (withDriverReleaseOnCompletion tid (resumeStep tid))` of a task
blocked on a transfer wait splits into stack growths, one retry (`Resume.RetryTrace`) and the
driver sweep. Two facts about it are stated here and proved in their own files:

* `BodyFrames`: the chosen wait body (`Resume.ChosenBody`: the interrupt body or the retry), run
  from `Resume.started g tid task entry`, ends in `BodyPost`: every row except the caller's is
  kept, only the caller's space changes, sockets and descriptions keep the shapes of
  `IoRetrySockets` / `IoDescriptions`, and the caller's phase matches the outcome.
* `RetryGrowthOwn`: a `.grewStack` error of one attempt names the caller's own space, so stack
  growth changes no other space. -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Extra.KernelStop (IoDescriptions)

/-- State-local facts at the kernel `g` the retry starts from (after any stack growth). -/
structure BodySource (g : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) (wait : Wait) : Prop where
  found : g.task? tid = some task
  blocked : task.phase = .blocked entry wait
  transfer : TransferWait wait
  away : g.current ≠ some tid
  ready : Files.DeliveryReady g
  free : VM.NoKvm g
  sockets : OnlyVsockSockets g
  /-- The caller is the only thread of its process (`Procs.TaskLeaders`). -/
  solo : ∀ id t, g.task? id = some t → t.process = task.process → id = tid
  /-- A gate child's transfer is a pipe transfer. -/
  childPipe : tid ≠ pid1 → (∃ f b n, wait = .pipeRead f b n) ∨ (∃ f bs n, wait = .pipeReadv f bs n) ∨
    (∃ f b n d, wait = .pipeWrite f b n d) ∨ (∃ f bs n d, wait = .pipeWritev f bs n d)

/-- The caller's phase after the body, by outcome. A body that returns or blocks leaves its
caller selected; one that exits (a child's fatal SIGPIPE) leaves it exiting with no TID store and
no held wait. -/
def OutPhase (tid : Tid) (entry : SyscallEntry) (k : KernelData) (new : Task) : Outcome → Prop
  | .returns _ => k.current = some tid ∧ new.phase = .syscall entry
  | .blocked => k.current = some tid ∧ ∃ w, new.phase = .blocked entry w
  | .exits => tid ≠ pid1 ∧ ∃ work, new.phase = .exiting work ∧ work.childTidStore = none ∧ work.wait = none
  | .restores _ _ => False
  | .executes _ _ => False

/-- The kernel `k` after the chosen body, relative to the kernel `g` before the retry started. -/
structure BodyPost (g : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) (out : Outcome)
    (k : KernelData) : Prop where
  groups : ∀ pid p', k.process? pid = some p' → ∃ p, g.process? pid = some p ∧ p'.sharedPending = p.sharedPending
  exe : ∀ sid, (k.space? sid).bind (·.executable) = (g.space? sid).bind (·.executable)
  others : ∀ id, id ≠ tid → k.task? id = g.task? id
  peers : ∀ sid, sid ≠ task.space → k.space? sid = g.space? sid
  fs : k.fileSystem = g.fileSystem
  ident : k.nextPidIdentity = g.nextPidIdentity
  tables : k.fileTables = g.fileTables
  sockets : tid ≠ pid1 → ∀ sid, k.socket? sid = g.socket? sid
  socks : IoRetrySockets g k
  descriptions : IoDescriptions g k
  self : ∃ new, k.task? tid = some new ∧ new.process = task.process ∧ new.space = task.space ∧
    new.robustHead = task.robustHead ∧
    (∀ i ∈ new.pendingSignals, i ∈ task.pendingSignals ∨ i.number = Signal.SIGPIPE) ∧
    OutPhase tid entry k new out

/-- The chosen body of a transfer retry ends in `BodyPost`. -/
def BodyFrames : Prop :=
  ∀ {g : KernelData} {tid task entry wait} {body : SysM Outcome} {c mid : Context} {out : Outcome},
    BodySource g tid task entry wait → Resume.ChosenBody tid task entry wait body →
    c.kernel = Resume.started g tid task entry → body.run c = .ok (out, mid) →
    BodyPost g tid task entry out mid.kernel

/-- One attempt of a transfer retry grows only the caller's own stack. -/
def RetryGrowthOwn : Prop :=
  ∀ {tid : Tid} {c : Context} {task entry wait} {sp start count rem : Nat},
    c.kernel.task? tid = some task → task.phase = .blocked entry wait → TransferWait wait →
    Files.DeliveryReady c.kernel → OnlyVsockSockets c.kernel →
    (withDriverReleaseOnCompletion tid (resumeStep tid)).run c =
      .error (.input (.grewStack sp start count rem)) →
    sp = task.space.val

end ProvableZdr.Gate.Proof.Sub.IoRetry
