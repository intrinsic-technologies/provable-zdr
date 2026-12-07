import ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ChildProcessor

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContext
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack KernelFrame

/-- The scheduler records a saved context, a completed syscall, or the exact interrupted
entry it rewinds. Instruction-specific register and memory facts are recovered by each caller. -/
def StoredContext (base : KernelState) (tid : Tid) (ctx : Machine.ThreadContext) : Prop :=
  RestorableContext ctx ∧ ResumeOrigin base tid (contextView ctx)

def StoredEntry (base : KernelState) (tid : Tid) (entry : SyscallEntry) : Prop :=
  ResumeOrigin base tid (entryView entry) ∧ ∀ v, StoredContext base tid (entry.complete v)

def StoredPhase (base : KernelState) (tid : Tid) : Task.Phase → Prop
  | .parked ctx | .starting ctx _ => StoredContext base tid ctx
  | .syscall e | .blocked e _ => StoredEntry base tid e
  | .interrupted e code => StoredEntry base tid e ∧
      ∃ t, base.external.task? tid = some t ∧ t.phase = .interrupted e code
  | _ => True

def StoredRows (base : KernelState) (tid : Tid) (k : KernelData) : Prop :=
  ∀ t, k.task? tid = some t → StoredPhase base tid t.phase

structure ThreadRows (base s : KernelState) (tid : Tid) : Prop where
  cpu : VM.ProcessorReady s
  setup : VM.SyscallSetup s
  stored : StoredRows base tid s.external
  live : ∀ t, s.external.task? tid = some t → t.phase = .user → s.external.current = some tid →
    ReadyToStepAt 0 true s ∧ ResumeOrigin base tid (Extra.ChildTrack.live s)

private theorem ThreadRows.handler {base s tid} (rows : ThreadRows base s tid) :
    ByMode.ThreadRows base s tid .handler :=
  ⟨rows.cpu, rows.setup, rows.stored, rows.live⟩

private theorem ofHandler {base s tid} (rows : ByMode.ThreadRows base s tid .handler) :
    ThreadRows base s tid :=
  ⟨rows.cpu, rows.setup, rows.stored, rows.live⟩

theorem ThreadRows.source {s tid t} (old : ChildProcessor s tid)
    (found : s.external.task? tid = some t) : ThreadRows s s tid :=
  ofHandler (ByMode.ThreadRows.source old found .handler)

theorem ThreadRows.context {s u tid} (th : ThreadRows s u tid) {r}
    (showing : taskResume? u tid = some r) : ResumeOrigin s tid r :=
  th.handler.context showing

theorem ThreadRows.processor {s u tid} (rows : ThreadRows s u tid) : ChildProcessor u tid :=
  rows.handler.processor

private theorem phase_stored {s tid k u} (frame : PhaseFrame k u) (old : StoredRows s tid k) : StoredRows s tid u :=
  ByMode.phase_stored (mode := .handler) frame old

theorem ThreadRows.delivery {base s u tid id es out intr} (old : ThreadRows base s tid)
    (restart : ∀ n code, intr = some (n,code) → ThreadRows base (Engine.settleInterrupted s n code none) tid)
    (ready : Files.DeliveryReady s.external) (rseq : ∀ task, s.external.task? id = some task → task.rseq = none)
    (ran : Engine.deliverSignals P s id es intr = .next u out) : ThreadRows base u tid :=
  ofHandler (old.handler.delivery (fun n code intr => (restart n code intr).handler) ready rseq ran)

theorem StoredRows.set {base tid k} (old : StoredRows base tid k) {id} (t : Task)
    (row : id = tid → StoredPhase base tid t.phase) : StoredRows base tid (k.setTask id t) :=
  ByMode.StoredRows.set (mode := .handler) old t row

theorem ThreadRows.inactive {base tid} {s : KernelState} {k : KernelData} (cpu : VM.ProcessorReady s) (setup : VM.SyscallSetup s)
    (saved : StoredRows base tid k) (off : ∀ t, k.task? tid = some t → k.current = some tid → t.phase ≠ .user) :
    ThreadRows base {s with external := k} tid :=
  ofHandler (ByMode.ThreadRows.inactive cpu setup saved off)

theorem ThreadRows.install {base s tid id k} (old : ThreadRows base s tid) (rows : StoredRows base tid k)
    (t : Task) (ctx : Machine.ThreadContext) (selected : k.current = some id)
    (saved : id = tid → StoredContext base tid ctx) :
    ThreadRows base {ctx.installUser s with external := k.setTask id {t with phase := .user}} tid :=
  ofHandler (old.handler.install rows t ctx selected saved)

theorem schedule {s u : KernelState} {tid pick es} (cpu : ChildProcessor s tid) (mi : MachineInv s)
    (step : Engine.step P s (.schedule pick) = .next u es) {t} (was : s.external.task? tid = some t) :
    ThreadRows s u tid :=
  ofHandler (ByMode.schedule cpu mi step was .handler)

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContext
