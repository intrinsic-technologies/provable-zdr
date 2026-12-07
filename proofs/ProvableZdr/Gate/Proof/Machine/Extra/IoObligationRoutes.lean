import ProvableZdr.Gate.Proof.Machine.Extra.IoBlocked
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace IoFormation

/-- Each constructor identifies both the issuing handler and the installed wait. A
vectored operation can park with a scalar wait when just one buffer remains. -/
inductive Path : BitVec 64 → Wait → Prop where
  | readPipe (file addr count) : Path 0 (.pipeRead file addr count)
  | readReceive (it) : Path 0 (.socket (.vsock (.receive it)))
  | writePipe (file addr count doneBytes) : Path 1 (.pipeWrite file addr count doneBytes)
  | writeSend (it) : Path 1 (.socket (.vsock (.send it)))
  | readvPipeSingle (file addr count) : Path 19 (.pipeRead file addr count)
  | readvPipeVector (file bs count) : Path 19 (.pipeReadv file bs count)
  | readvReceive (it) : Path 19 (.socket (.vsock (.receive it)))
  | writevPipeSingle (file addr count doneBytes) : Path 20 (.pipeWrite file addr count doneBytes)
  | writevPipeVector (file bs count doneBytes) : Path 20 (.pipeWritev file bs count doneBytes)
  | writevSend (it) : Path 20 (.socket (.vsock (.send it)))

inductive HandlerNo where
  | read | write | readv | writev

def HandlerNo.number : HandlerNo → BitVec 64
  | .read => 0 | .write => 1 | .readv => 19 | .writev => 20

def HandlerNo.body : HandlerNo → RawArguments → SysM Outcome
  | .read, raw => Files.Read.execute (.decode raw)
  | .write, raw => Files.Write.execute (.decode raw)
  | .readv, raw => Files.Readv.execute (.decode raw)
  | .writev, raw => Files.Writev.execute (.decode raw)

theorem HandlerNo.lookup (n : HandlerNo) :
    catalog.lookup n.number = some (fun raw => growingStacks (n.body raw)) := by
  cases n <;> rfl

/-- The successful inner attempt, after the actual stack growth. The blocked
dispatch skips driver release, so its result kernel is the body's last kernel. -/
structure BodyAt (n : HandlerNo) {h} {s : KernelState} {w tid} (call : KernelData.PendingSyscall s.external tid)
    (start last : Context) (t : Task) (wait : Wait) : Prop where
  inv : Invariant installed h s w
  machine : MachineInv s
  rows : IoRows s.external last.kernel
  descriptions : IoDescriptions s.external last.kernel
  pending : s.external.pendingSyscall? tid = some call
  number : Engine.syscallNumber call.entry.context = n.number
  growth : KernelFrame.Grows s.external start.kernel
  run : (n.body (Engine.syscallArguments call.entry.context)).run start = .ok (.blocked,last)
  dispatch : ∃ answers r, Syscalls.execute s.external n.number
    (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r ∧
    r.outcome = .blocked ∧ r.kernel = last.kernel
  row : last.kernel.task? tid = some t
  phase : t.phase = .blocked call.entry wait

def Classifies (n : HandlerNo) : Prop :=
  ∀ {h} {s : KernelState} {w tid} {c : KernelData.PendingSyscall s.external tid} {a b t wait},
    BodyAt n (h := h) (w := w) c a b t wait → Path n.number wait

def Operands (s : KernelState) (tid : Tid) (entry : SyscallEntry) (k : KernelData)
    (t : Task) (wait : Wait) : Prop :=
  (tid = pid1 ∨ childExecutable s tid ≠ some 4) →
    waitArgs {s with external := k} tid t entry wait ∧
    (tid ≠ pid1 → childWait entry wait) ∧ (tid = pid1 → ParentWaitArgs entry wait)

/-- Local facts needed at each park. The non-connect clause follows from the
path constructor and the socket validity clause is vacuous for every pipe. -/
def ParkFacts (s : KernelState) (tid : Tid) (entry : SyscallEntry) (k : KernelData)
    (t : Task) (wait : Wait) : Prop :=
  retainedFile k wait ∧ (match wait with
    | .socket sw => k.sockets.socketWaitValid k.openFiles k.nextPidIdentity sw = true
    | _ => True) ∧ Operands s tid entry k t wait

def CaseAt (n : HandlerNo) (wait : Wait) : Prop :=
  ∀ {h} {s : KernelState} {w tid} {c : KernelData.PendingSyscall s.external tid} {a b t},
    BodyAt n (h := h) (w := w) c a b t wait → ParkFacts s tid c.entry b.kernel t wait

theorem open_ne_blocked {k raw answers cpu r}
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) : r.outcome ≠ .blocked := by
  obtain ⟨_,_,_,_,_,returned,_,_⟩ := Proof.Files.dispatch_return
    (show catalog.lookup 2 = some (Handler.returning fun a => growingStacks
      (Files.Open.execute (.decode a))) from rfl) ran
  rw [returned]
  intro h
  cases h

/-- Dispatch at a single source of the induction. Its frame and caller facts
come from that source and its successful reply. -/
theorem blockedAt {h s w tid answers r} (c : KernelData.PendingSyscall s.external tid)
    (inv : Invariant installed h s w) (machine : MachineInv s) (pending : s.external.pendingSyscall? tid = some c)
    (numbers : (Engine.syscallNumber c.entry.context).toNat ∈ ([0,1,2,19,20] : List Nat))
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context)
      (Engine.syscallArguments c.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) (rows : IoRows s.external r.kernel) (descs : IoDescriptions s.external r.kernel)
    {t wait} (row : r.kernel.task? tid = some t) (phase : t.phase = .blocked c.entry wait)
    (form : ∀ {n : HandlerNo} {a b}, BodyAt n (h := h) (w := w) c a b t wait → r.kernel = b.kernel →
      ParkFacts s tid c.entry b.kernel t wait ∧ ∀ f, wait ≠ .socket (.vsock (.connect f))) :
    ParkFacts s tid c.entry r.kernel t wait ∧ ∀ f, wait ≠ .socket (.vsock (.connect f)) := by
  have handle (n : HandlerNo) (num : Engine.syscallNumber c.entry.context = n.number) : ParkFacts s tid c.entry r.kernel t wait ∧
        (∀ f, wait ≠ .socket (.vsock (.connect f))) := by
    obtain ⟨last,body,eq⟩ := blocked_catalog_handler n.lookup (num ▸ ran) blocked
    obtain ⟨start,grew,inner,bodyRan,final⟩ :=
      KernelFrame.stack_retries (Q := fun out k => ∃ start : Context, KernelFrame.Grows s.external start.kernel ∧
        ∃ inner : Context, (n.body (Engine.syscallArguments c.entry.context)).run start = .ok (out,inner) ∧ k = inner.kernel)
        (fun grow act => ⟨_,grow,_,act,rfl⟩) body
    rw [eq.trans final] at row rows descs ⊢
    let site : BodyAt n (h := h) (w := w) c start inner t wait :=
      ⟨inv,machine,rows,descs,pending,num,grew,bodyRan,⟨_,_,num ▸ ran,blocked,eq.trans final⟩,row,phase⟩
    exact form site (eq.trans final)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at numbers
  rcases numbers with nr | nr | nr | nr | nr
  · exact handle .read (BitVec.eq_of_toNat_eq nr)
  · exact handle .write (BitVec.eq_of_toNat_eq nr)
  · exact (open_ne_blocked ((show Engine.syscallNumber c.entry.context = 2 from BitVec.eq_of_toNat_eq nr) ▸ ran) blocked).elim
  · exact handle .readv (BitVec.eq_of_toNat_eq nr)
  · exact handle .writev (BitVec.eq_of_toNat_eq nr)

/-- The raw descriptor is the selected task's descriptor. Engine descriptors
never name sockets, for all five numbers including open's raw argument. -/
theorem engineRawApart {s : KernelState} {tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (image : childExecutable s tid = some 4)
    {g} (raw : Quiet.rawFile? s.external (Engine.syscallArguments call.entry.context) = some g)
    (sid : SocketId) : g.target ≠ .socket sid := by
  obtain ⟨selected,row,_⟩ := pendingSyscall_lookup call
  rw [Quiet.rawFile_eq selected] at raw
  simp only [childExecutable,row,Option.bind_some,Option.bind_eq_some_iff] at image
  obtain ⟨sp,found,exe⟩ := image
  exact mi.engineSockets tid call.task sp row found exe _ _ raw sid

/-- In the forked gate copy only scalar write belongs to the I/O list. -/
theorem gateIoIsWrite {s : KernelState} {tid} (mi : MachineInv s)
    (c : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4)
    (listed : (Engine.syscallNumber c.entry.context).toNat ∈ ([0,1,2,19,20] : List Nat)) :
    Engine.syscallNumber c.entry.context = 1 := by
  have ok := (mi.childCalls.gate.pending tid child c gate).allowed
  have onlyWrite : ∀ n ∈ ([0,1,2,19,20] : List Nat), n ∈ childGateNumbers → n = 1 := by decide
  exact BitVec.eq_of_toNat_eq (onlyWrite _ listed ok)

end IoFormation
end ProvableZdr.Gate.Proof.Extra.KernelStop
