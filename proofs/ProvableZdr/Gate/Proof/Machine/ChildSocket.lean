import ProvableZdr.Gate.Proof.Machine.ChildPipe
import ProvableZdr.Gate.LinuxLemmas.FileTable

/-! # `socket` (41): PID 1 installs a new socket description

Only PID 1 issues `socket`, with `SOCK_CLOEXEC` (`Coverage.Pid1CallRegisters.socket`). The handler
reserves a descriptor of the caller's table (`DescriptorReservationChoice`), allocates the socket
record and installs one new description under a close-on-exec descriptor (`Fields.installed`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A step that is `Handled` and keeps the selected task and the task table. -/
structure Steady (k u : KernelData) : Prop where
  handled : Handled k u
  current : u.current = k.current
  tasks : u.tasks = k.tasks

namespace Steady

theorem refl (k : KernelData) : Steady k k := ⟨.refl k, rfl, rfl⟩

theorem trans {a b c : KernelData} (ab : Steady a b) (bc : Steady b c) : Steady a c :=
  ⟨ab.handled.trans bc.handled, bc.current.trans ab.current, bc.tasks.trans ab.tasks⟩

end Steady

namespace Walk

/-- Every successful run of `op` is `Steady`. -/
def Steadies {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, op.run ctx = .ok (v, last) → Steady ctx.kernel last.kernel

theorem Reads.steadies {α : Type} {op : SysM α} (reads : Reads op) : Steadies op := by
  intro ctx last v ran
  rw [reads ran]
  exact .refl _

theorem Reads.require {α : Type} (r : Recorded α) (fact : MissingFact) : Reads (r.require fact) := by
  unfold Recorded.require liftRequire
  repeat' reads_step

theorem Reads.discard {α : Type} {op : SysM α} (reads : Reads op) : Reads (discard op) := by
  rw [show Functor.discard op = (op >>= fun _ => pure ()) from rfl]
  exact Walk.Reads.bind reads (fun _ => Walk.Reads.ret _)

/-- An answer that is a listed error, success, or a gap (`readErrorAnswerOrGap?`) only reads. -/
theorem Reads.answerOrGap (errors uncovered : List Errno) (gap : String) :
    Reads (readErrorAnswerOrGap? errors uncovered gap) := by
  unfold readErrorAnswerOrGap? noAnswerLeft
  repeat' reads_step

end Walk

namespace Installs
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Walk Transfers

theorem Reads.sockCreate (arguments : Create.Arguments) : Reads (Create.sockCreate arguments) := by
  unfold Create.sockCreate
  repeat' first
    | with_reducible apply Reads.errors
    | with_reducible apply Reads.require
    | reads_step

/-- lean-x86: the file allocation after the reservation (`sock_alloc_file`) reads one
answer, an expected error, or a gap. -/
theorem Reads.fileAllocError :
    Reads (readErrorAnswerOrGap? [] Create.fileAllocationErrnos Create.unmodeledFileFailure) :=
  fun ran => Reads.answerOrGap _ _ _ ran

/-- What `socket` leaves: a steady step, or one new description under a descriptor of the caller's
table after the socket record is allocated. -/
def Socketed (k u : KernelData) (flag : Bool) : Prop :=
  Steady k u ∨ ∃ mid caller fd file sockets, Steady k mid ∧ mid.currentTask? = some caller ∧
    u = ({ mid with sockets := sockets } : KernelData).installOpenFile caller.fileTable fd file flag

private def Lands (k : KernelData) (flag : Bool) (op : SysM (BitVec 64)) : Prop :=
  ∀ {ctx last v}, Steady k ctx.kernel → op.run ctx = .ok (v, last) → Socketed k last.kernel flag

private theorem Lands.seq {k : KernelData} {flag : Bool} {α : Type} {op : SysM α}
    {f : α → SysM (BitVec 64)} (first : Steadies op) (rest : ∀ x, Lands k flag (f x)) :
    Lands k flag (op >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x (prior.trans (first left)) right

private theorem Lands.ret {k : KernelData} {flag : Bool} (v : BitVec 64) :
    Lands k flag (pure v) := by
  rintro _ _ _ prior ⟨⟩; exact .inl prior

private theorem Lands.branch {k : KernelData} {flag : Bool} (c : Prop) [Decidable c]
    (yes no : SysM (BitVec 64)) (left : Lands k flag yes) (right : Lands k flag no) :
    Lands k flag (if c then yes else no) := by
  split <;> assumption

/-- As `Lands`, from a state whose selected task is `task`: lean-x86 reads the caller
once (`getCurrentTask`) and installs into its table at the end. -/
private def LandsFrom (k : KernelData) (flag : Bool) (task : Task) (op : SysM (BitVec 64)) : Prop :=
  ∀ {ctx last v}, Steady k ctx.kernel → ctx.kernel.currentTask? = some task →
    op.run ctx = .ok (v, last) → Socketed k last.kernel flag

private theorem Lands.task {k : KernelData} {flag : Bool} {f : Task → SysM (BitVec 64)}
    (rest : ∀ task, LandsFrom k flag task (f task)) : Lands k flag (getCurrentTask >>= f) := by
  intro ctx last v prior ran
  obtain ⟨task, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := run_getCurrentTask got
  subst same
  exact rest task prior found tail

private theorem LandsFrom.seq {k : KernelData} {flag : Bool} {task : Task} {α : Type} {op : SysM α}
    {f : α → SysM (BitVec 64)} (first : Reads op) (rest : ∀ x, LandsFrom k flag task (f x)) :
    LandsFrom k flag task (op >>= f) := by
  intro ctx last v prior found ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  have same : mid.kernel = ctx.kernel := first left
  exact rest x (by rw [same]; exact prior) (by rw [same]; exact found) right

/-- The install: the socket record joins the table read from the state, and one description goes
under the reserved descriptor of the caller's table. -/
private theorem LandsFrom.install {k : KernelData} {flag : Bool} {task : Task}
    {f : Context → SysM (BitVec 64)}
    (step : ∀ (c : Context) {last v}, (f c).run c = .ok (v, last) → ∃ fd file sockets,
      last.kernel = ({ c.kernel with sockets := sockets } : KernelData).installOpenFile
        task.fileTable fd file flag) :
    LandsFrom k flag task (get >>= f) := by
  intro ctx last v prior found ran
  obtain ⟨fd, file, sockets, eq⟩ := step ctx (run_get_bind ran)
  exact .inr ⟨ctx.kernel, task, fd, file, sockets, prior, found, eq⟩

/-- lean-x86 `Socket.Create.execute`: the socket, the descriptor reservation
(`DescriptorReservationChoice`), the file allocation answer, then the install. -/
theorem socket_run (arguments : Create.Arguments) {ctx last : Context} {v : BitVec 64}
    (ran : (Create.execute arguments).run ctx = .ok (v, last)) :
    Socketed ctx.kernel last.kernel arguments.closeOnExec := by
  refine (?_ : Lands ctx.kernel _ (Create.execute arguments)) (.refl _) ran
  clear ran
  unfold Create.execute
  repeat' (try dsimp only) <;> first
    | with_reducible refine Lands.task (fun task => ?_)
    | with_reducible refine LandsFrom.seq (Reads.discard Reads.fileAllocError) (fun _ => ?_)
    | (with_reducible refine LandsFrom.install (fun c last v ran => ?_)
       try dsimp only at ran
       try split at ran
       obtain ⟨_, mid, set, ret⟩ := run_bind_ok ran
       cases ret
       cases set
       exact ⟨_, _, _, rfl⟩)
    | with_reducible refine Lands.seq (Reads.steadies (Reads.sockCreate _)) (fun _ => ?_)
    | with_reducible refine Lands.seq (Reads.steadies Reads.table) (fun _ => ?_)
    | with_reducible refine Lands.seq (Reads.steadies (Reads.limit _)) (fun _ => ?_)
    | with_reducible refine Lands.seq (Reads.steadies Reads.getState) (fun _ => ?_)
    | with_reducible refine Lands.seq (Reads.steadies (Reads.reservation ..)) (fun _ => ?_)
    | with_reducible apply Lands.ret
    | with_reducible apply Lands.branch
    | split

/-- The fields after PID 1's `socket` with `SOCK_CLOEXEC`. -/
theorem Fields.socketed {s : KernelState} {k u : KernelData} (fields : Fields s k)
    (current : k.current = some pid1) {flag : Bool} (cloexec : flag = true)
    (made : Socketed k u flag) : Fields s u := by
  subst cloexec
  rcases made with steady | ⟨mid, caller, fd, file, sockets, steady, found, rfl⟩
  · exact fields.handled steady.handled
  · have atMid := fields.handled steady.handled
    have selected : mid.current = some pid1 := steady.current.trans current
    have init : mid.task? pid1 = some caller := by
      simpa only [KernelData.currentTask?, selected, Option.bind_some] using found
    have allocated : Fields s ({ mid with sockets := sockets } : KernelData) :=
      atMid.handled (.of_quiet Quiet.same)
    exact Fields.installed allocated (k := { mid with sockets := sockets }) init fd file

end Installs

namespace Handlers
open Walk Installs

/-- `socket` (41), issued by PID 1 with `SOCK_CLOEXEC`. -/
theorem socket {s : KernelState} {raw answers cpu r} (gate : ChildGateCalls s) (fds : ChildFdTables s)
    (rseq : NoRseq s) (ready : Files.DeliveryReady s.external)
    (current : s.external.current = some pid1)
    (cloexec : (LinuxUser.Syscalls.Socket.Create.Arguments.decode raw).closeOnExec = true)
    (ran : Syscalls.execute s.external 41 raw answers cpu = .ok r) :
    Fields s r.kernel ∧ NoRestore r.outcome := by
  refine dispatch_fields (handler := Handler.returning fun raw =>
    LinuxUser.Syscalls.Socket.Create.execute (LinuxUser.Syscalls.Socket.Create.Arguments.decode raw))
    rfl (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := returning_run body
  have start : Fields s s.external := ⟨gate, fds, rseq, ready⟩
  exact ⟨Fields.socketed start current cloexec (socket_run _ inner), good⟩

end Handlers

end ProvableZdr.Gate.Proof
