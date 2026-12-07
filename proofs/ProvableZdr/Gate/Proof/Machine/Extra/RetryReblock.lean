import ProvableZdr.Gate.Proof.Machine.Extra.RetryCutStep
import ProvableZdr.Gate.Proof.Machine.Extra.WaitInstall
import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.CopyRanges
import ProvableZdr.Gate.Proof.Machine.ChildTransfers
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWrite
import ProvableZdr.Gate.Proof.Machine.Extra.TransferSocketSource
import ProvableZdr.Gate.Contracts.Wire.ReceiveResult
import ProvableZdr.Gate.Proof.Machine.Extra.GatherStop
import ProvableZdr.Gate.Proof.Machine.Extra.ScalarPipeWait

/-! The wait a retried transfer installs again (`Reblocked`, the input of `transfer_retry_of`).

A retry body that blocks has not changed an address space: a read blocks before it copies, and a
write only reads the caller's memory. So the copy ranges of the saved wait carry over from the
source state through stack growth (`copyRanges_after_growth`) and the body (`copyRanges_of_space`).
-/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt

/-- Every successful run keeps the address spaces. -/
def SpacesKept {α : Type} (op : SysM α) : Prop :=
  ∀ {c last : Context} {v : α}, op.run c = .ok (v, last) → last.kernel.spaces = c.kernel.spaces

/-- A run that blocks has kept the address spaces. -/
def BlockedSpaces (op : SysM Outcome) : Prop :=
  ∀ {c last : Context}, op.run c = .ok (.blocked, last) → last.kernel.spaces = c.kernel.spaces

namespace SpacesKept

theorem reads {α : Type} {op : SysM α} (r : Walk.Reads op) : SpacesKept op := fun ran => by rw [r ran]

theorem ret {α : Type} (x : α) : SpacesKept (pure x : SysM α) := by rintro _ _ _ ⟨⟩; rfl

theorem stop {α : Type} (e : Stop) : SpacesKept (throw e : SysM α) := by rintro _ _ _ ⟨⟩

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : SpacesKept a)
    (rest : ∀ x, SpacesKept (f x)) : SpacesKept (a >>= f) := by
  intro c last v ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact (rest x right).trans (first left)

theorem branch (c : Prop) [Decidable c] {α : Type} (yes no : SysM α) (l : SpacesKept yes)
    (r : SpacesKept no) : SpacesKept (if c then yes else no) := by split <;> assumption

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, SpacesKept (f x a)) : SpacesKept (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x z)
    rintro (_ | _) <;> first | exact ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, SpacesKept (f i a)) : SpacesKept (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact loop _ z f each

theorem block (w : Wait) : SpacesKept (Syscalls.block w) := by
  intro c last v ran
  obtain ⟨_, tid, t, e, _, _, _, eq⟩ := block_run_frame ran
  rw [eq]; rfl

end SpacesKept

namespace BlockedSpaces

theorem keeps {op : SysM Outcome} (k : SpacesKept op) : BlockedSpaces op := fun ran => k ran

theorem never {op : SysM Outcome} (no : BlockEntry.NeverBlocks op) : BlockedSpaces op :=
  fun ran => (no ran).elim

theorem bind {α : Type} {a : SysM α} {f : α → SysM Outcome} (first : SpacesKept a)
    (rest : ∀ x, BlockedSpaces (f x)) : BlockedSpaces (a >>= f) := by
  intro c last ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact (rest x right).trans (first left)

theorem branch (c : Prop) [Decidable c] (yes no : SysM Outcome) (l : BlockedSpaces yes)
    (r : BlockedSpaces no) : BlockedSpaces (if c then yes else no) := by split <;> assumption

end BlockedSpaces

/-- A wait installed by `op >>= pure` is one installed by `op`. -/
theorem WaitInstalled.tail {shape : Wait → Prop} {op : SysM Outcome} (one : WaitInstalled shape op) :
    WaitInstalled shape (op >>= fun v => pure v) := by
  intro c last ran
  obtain ⟨_, _, left, right⟩ := run_bind_ok ran
  cases right
  exact one left

/-! ## The pipe bodies -/

private theorem getPipe_reads (file : OpenFileId) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

private theorem pipeOf_reads (id : PipeId) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

/-- One step of a walk that shows a blocking run keeps the address spaces. -/
local macro "spaces_step" : tactic => `(tactic| (try dsimp only) <;> first
  | (apply BlockedSpaces.never; solve | repeat' nonblocking_step)
  | with_reducible exact BlockedSpaces.keeps (SpacesKept.block _)
  | with_reducible exact BlockedSpaces.keeps (SpacesKept.ret _)
  | with_reducible refine BlockedSpaces.bind (SpacesKept.reads (getPipe_reads _)) (fun _ => ?_)
  | with_reducible refine BlockedSpaces.bind (SpacesKept.reads (pipeOf_reads _)) (fun _ => ?_)
  | with_reducible refine BlockedSpaces.bind (SpacesKept.reads Walk.Reads.getState) (fun _ => ?_)
  | with_reducible refine BlockedSpaces.bind (SpacesKept.block _) (fun _ => ?_)
  | with_reducible refine BlockedSpaces.bind (SpacesKept.stop _) (fun _ => ?_)
  | with_reducible apply BlockedSpaces.branch
  | split)

/-- A pipe read retry blocks before it copies. -/
theorem resumeRead_spaces (file : OpenFileId) (bs : List UserBuffer) (n : Nat) :
    BlockedSpaces (Pipe.resumeRead file bs n) := by
  unfold Pipe.resumeRead
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' spaces_step

/-- A scalar pipe read retry blocks on its own wait. -/
theorem resumeRead_installs (file : OpenFileId) (b : BitVec 64) (n : Nat) :
    WaitInstalled (fun w => w = .pipeRead file b n) (Pipe.resumeRead file [⟨b.toNat, n⟩] n) := by
  unfold Pipe.resumeRead
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' (try dsimp only) <;> first
    | (apply WaitInstalled.impossible; solve | repeat' nonblocking_step)
    | (apply WaitInstalled.tail; apply WaitInstalled.block; simp)
    | (apply WaitInstalled.block; simp)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | split

theorem interruptRead_never (file : OpenFileId) : BlockEntry.NeverBlocks (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  repeat' nonblocking_step

/-! ## A retry that blocks on its own wait -/

/-- A retry whose body, when it blocks, has kept the address spaces and parks on the wait it
retried: the saved wait's facts carry over from the source state. -/
theorem reblocked_same {h s tid task entry wait} (stop : KernelStop h s)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (notConnect : ∀ f, wait ≠ .socket (.vsock (.connect f)))
    (same : ∀ {g : KernelData} {body : SysM Outcome} {c mid : Context} {t : Task} {w' : Wait},
      KernelFrame.Grows s.external g → Resume.ChosenBody tid task entry wait body →
      c.kernel = Resume.started g tid task entry → body.run c = .ok (.blocked, mid) →
      mid.kernel.current = some tid → mid.kernel.task? tid = some t → t.phase = .blocked entry w' →
      w' = wait ∧ mid.kernel.spaces = c.kernel.spaces) :
    Reblocked s tid task entry wait := by
  intro g body c mid t w' grows grown pick start ran post on row ph
  obtain ⟨rfl, spaces⟩ := same grows pick start ran on row ph
  refine ⟨rfl, ?_, notConnect, fun scope => ?_⟩
  · intro sw eq
    subst eq
    have atS : s.external.sockets.socketWaitValid s.external.openFiles s.external.nextPidIdentity sw = true := by
      have valid := List.all_eq_true.mp stop.sockets.1 (tid, task)
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
      simpa [Task.heldWait, blocked] using valid
    have frame := CopyGrowth.kernel_after_growth grows
    have atG : g.sockets.socketWaitValid g.openFiles g.nextPidIdentity sw = true := by
      rw [frame]; exact atS
    exact post.socks.waits sw atG
  · obtain ⟨args, _, child, parent⟩ := stop.blocked tid task entry w' found blocked scope
    obtain ⟨new, got, _, space, _⟩ := post.self
    cases Option.some.inj (got.symm.trans row)
    refine ⟨?_, child, parent⟩
    have atG := CopyGrowth.waitArgs_after_growth grows args
    refine waitArgs_of_space (s := {s with external := g}) (u := {s with external := mid.kernel}) ?_ post.fs atG
    show mid.kernel.space? t.space = g.space? task.space
    rw [space]
    unfold KernelData.space?
    rw [spaces, start]
    rfl

/-- PID 1's or a child's scalar pipe read: the retry blocks only on the same empty pipe. -/
theorem reblocked_pipe_read {h s tid task entry file b n} (stop : KernelStop h s)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry (.pipeRead file b n)) :
    Reblocked s tid task entry (.pipeRead file b n) := by
  apply reblocked_same stop found blocked (fun f eq => nomatch eq)
  intro g body c mid t w' grows pick start ran on row ph
  cases pick with
  | interrupt chosen =>
    cases Option.some.inj chosen
    exact (interruptRead_never file ran).elim
  | retry chosen =>
    cases chosen
    obtain ⟨tid', t', e', w, cur, got, phase, rfl⟩ := resumeRead_installs file b n ran
    cases Option.some.inj (cur.symm.trans on)
    cases Option.some.inj (got.symm.trans row)
    cases phase.symm.trans ph
    exact ⟨rfl, resumeRead_spaces file _ n ran⟩
  | signal chosen => cases chosen

/-- A retried VSOCK receive blocks only on an empty queue, before it copies, with its iterator. -/
theorem reblocked_receive {h s tid task entry it} (stop : KernelStop h s)
    (found : s.external.task? tid = some task)
    (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it)))) :
    Reblocked s tid task entry (.socket (.vsock (.receive it))) := by
  apply reblocked_same stop found blocked (fun f eq => nomatch eq)
  intro g body c mid t w' grows pick start ran on row ph
  obtain ⟨_, opened, id, sock, peer, q, file, target, socket, proto, _⟩ :=
    transfer_socket_source stop false found blocked
  have frame := CopyGrowth.kernel_after_growth grows
  have connected : Contracts.Wire.Connected c it id sock peer q := by
    refine ⟨⟨opened, ?_, target⟩, ?_, proto⟩
    · rw [start]
      show g.openFiles.openFiles.get? it.file = some opened
      rw [frame]; exact file
    · rw [start]
      show g.socket? id = some sock
      rw [frame]; exact socket
  have chosen : ∃ intr, body = Socket.Vsock.resumeTransfer it false intr := by
    cases pick with
    | interrupt chosen => exact ⟨true, (Option.some.inj chosen).symm⟩
    | retry chosen => cases chosen; exact ⟨false, rfl⟩
    | signal chosen => cases chosen
  obtain ⟨intr, rfl⟩ := chosen
  have kernel := (Contracts.Wire.resume_receive_kernel_checked connected intr ran).2
  cases kernel with
  | @blocked tid' t0 en selected was old written =>
    have cur : c.kernel.current = some tid := by rw [start]; rfl
    cases Option.some.inj (selected.symm.trans cur)
    rw [written] at row
    simp only [task?_setTask, ite_true, Option.some.injEq] at row
    subst row
    cases ph
    exact ⟨rfl, by rw [written]; rfl⟩

/-! ## A retry that blocks on an advanced wait -/

/-- The copy ranges of a wait at the grown kernel hold after a body that kept the spaces. -/
theorem waitArgs_after_body {s : KernelState} {g : KernelData} {tid task entry} {c mid : Context} {t : Task}
    {w' : Wait} (start : c.kernel = Resume.started g tid task entry)
    (spaces : mid.kernel.spaces = c.kernel.spaces)
    (post : Sub.IoRetry.BodyPost g tid task entry .blocked mid.kernel)
    (row : mid.kernel.task? tid = some t)
    (args : waitArgs {s with external := g} tid task entry w') :
    waitArgs {s with external := mid.kernel} tid t entry w' := by
  obtain ⟨new, got, _, space, _⟩ := post.self
  cases Option.some.inj (got.symm.trans row)
  refine waitArgs_of_space (s := {s with external := g}) (u := {s with external := mid.kernel}) ?_ post.fs args
  show mid.kernel.space? t.space = g.space? task.space
  rw [space]
  unfold KernelData.space?
  rw [spaces, start]
  rfl

section Send
open LinuxUser.Syscalls.Socket

private abbrev SendState := Option Outcome × SocketTransfer × Nat

/-- The wait of a send that blocks again: an unfinished iterator with `good`. -/
def SendNext (good : SocketTransfer → Prop) (w : Wait) : Prop :=
  ∃ next, w = .socket (.vsock (.send next)) ∧ good next ∧ next.remaining ≠ 0

private def PacketState (good : SocketTransfer → Prop) (s : SendState) : Prop :=
  good s.2.1 ∧ s.1 ≠ some .blocked

private def Gives {α : Type} (P : α → Prop) (op : SysM α) : Prop :=
  ∀ {ctx last : Context} {x}, op.run ctx = .ok (x,last) → P x

private theorem Gives.ret {α : Type} {P : α → Prop} (x : α) (h : P x) : Gives P (pure x) := by
  rintro _ _ _ ⟨⟩; exact h

private theorem Gives.bind {α β : Type} {P : β → Prop} {a : SysM α} {f : α → SysM β}
    (each : ∀ x, Gives P (f x)) : Gives P (a >>= f) := by
  intro c last v ran
  obtain ⟨x,_,_,tail⟩ := run_bind_ok ran
  exact each x tail

private def Finished {β : Type} (P : β → Prop) : ForInStep β → Prop
  | .done x | .yield x => P x

private theorem Gives.loop {α β : Type} {P : β → Prop} (xs : List α) (z : β)
    (f : α → β → SysM (ForInStep β)) (start : P z)
    (each : ∀ x a, P a → Gives (Finished P) (f x a)) : Gives P (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Gives.ret _ start
  | cons x xs ih =>
    intro c last v ran
    rw [List.forIn_cons] at ran
    obtain ⟨result,mid,body,tail⟩ := run_bind_ok ran
    have valid := each x z start body
    cases result with
    | done v => cases tail; exact valid
    | yield v => exact ih v valid tail

private theorem WaitInstalled.after_range {good : SocketTransfer → Prop} {shape : Wait → Prop}
    (r : Std.Legacy.Range) (z : SendState) (f : Nat → SendState → SysM (ForInStep SendState))
    (cont : SendState → SysM Outcome) (start : PacketState good z)
    (each : ∀ i a, PacketState good a → Gives (Finished (PacketState good)) (f i a))
    (next : ∀ a, PacketState good a → WaitInstalled shape (cont a)) : WaitInstalled shape (forIn r z f >>= cont) := by
  intro c last ran
  obtain ⟨out,mid,first,tail⟩ := run_bind_ok ran
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at first
  exact next out (Gives.loop _ _ _ start each first) tail

private theorem stopped_ne (n : Nat) (er : Errno) : Stream.stopped n er ≠ .blocked := by
  unfold Stream.stopped
  intro h
  cases h

private theorem waitingSend {good : SocketTransfer → Prop} (it : SocketTransfer) (ok : good it)
    (pos : it.remaining ≠ 0) :
    WaitInstalled (SendNext good)
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it (.send it)) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  have stopped (er : Errno) : WaitInstalled (SendNext good)
      (pure (Stream.stopped it.completed er)) := by
    intro c last ran
    exact (stopped_ne it.completed er (Prod.mk.inj (Except.ok.inj ran)).1).elim
  repeat' first
    | with_reducible apply stopped
    | exact WaitInstalled.block (shape := SendNext good) _ ⟨it,rfl,ok,pos⟩
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | split

private theorem sendTail {good : SocketTransfer → Prop} (x : SocketTransfer) (ok : good x) :
    WaitInstalled (SendNext good)
      (if (x.remaining == 0) = true then pure (.returns (BitVec.ofNat 64 x.completed))
        else (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) x (.send x)) := by
  apply WaitInstalled.ite
  · intro _; exact WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
  · intro pos; exact waitingSend x ok (by simpa using pos)

/-- A send that consumes packets and blocks again parks on an iterator reached by `advance`. -/
theorem send_retry_next (good : SocketTransfer → Prop)
    (step : ∀ x n, good x → n ≤ x.remaining → good (x.advance n))
    (it : SocketTransfer) (start : good it) : WaitInstalled (SendNext good) (Vsock.send it) := by
  have broken (n flags) : BlockEntry.NeverBlocks (Stream.brokenPipe n flags) :=
    (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry ProvableZdr.Gate.Proof.BlockEntry.brokenNever) n flags
  have nonblock {out : Outcome} (ok : out ≠ .blocked) : WaitInstalled (SendNext good) (pure out) := by
    intro c last ran
    cases ran
    exact (ok rfl).elim
  have brokenTail (n flags) :
      WaitInstalled (SendNext good) (Stream.brokenPipe n flags >>= fun o => pure o) := by
    intro c last ran
    obtain ⟨v,mid,first,tail⟩ := run_bind_ok ran
    cases tail
    exact (broken n flags first).elim
  have base (space : Nat) : PacketState good (none,it,space) := ⟨start,by intro h; cases h⟩
  unfold Vsock.send
  repeat' (try dsimp only) <;> first
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible apply WaitInstalled.impossible (broken ..)
    | with_reducible apply brokenTail
    | with_reducible refine WaitInstalled.after_range _ _ _ _ (base _) (fun i a valid => ?_) (fun a valid => ?_)
    | (apply Gives.ret; exact ⟨by exact valid.1,by decide⟩)
    | (apply Gives.ret; exact ⟨by exact valid.1,by intro eq; contradiction⟩)
    | (apply Gives.ret
       exact ⟨step _ _ valid.1 (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)),
         by first | decide | (intro eq; contradiction) | (intro eq; cases eq)⟩)
    | with_reducible refine Gives.bind (fun _ => ?_)
    | (apply sendTail; exact valid.1)
    | (apply nonblock; intro eq; subst_vars; exact valid.2 (by simp_all))
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split
  all_goals first
    | exact nonblock (stopped_ne _ _)
    | (apply Gives.ret
       constructor
       · first
           | exact valid.1
           | exact step _ _ valid.1 (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
       · intro eq
         first | cases eq | exact (stopped_ne _ _ (Option.some.inj eq)).elim)

/-- Either choice of the wait-operation table parks a send on an iterator reached by `advance`. -/
theorem send_resume_next (good : SocketTransfer → Prop)
    (step : ∀ x n, good x → n ≤ x.remaining → good (x.advance n))
    (it : SocketTransfer) (start : good it) (intr : Bool) :
    WaitInstalled (SendNext good) (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' (try dsimp only) <;> first
    | with_reducible exact send_retry_next good step _ start
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.throws _)
    | (intro c last ran; exact (stopped_ne _ _ (Prod.mk.inj (Except.ok.inj ran)).1).elim)
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split

private theorem held_reads (file : OpenFileId) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))))
  unfold heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

private theorem peek_reads (n : Nat) : Walk.Reads (peekAnswers n) := by
  unfold peekAnswers; repeat' reads_step

private theorem discard_reads {α : Type} {op : SysM α} (r : Walk.Reads op) : Walk.Reads (discard op) := by
  intro c last v ran
  obtain ⟨x, mid, first, rest⟩ := run_bind_ok (show (op >>= fun _ => pure PUnit.unit).run c = _ from ran)
  cases rest
  exact r first

private theorem gather_reads (bs : List UserBuffer) (n : Nat) : Walk.Reads (Message.gather bs n) := by
  unfold Message.gather
  repeat' first
    | with_reducible exact Quiet.Handlers.reads_readBuffers _ _ _
    | with_reducible exact Walk.Reads.succeeds _
    | with_reducible exact peek_reads _
    | with_reducible exact discard_reads Walk.Reads.answer
    | with_reducible exact discard_reads (Quiet.Handlers.reads_readBuffers _ _ _)
    | reads_step

private theorem emit_kept (id : SocketId) (out : LinuxUser.Socket.NetworkOutput) :
    SpacesKept (Socket.Network.emit id out) := by
  rintro _ _ _ ⟨⟩; rfl

private theorem setState_kept (id : SocketId) (st : LinuxUser.Socket.VsockState) : SpacesKept
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
  rintro _ _ _ ⟨⟩; rfl

private theorem neverTail {op : SysM Outcome} (no : BlockEntry.NeverBlocks op) :
    BlockEntry.NeverBlocks (op >>= fun v => pure v) := by
  intro c last ran
  obtain ⟨_, _, left, right⟩ := run_bind_ok ran
  cases right
  exact no left

private theorem brokenNever (n : Nat) (flags : BitVec 32) : BlockEntry.NeverBlocks (Stream.brokenPipe n flags) :=
  (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry ProvableZdr.Gate.Proof.BlockEntry.brokenNever) n flags

/-- One step of a walk that shows a run keeps the address spaces. -/
local macro "kept_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact SpacesKept.reads Walk.Reads.getState
  | with_reducible exact SpacesKept.reads Walk.Reads.task
  | with_reducible exact SpacesKept.reads Walk.Reads.answer
  | with_reducible exact SpacesKept.reads (Walk.Reads.errors _)
  | with_reducible exact SpacesKept.reads (Walk.Reads.succeeds _)
  | with_reducible exact SpacesKept.reads (gather_reads _ _)
  | with_reducible exact emit_kept _ _
  | with_reducible exact setState_kept _ _
  | with_reducible apply SpacesKept.ret
  | with_reducible apply SpacesKept.stop
  | with_reducible apply SpacesKept.branch
  | with_reducible refine SpacesKept.bind ?_ (fun _ => ?_)
  | split)

local macro "send_spaces_step" : tactic => `(tactic| (try dsimp only) <;> first
  | (apply BlockedSpaces.never
     solve | repeat' first
       | with_reducible exact neverTail (brokenNever _ _)
       | with_reducible exact brokenNever _ _
       | nonblocking_step)
  | with_reducible exact BlockedSpaces.keeps (SpacesKept.block _)
  | with_reducible exact BlockedSpaces.keeps (SpacesKept.ret _)
  | with_reducible refine BlockedSpaces.bind (SpacesKept.reads (held_reads _)) (fun _ => ?_)
  | with_reducible refine BlockedSpaces.bind (SpacesKept.reads Walk.Reads.task) (fun _ => ?_)
  | with_reducible refine BlockedSpaces.bind (SpacesKept.range _ _ _ (fun _ _ => ?_)) (fun _ => ?_)
  | with_reducible refine BlockedSpaces.bind (SpacesKept.stop _) (fun _ => ?_)
  | with_reducible apply BlockedSpaces.branch
  | kept_step)

private theorem waitFor_spaces (it : SocketTransfer) (wait : VsockWait) : BlockedSpaces
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it wait) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' send_spaces_step

/-- A send only reads the caller's memory. -/
theorem send_spaces (it : SocketTransfer) : BlockedSpaces (Vsock.send it) := by
  unfold Vsock.send
  repeat' first
    | with_reducible exact waitFor_spaces _ _
    | send_spaces_step

theorem resumeSend_spaces (it : SocketTransfer) (intr : Bool) :
    BlockedSpaces (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first
    | with_reducible exact send_spaces _
    | send_spaces_step

end Send

/-- An iterator reached from `it` by consumed packets: only the buffers and the counts differ, the
buffers are user ranges that hold the remaining bytes, and the copy ranges hold. -/
def SendKept (k : KernelData) (task : Task) (it x : SocketTransfer) : Prop :=
  (∃ bs r d, x = {it with buffers := bs, remaining := r, completed := d}) ∧
  x.remaining = (x.buffers.map (·.length)).sum ∧
  (∀ b ∈ x.buffers, AddressSpace.isUserRange b.address b.length = true) ∧
  copyRanges k task .read x.buffers x.completed x.remaining

theorem advance_user_ranges (bs : List UserBuffer) (n : Nat)
    (all : ∀ b ∈ bs, AddressSpace.isUserRange b.address b.length = true) :
    ∀ b ∈ Files.advanceBuffers bs n, AddressSpace.isUserRange b.address b.length = true := by
  induction bs generalizing n with
  | nil => intro b mem; simp [Files.advanceBuffers] at mem
  | cons b bs ih =>
    simp only [Files.advanceBuffers]
    split
    · intro q member
      rcases List.mem_cons.mp member with rfl | later
      · have hb := all b (by simp)
        simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
        omega
      · exact all q (List.mem_cons_of_mem _ later)
    · exact ih _ (fun q mem => all q (List.mem_cons_of_mem _ mem))

theorem SendKept.advance {k : KernelData} {task : Task} {it x : SocketTransfer} (ok : SendKept k task it x)
    (n : Nat) (le : n ≤ x.remaining) : SendKept k task it (x.advance n) := by
  obtain ⟨⟨bs, r, d, rfl⟩, total, ranges, copy⟩ := ok
  refine ⟨⟨_, _, _, rfl⟩, ?_, advance_user_ranges _ n ranges, advance_copy_ranges copy n le⟩
  show r - n = Procs.Retry.Write.length (Files.advanceBuffers bs n)
  rw [Procs.Retry.Write.advance_length]
  exact congrArg (· - n) total

set_option maxHeartbeats 800000 in
/-- PID 1's retried VSOCK send: it blocks again only on an iterator advanced past the bytes it
sent, whose buffers are suffixes of the saved ones. -/
theorem reblocked_send {h s task entry it} (stop : KernelStop h s)
    (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.socket (.vsock (.send it)))) :
    Reblocked s pid1 task entry (.socket (.vsock (.send it))) := by
  intro g body c mid t w' grows grown pick start ran post on row ph
  obtain ⟨args, _, _, parent⟩ := stop.blocked pid1 task entry _ found blocked (.inl rfl)
  have atG : copyRanges g task .read it.buffers it.completed it.remaining :=
    CopyGrowth.waitArgs_after_growth grows args
  have atS : s.external.sockets.socketWaitValid s.external.openFiles s.external.nextPidIdentity
      (.vsock (.send it)) = true := by
    have valid := List.all_eq_true.mp stop.sockets.1 (pid1, task)
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
    simpa [Task.heldWait, blocked] using valid
  have frame := CopyGrowth.kernel_after_growth grows
  have atMid := post.socks.waits (.vsock (.send it))
    (show g.sockets.socketWaitValid g.openFiles g.nextPidIdentity (.vsock (.send it)) = true by
      rw [frame]; exact atS)
  have first : SendKept g task it it := by
    simp only [SocketTable.socketWaitValid, SocketTransfer.valid, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at atS
    exact ⟨⟨_, _, _, rfl⟩, atS.1.1.1.1, atS.1.1.1.2, atG⟩
  have chosen : ∃ intr, body = Socket.Vsock.resumeTransfer it true intr := by
    cases pick with
    | interrupt chosen => exact ⟨true, (Option.some.inj chosen).symm⟩
    | retry chosen => cases chosen; exact ⟨false, rfl⟩
    | signal chosen => cases chosen
  obtain ⟨intr, rfl⟩ := chosen
  obtain ⟨tid', t', e', w, cur, got, phase, next, rfl, ok, pos⟩ :=
    send_resume_next (SendKept g task it) (fun x n ok le => ok.advance n le) it first intr ran
  cases Option.some.inj (cur.symm.trans on)
  cases Option.some.inj (got.symm.trans row)
  cases phase.symm.trans ph
  have spaces := resumeSend_spaces it intr ran
  obtain ⟨⟨bs, r, d, rfl⟩, total, ranges, copy⟩ := ok
  refine ⟨rfl, ?_, (fun f eq => by cases eq),
    fun _ => ⟨?_, fun child => (child rfl).elim, fun _ => parent rfl⟩⟩
  · intro sw eq
    cases eq
    simp only [SocketTable.socketWaitValid, SocketTransfer.valid, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, decide_eq_true_eq] at atMid ⊢
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, fl⟩, sock⟩ := atMid
    exact ⟨⟨⟨⟨total, ranges⟩, Nat.pos_of_ne_zero pos⟩, fl⟩, sock⟩
  · exact waitArgs_after_body start spaces post row copy

end ProvableZdr.Gate.Proof.Extra.KernelStop
