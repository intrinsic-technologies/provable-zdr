import ProvableZdr.Gate.Proof.Machine.Extra.ReleaseTaskRows
import ProvableZdr.Gate.Proof.Machine.Extra.RetryRelease
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.Socket.Keeps.LowCommon
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecCwd
import ProvableZdr.Gate.Proof.Machine.Extra.StaleWait
import ProvableZdr.Gate.Proof.Machine.Extra.WaitInstall
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryBuffers
import ProvableZdr.Gate.Proof.Machine.ProcessSeek

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket

private abbrev SendState := Option Outcome × SocketTransfer × Nat

private def PacketState (file : OpenFileId) (s : SendState) : Prop :=
  s.2.1.file = file ∧ s.1 ≠ some .blocked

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

private theorem WaitInstalled.after_range {file : OpenFileId} {shape : Wait → Prop}
    (r : Std.Legacy.Range) (z : SendState) (f : Nat → SendState → SysM (ForInStep SendState))
    (cont : SendState → SysM Outcome) (start : PacketState file z)
    (each : ∀ i a, PacketState file a → Gives (Finished (PacketState file)) (f i a))
    (next : ∀ a, PacketState file a → WaitInstalled shape (cont a)) : WaitInstalled shape (forIn r z f >>= cont) := by
  intro c last ran
  obtain ⟨out,mid,first,tail⟩ := run_bind_ok ran
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at first
  exact next out (Gives.loop _ _ _ start each first) tail

/-- A pending VSOCK send on the specified open file. -/
abbrev SendFile (file : OpenFileId) (wait : Wait) :=
  ∃ it, wait = .socket (.vsock (.send it)) ∧ it.file = file

private theorem stopped_ne (completed : Nat) (er : Errno) : Stream.stopped completed er ≠ .blocked := by
  unfold Stream.stopped
  intro h; cases h

private theorem waitingSend {file : OpenFileId} (it : SocketTransfer) (same : it.file = file) :
    WaitInstalled (SendFile file)
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it (.send it)) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  have stopped (completed : Nat) (er : Errno) : WaitInstalled (SendFile file)
      (pure (Stream.stopped completed er)) := by
    intro c last ran
    exact (stopped_ne completed er (Prod.mk.inj (Except.ok.inj ran)).1).elim
  repeat' first
    | with_reducible apply stopped
    | with_reducible exact WaitInstalled.block _ ⟨it,rfl,same⟩
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | split

/-- A send may consume several packets before reblocking. Advancing its iterator
changes its buffers and byte counts while retaining the original open-file ID. -/
theorem send_retry_file (it : SocketTransfer) : WaitInstalled (SendFile it.file) (Vsock.send it) := by
  have broken (n flags) : BlockEntry.NeverBlocks (Stream.brokenPipe n flags) := (privconst% ProvableZdr.Gate.Proof.ReplyCatalogBlockEntry ProvableZdr.Gate.Proof.BlockEntry.brokenNever) n flags
  have nonblock {out : Outcome} (ok : out ≠ .blocked) : WaitInstalled (SendFile it.file) (pure out) := by
    intro c last ran
    cases ran
    exact (ok rfl).elim
  have brokenTail (n flags) :
      WaitInstalled (SendFile it.file) (Stream.brokenPipe n flags >>= fun o => pure o) := by
    intro c last ran
    obtain ⟨v,mid,first,tail⟩ := run_bind_ok ran
    cases tail
    exact (broken n flags first).elim
  have base (space : Nat) : PacketState it.file (none,it,space) := ⟨rfl,by intro h; cases h⟩
  unfold Vsock.send
  repeat' (try dsimp only) <;> first
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible apply WaitInstalled.impossible (broken ..)
    | with_reducible apply brokenTail
    | with_reducible refine WaitInstalled.after_range _ _ _ _ (base _) (fun i a valid => ?_) (fun a valid => ?_)
    | (apply Gives.ret; exact ⟨by exact valid.1,by decide⟩)
    | (apply Gives.ret; exact ⟨by exact valid.1,by intro eq; contradiction⟩)
    | (apply Gives.ret; exact ⟨by exact valid.1,fun eq => stopped_ne _ _ (Option.some.inj eq)⟩)
    | with_reducible refine Gives.bind (fun _ => ?_)
    | (apply waitingSend; exact valid.1)
    | (apply nonblock; intro eq; subst_vars; exact valid.2 (by simp_all))
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split

  all_goals first
    | exact nonblock (stopped_ne _ _)
    | (apply Gives.ret
       constructor
       · exact valid.1
       · intro eq
         first | cases eq | exact (stopped_ne _ _ (Option.some.inj eq)).elim)

/-- Both choices in the wait-operation table preserve the file when the send reblocks. -/
theorem send_resume_file (it : SocketTransfer) (intr : Bool) :
    WaitInstalled (SendFile it.file) (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' (try dsimp only) <;> first
    | with_reducible exact send_retry_file _
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.throws _)
    | (intro c last ran; exact (stopped_ne _ _ (Prod.mk.inj (Except.ok.inj ran)).1).elim)
    | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split

/-- If the receive retry reblocks, its saved wait contains the entire original iterator
after recording, selection restoration and release, even if its last descriptor was closed. -/
theorem retryTrace_receive_tables {g m : KernelData} {tid t e it new saved wait}
    (trace : Resume.RetryTrace g m tid t e (.socket (.vsock (.receive it))))
    (found : m.task? tid = some new) (blocked : new.phase = .blocked saved wait) :
    wait = .socket (.vsock (.receive it)) ∧ m.openFiles = g.openFiles := by
  obtain @⟨body,c,mid,out,committed,events,chosen,start,ran,recorded,released⟩ := trace
  have kernel : Contracts.Wire.ReceiveKernel it c.kernel mid.kernel out := by
    cases chosen with
    | interrupt eq => cases eq; exact vsock_receive_retry_kernel true ran
    | retry eq => cases eq; exact vsock_receive_retry_kernel false ran
    | signal eq => cases eq
  have rows := tasks_after_release released
  rw [KernelData.task?,rows] at found
  cases kernel with
  | returned same =>
    cases recorded with
    | returns caller cur val current hit =>
      have select := same.current.symm.trans current
      rw [start] at select
      cases Option.some.inj (show some tid = some caller from select)
      change ((_: KernelData).setTask tid (_ : Task)).task? tid = some new at found
      rw [task?_setTask,ite_eq_left rfl] at found
      cases found
      dsimp only [Resume.returnedTask] at blocked
      split at blocked <;> cases blocked
  | @blocked caller cur entry current hit pending written =>
    cases recorded
    rw [start] at current
    cases Option.some.inj (show some tid = some caller from current)
    let final := {mid.kernel with current := g.current}
    have before : final.task? tid = some new := found
    have eq : wait = .socket (.vsock (.receive it)) := by
      dsimp only at found
      rw [written] at found
      change ((_: KernelData).setTask tid _).task? tid = some new at found
      rw [task?_setTask,ite_eq_left rfl] at found
      cases found
      exact (Task.Phase.blocked.inj blocked).2.symm
    have sameRef : (Wait.socket (.vsock (.receive it))).references.head? = wait.references.head? := eq ▸ rfl
    have rel := release_of_reblocked (k := final) (old := .socket (.vsock (.receive it))) (by trivial)
      before blocked sameRef released
    refine ⟨eq,rel.1 ▸ ?_⟩
    change mid.kernel.openFiles = _
    rw [written,start]
    rfl

/-- The reblocked receive wait retains its entire original iterator. -/
theorem retryTrace_receive_file {g m : KernelData} {tid t e it new saved wait}
    (trace : Resume.RetryTrace g m tid t e (.socket (.vsock (.receive it))))
    (found : m.task? tid = some new) (blocked : new.phase = .blocked saved wait) :
    wait = .socket (.vsock (.receive it)) := (retryTrace_receive_tables trace found blocked).1

end ProvableZdr.Gate.Proof.Extra.KernelStop
