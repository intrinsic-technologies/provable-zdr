import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Quiet
import ProvableZdr.Gate.Contracts.Reply.ReadEvents
import ProvableZdr.Gate.Proof.Machine.ChildIoctl

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

namespace Nsm

private theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps (f x a)) : Keeps (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x z)
    rintro (v|v)
    · exact ret _
    · exact ih _

private theorem ended (addr bytes n full) : Keeps (writeUserBytesEnd addr bytes n full) :=
  fun ran => store (Quiet.Retry.writeEndEdits ran)

private theorem discarded {α : Type} {op : SysM α} (h : Keeps op) : Keeps (discard op) := by
  rw [show Functor.discard op = (op >>= fun _ => pure ()) from rfl]
  exact bind h (fun _ => ret _)

local macro "read_log_step" : tactic => `(tactic| first
  | with_reducible apply ret
  | with_reducible apply fail
  | with_reducible apply getCtx
  | with_reducible apply answer
  | (with_reducible apply modify; intro; rfl)
  | (with_reducible apply bind <;> try intro)
  | (dsimp only)
  | split)

private theorem readCountKeeps : Keeps readCount := by
  unfold readCount
  repeat' read_log_step

theorem scatter (buffers bytes copied) : Keeps (scatterWithCount buffers bytes copied) := by
  unfold scatterWithCount
  repeat' first
    | with_reducible apply ended
    | with_reducible refine loop _ _ _ (fun _ _ => ?_)
    | read_log_step

local macro "pipe_def " name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe name.getId.eraseMacroScopes)))

local macro "pipe_step" : tactic => `(tactic| first
  | with_reducible apply discarded
  | with_reducible apply scatter
  | with_reducible apply readCountKeeps
  | unfold Pipe.ReadChoice.ofCount
  | with_reducible apply blocking
  | pipe_def LinuxUser.Syscalls.Pipe.getPipe
  | pipe_def LinuxUser.Syscalls.Pipe.pipeOf
  | pipe_def LinuxUser.Syscalls.Pipe.setPipe
  | pipe_def LinuxUser.Syscalls.Pipe.notifyReaders
  | pipe_def LinuxUser.Syscalls.Pipe.notifyWriters
  | read_log_step)

theorem pipePass (file opened id buffers n first) : Keeps
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers n first) := by
  pipe_def LinuxUser.Syscalls.Pipe.readPass
  repeat' pipe_step
  all_goals apply Nsm.modify; intro k; rfl

theorem pipeRead (file opened id buffer count) : Keeps (Pipe.read file opened id buffer count) := by
  unfold Pipe.read
  pipe_def LinuxUser.Syscalls.Pipe.readIterator
  repeat' first | with_reducible apply pipePass | pipe_step

theorem pipeResume (file buffers count) : Keeps (Pipe.resumeRead file buffers count) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply pipePass | pipe_step

/-- The file selected by this descriptor, when present, is a pipe end. -/
def PipeFd (fd : Nat) (k : KernelData) : Prop :=
  ∀ table entry opened, k.currentFileTable? = some table → table.descriptors.get? fd = some entry →
    k.openFiles.openFiles.get? entry.openFileId = some opened → ∃ p, opened.target = .pipe p

theorem readBody {ctx last : Context} {v} (args : Read.Arguments) (pipe : PipeFd args.descriptor.toNat ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (v,last)) : last.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests := by
  unfold Read.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table,c1,tableRun,tail⟩ := Contracts.Attempt.run_bind_ok tail
  obtain ⟨rfl,found⟩ := Transfers.run_getFileTable tableRun
  obtain ⟨space,c2,spaceRun,tail⟩ := Contracts.Attempt.run_bind_ok tail
  obtain ⟨d,c3,fdRun,tail⟩ := Contracts.Attempt.run_bind_ok tail
  have kernel := (Walk.Reads.descriptor _ _ _ fdRun).trans (Walk.Reads.space spaceRun)
  cases d with
  | none => cases tail; exact congrArg (fun k : KernelData => k.drivers.nsmRequests) kernel
  | some d =>
    dsimp only at tail
    have fd := Transfers.run_descriptorContext fdRun
    obtain ⟨p,target⟩ := pipe table d.entry d.openFile found (fd ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice,mid,checked,tail⟩ := Contracts.Attempt.run_bind_ok tail
    have prior := congrArg (fun k : KernelData => k.drivers.nsmRequests) ((Transfers.checkedRead _ _ _ _ checked).trans kernel)
    cases choice with
    | error err => cases tail; exact prior
    | ok access =>
      change (FileOperations.read d space args.buffer args.count access).run mid = .ok (v,last) at tail
      unfold FileOperations.read at tail
      split at tail <;> first
        | (rename_i alternative; rw [target] at alternative; contradiction)
        | exact (pipeRead _ _ _ _ _ tail).trans prior
        | contradiction

end Nsm

theorem read_reply_events {h s w u es args answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (p : KernelData.PendingSyscall s.external pid1)
    (raw : Syscalls.execute s.external 0 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have targets := KernelFrame.callerTargets mi p
  have ready := Files.DeliveryReady.of_process inv.endpoint.pid1Process mi.defaultActions
  obtain ⟨handled, nonRestore, nonExec⟩ := Handlers.read ready mi.sockets targets raw
  rw [Contracts.Reply.complete_pid1_events (handled.ready ready) nonRestore nonExec done_]
  have which : catalog.lookup 0 = some (fun raw => growingStacks (Read.execute (.decode raw))) := rfl
  obtain ⟨last,run,events⟩ := Cleanup.OpenEvents.dispatch_outcome_events which raw
  rw [events]
  let start : Context := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩
  have general {ctx final : Context} {out} (prior : OnlyVsockSockets ctx.kernel ∧ Transfers.CallerTargets ctx.kernel)
      (ran : (growingStacks (Read.execute (.decode args))).run ctx = .ok (out,final)) : final.events = ctx.events := by
    unfold growingStacks at ran
    dsimp only [StateT.run] at ran
    generalize hf : ctx.answers.length + 1 = fuel at ran
    generalize hk : ctx.kernel = k at ran prior
    generalize ha : ctx.answers = ans at ran
    clear hf hk ha
    induction fuel generalizing k ans with
    | zero => contradiction
    | succ fuel ih =>
      conv at ran => lhs; whnf
      split at ran
      · dsimp only at ran
        split at ran
        · apply ih _ _ _ ran
          exact ⟨by unfold StackGrowth.grow; split <;> exact prior.1, prior.2.grow _ _ _ _ _⟩
        · contradiction
      · rename_i value mid ok
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
        exact (privconst% ProvableZdr.Gate.Contracts.Reply.ReadEvents ProvableZdr.Gate.Contracts.Reply.readBodyEvents)
          (last := mid) (ctx := ⟨k,ans,ctx.events,some [],ctx.cpu⟩) _ prior.1 prior.2 ok
      · contradiction
  exact general (ctx := start) ⟨mi.sockets, targets⟩ run

theorem quiet_read_reply (answers : List Answer) : QuietAt 0 (.reply answers) := by
  intro h s w u es c inv mi step seen who nr pipe
  obtain ⟨ref,pending,number,args,_⟩ := Contracts.Attempt.call_reply rfl seen
  have present : s.external.task? c.tid = some ref.task := (Contracts.Attempt.ref_task ref).1
  have selected : s.external.current = some c.tid := ref.selected
  have atTable : s.external.currentTask? = some ref.task := by simp [KernelData.currentTask?, selected, present]
  have pipes : Nsm.PipeFd (c.args.arg1.setWidth 32).toNat s.external := by
    intro table entry f tab slot opened
    apply pipe (by decide) f
    have tabAt : s.external.fileTable? ref.task.fileTable = some table := by
      simpa [KernelData.currentFileTable?, atTable] using tab
    simp only [Edge.callFile, descriptorFile?, Option.bind_eq_bind, present, tabAt, slot, opened, Option.bind_some]
  obtain ⟨r,raw,done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr] at raw
  have events := read_reply_events inv mi (who ▸ ref) raw done_
  refine ⟨by simp [events], reply_log mi step seen who ?_⟩
  intro res dispatch
  rw [nr] at dispatch
  have route : catalog.lookup 0 = some (fun raw => growingStacks (Read.execute (.decode raw))) := rfl
  apply Nsm.outcome_at route _ dispatch
  intro v last ran
  apply KernelFrame.stack_retries (Q := fun _ k => k.drivers.nsmRequests = s.external.drivers.nsmRequests) _ ran
  intro ctx mid result grew body
  obtain ⟨same,targets⟩ := grew.induct_state (A := fun k => k.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
    Nsm.PipeFd (c.args.arg1.setWidth 32).toNat k) ⟨rfl,pipes⟩ (by
      intro k id n m reg hit old; unfold StackGrowth.grow; split <;> exact old)
  exact (Nsm.readBody (.decode c.args) targets body).trans same

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
