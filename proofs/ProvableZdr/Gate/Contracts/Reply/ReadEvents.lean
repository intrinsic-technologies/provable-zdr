import ProvableZdr.Gate.Contracts.Reply.CompletionEvents
import ProvableZdr.Gate.Contracts.Reply.ReadFileEvents
import ProvableZdr.Gate.Contracts.Reply.ReleaseEvents
import ProvableZdr.Gate.Contracts.Reply.TransferEvents
import ProvableZdr.Gate.Proof.Machine.ChildTransfers

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files HandlerEvents

private theorem socketReadEvents {ctx last : Context} {out} (iter addressed)
    (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Socket.Transfer.receive iter addressed).run ctx = .ok (out,last)) : last.events = ctx.events := by
  unfold Socket.Transfer.receive at ran
  obtain ⟨⟨id,sock⟩,mid,lookup,tail⟩ := Attempt.run_bind_ok ran
  clear ran
  obtain ⟨rfl,st,kind⟩ := Proof.Files.held_socket_protocol sockets lookup
  dsimp only at tail
  try simp only [kind] at tail
  apply (show ∀ {c v z} {op : SysM Outcome}, op.run c = .ok (v,z) → KeepsEvents op → z.events = c.events from
    fun took frame => frame took) tail
  have errors (es) : KeepsEvents (readErrorAnswer? es) := by unfold readErrorAnswer?; repeat' handler_event_step
  repeat' first | apply TransferEvents.vsockRead | apply errors | handler_event_step

private theorem targetEvents {k : KernelData} {table : FileTable} (fd : DescriptorContext k table)
    (plain : Transfers.TransferTarget fd.openFile.target) (space : AddressSpace) (buf n : BitVec 64)
    (access : ReadBuffer fd buf.toNat n.toNat) {ctx last : Context} {out}
    (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (FileOperations.read fd space buf n access).run ctx = .ok (out,last)) : last.events = ctx.events := by
  have driver {f : DriverFile} {op : TransferRequest → SysM (BitVec 64)} (kind : f.read? = some op) (req) :
      KeepsEvents (op req) := by
    cases f <;> simp only [DriverFile.read?] at kind <;> cases kind
    apply keepPure
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact fileReadEvents _ _ _ _ ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact TransferEvents.pipeRead _ _ _ _ _ ran
    | (cases ran; done)
    | skip
  · apply (show ∀ {c v z} {op : SysM Outcome}, op.run c = .ok (v,z) → KeepsEvents op → z.events = c.events from
      fun took frame => frame took) ran
    unfold DriverFile.transferGap
    repeat' first | apply driver (by assumption) | handler_event_step
  · split at ran
    · cases ran; rfl
    · exact socketReadEvents _ _ sockets ran

private theorem readBodyEvents {ctx last : Context} {out} (args : Read.Arguments)
    (sockets : OnlyVsockSockets ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out,last)) : last.events = ctx.events := by
  have descriptor (k tab fd) : KeepsEvents (descriptorContext? k tab fd) := by
    unfold descriptorContext?
    repeat' handler_event_step
  have check {k t} (d : DescriptorContext k t) (buf n) : KeepsEvents (checkRead "read" d buf n) := by
    unfold checkRead transferSupport
    repeat' handler_event_step
  unfold Read.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨tab,c1,tableRun,tail⟩ := Attempt.run_bind_ok tail
  obtain ⟨rfl,found⟩ := Transfers.run_getFileTable tableRun
  obtain ⟨space,c2,spaceRun,tail⟩ := Attempt.run_bind_ok tail
  obtain ⟨d,c3,fdRun,tail⟩ := Attempt.run_bind_ok tail
  have prior := (descriptor _ _ _ fdRun).trans (keepSpace spaceRun)
  have kernel := (Walk.Reads.descriptor _ _ _ fdRun).trans (Walk.Reads.space spaceRun)
  cases d with
  | none => cases tail; exact prior
  | some fd =>
    dsimp only at tail
    have plain := targets tab fd.descriptor fd.entry fd.openFile found fd.descriptorPresent fd.openFilePresent
    obtain ⟨choice,mid,checked,tail⟩ := Attempt.run_bind_ok tail
    have old := (check _ _ _ checked).trans prior
    have sock : OnlyVsockSockets mid.kernel := ((Transfers.checkedRead _ _ _ _ checked).trans kernel) ▸ sockets
    cases choice with
    | error e => cases tail; exact old
    | ok access => exact (targetEvents fd plain _ _ _ access sock tail).trans old

theorem read_reply_no_stream {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w) (actions : Proof.Files.defaultActions s.external)
    (sockets : OnlyVsockSockets s.external) (targets : Transfers.CallerTargets s.external)
    (ran : Syscalls.execute s.external 0 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : NoStreams es := by
  have ready := Proof.Files.DeliveryReady.of_process inv.endpoint.pid1Process actions
  obtain ⟨handled,nonRestore,nonExec⟩ := Handlers.read ready sockets targets ran
  rw [complete_pid1_events (handled.ready ready) nonRestore nonExec done_]
  have route : catalog.lookup 0 = some (fun raw => growingStacks (Read.execute (Read.Arguments.decode raw))) := rfl
  obtain ⟨last,body,events⟩ := Cleanup.OpenEvents.dispatch_outcome_events route ran
  rw [events]
  apply PreservesNoStreams.growing (site := fun k => OnlyVsockSockets k ∧ Transfers.CallerTargets k)
    _ _ ⟨sockets,targets⟩ body .nil
  · intro k id start count perms kind old
    refine ⟨?_,old.2.grow _ _ _ _ _⟩
    unfold StackGrowth.grow
    split <;> exact old.1
  · intro ctx v last prior took quiet
    exact readBodyEvents _ prior.1 prior.2 took ▸ quiet

end ProvableZdr.Gate.Contracts.Reply
