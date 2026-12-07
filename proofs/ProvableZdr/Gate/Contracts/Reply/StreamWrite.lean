import ProvableZdr.Gate.Contracts.Reply.NonSendResume
import ProvableZdr.Gate.Contracts.Reply.ReadEvents
import ProvableZdr.Gate.Contracts.Reply.KillEvents
import ProvableZdr.Gate.Contracts.Reply.ConnectEvents
import ProvableZdr.Gate.Contracts.Reply.IoctlEvents
import ProvableZdr.Gate.Contracts.Reply.MmapEvents
import ProvableZdr.Gate.Contracts.Reply.WaitEvents
import ProvableZdr.Gate.Contracts.Reply.CloseEvents
import ProvableZdr.Gate.Contracts.Reply.DescriptorEvents
import ProvableZdr.Gate.Contracts.Reply.SleepEvents
import ProvableZdr.Gate.Contracts.Reply.ForkEvents
import ProvableZdr.Gate.Contracts.Reply.ScalarEvents
import ProvableZdr.Gate.Contracts.Reply.OpenEvents
import ProvableZdr.Gate.Contracts.Reply.PacketEntry
import ProvableZdr.Gate.Contracts.Cleanup.TimerPacket
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Contracts.Coverage.MachineFields
import ProvableZdr.Gate.Contracts.Cleanup.Pause

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- Named premise (kernel socket model). The saved entry of a PID-1 call that
emits a nonempty stream is a write. -/
def PositiveStreamWrite : Prop :=
  ∀ {h : List Edge} {e : Edge} {c : Call} {w : Cursor} {id : Nat} {payload : ByteArray}
    {entry : SyscallEntry},
    Invariant installed h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
    e.call = some c → c.tid = pid1 →
    SocketOp.stream id payload ∈ e.events.filterMap installed.vsock.output → payload ≠ .empty →
    Contracts.Reply.UsesWriteEntry e entry → (Engine.syscallNumber entry.context).toNat = 1

/-- A positive stream packet consumed PID 1's measured write entry. Ordinary replies are
classified by their saved registers. A blocked AF_VSOCK send carries its original write number. -/
theorem positiveStreamWrite_of_machine
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (targets : ∀ {s : KernelState}, MachineInv s →
      KernelData.PendingSyscall s.external pid1 → Transfers.CallerTargets s.external)
    (waits : ∀ {h s w t entry wait}, Invariant installed h s w → MachineInv s →
      s.external.task? pid1 = some t → t.phase = .blocked entry wait → GateWait wait) :
    PositiveStreamWrite := by
  intro h e c w id payload entry inv step seen pid packet positive saved
  have same : c.nr = (Engine.syscallNumber entry.context).toNat := by
    cases saved with
    | reply selected d call pending eq =>
      simp [Edge.call,d,selected,pending,eq] at seen
      cases seen
      rfl
    | resume d t lookup blocked =>
      simp [Edge.call,d,lookup,blocked] at seen
      cases seen
      rfl
  rw [← same]
  by_cases written : c.nr = 1
  · exact written
  exfalso
  have dispatch := Contracts.Reply.parent_dispatch inv seen pid step
  cases dispatch with
  | reply answers ref r decision found nr args handler completed =>
    have lookup := Contracts.Attempt.ref_task ref
    obtain ⟨_,_,regs,_⟩ := (rmi inv).pid1Ctx.pending lookup.1 lookup.2.1
    by_cases scalar : (Engine.syscallNumber ref.entry.context).toNat ∈ [2,9,16,41,57,61,62,228,230,293,318]
    · have empty : e.events = [] := by
        have actual := args ▸ handler
        simp only [List.mem_cons,List.not_mem_nil,or_false] at scalar
        rcases scalar with n | n | n | n | n | n | n | n | n | n | n
        · exact Contracts.Reply.open_reply_events inv (BitVec.eq_of_toNat_eq (y := 2) n ▸ actual) completed
        · exact Contracts.Reply.mmap_reply_events inv (BitVec.eq_of_toNat_eq (y := 9) n ▸ actual) completed
        · have num := BitVec.eq_of_toNat_eq (y := 16) n
          obtain ⟨tab,found,fd,which,target,_⟩ := (rmi inv).fds.nsmIoctl.1 ref num rfl
          exact Contracts.Reply.ioctl_reply_events inv ⟨tab,fd,_,found,which.symm,target⟩
            (num ▸ actual) completed
        · obtain ⟨family,kind,protocol⟩ := regs.socket n
          exact Contracts.Reply.socket_create_reply_events inv family kind protocol
            (BitVec.eq_of_toNat_eq (y := 41) n ▸ actual) completed
        · exact Contracts.Reply.fork_reply_events inv ref.selected
            (BitVec.eq_of_toNat_eq (y := 57) n ▸ actual) completed
        · exact Contracts.Reply.wait_reply_events inv (BitVec.eq_of_toNat_eq (y := 61) n ▸ actual) completed
        · exact Contracts.Reply.kill_reply_events ref inv n (BitVec.eq_of_toNat_eq (y := 62) n ▸ actual) completed
        · exact Contracts.Reply.clock_reply_events inv (BitVec.eq_of_toNat_eq (y := 228) n ▸ actual) completed
        · exact Contracts.Reply.sleep_reply_events inv (BitVec.eq_of_toNat_eq (y := 230) n ▸ actual) completed
        · exact Contracts.Reply.pipe_create_reply_events inv (BitVec.eq_of_toNat_eq (y := 293) n ▸ actual) completed
        · exact Contracts.Reply.getrandom_reply_events inv (BitVec.eq_of_toNat_eq (y := 318) n ▸ actual) completed
      rw [empty] at packet
      contradiction
    by_cases read : (Engine.syscallNumber ref.entry.context).toNat = 0
    · have mi := rmi inv
      have raw := Contracts.Reply.read_reply_no_stream inv mi.defaultActions mi.sockets (targets mi ref)
        (BitVec.eq_of_toNat_eq (y := 0) read ▸ (args ▸ handler)) completed
      exact raw.observed _ _ packet
    by_cases close : (Engine.syscallNumber ref.entry.context).toNat = 3
    · have raw := Contracts.Reply.close_reply_no_stream inv (rmi inv).sockets
        (BitVec.eq_of_toNat_eq (y := 3) close ▸ (args ▸ handler)) completed
      exact raw.observed _ _ packet
    by_cases connect : (Engine.syscallNumber ref.entry.context).toNat = 42
    · have raw := Contracts.Reply.connect_reply_no_stream inv (rmi inv).sockets
        (BitVec.eq_of_toNat_eq (y := 42) connect ▸ (args ▸ handler)) completed
      exact raw.observed _ _ packet
    by_cases pause : (Engine.syscallNumber ref.entry.context).toNat = 34
    · have exactNr := BitVec.eq_of_toNat_eq (y := (34 : BitVec 64)) pause
      have effect := Cleanup.pid1_pause_reply_frame inv.endpoint.pid1Quiet found exactNr
        (inv.endpoint.pid1Process.seccomp ref) answers
      rw [decision] at step
      cases answers with
      | nil =>
        obtain ⟨_,_,actual,_⟩ := effect
        rw [(Step.Result.next.inj (step.symm.trans actual)).2] at packet
        contradiction
      | cons a rest => rw [effect] at step; contradiction
    · have allowed := regs.allowed
      simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed scalar
      omega
  | resume answers t ent wait r d found phase nr args handler kernel events =>
    by_cases sends : ∃ it, wait = .socket (.vsock (.send it))
    · obtain ⟨it,rfl⟩ := sends
      exact written (nr.trans ((rmi inv).pid1Ctx.blocked_send_number found phase))
    have ran : Engine.step P e.before (.resume pid1 answers) = .next e.after e.events := d ▸ step
    have off := pid1_resume_off_cpu found phase ran
    by_cases paused : wait = .pause
    · rw [paused] at phase
      rw [Cleanup.pid1_pause_reject_resume answers found phase off
        (inv.endpoint.pid1Quiet.not_pending found)] at ran
      contradiction
    by_cases asleep : ∃ timer, wait = .sleep timer
    · obtain ⟨timer,rfl⟩ := asleep
      obtain ⟨sec,ns,time,rfl,fits,sample,due⟩ := Cleanup.pid1_sleep_resume_packet
        inv.endpoint.noKvm found phase off (inv.endpoint.pid1Quiet.not_pending found) ran
      have empty := (Cleanup.pid1_sleep_expiry_parked inv.endpoint.noKvm found phase off fits sample due ran).2
      rw [empty] at packet
      contradiction
    have raw := Contracts.Reply.nonsend_resume_events inv found phase off (waits inv (rmi inv) found phase)
      (fun timer eq => asleep ⟨timer,eq⟩) paused (fun it eq => sends ⟨it,eq⟩) handler
    exact raw.observed _ _ (events ▸ packet)

end ProvableZdr.Gate.Proof
