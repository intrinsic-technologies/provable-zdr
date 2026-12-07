import ProvableZdr.Gate.Contracts.Wire.ReadyContinuation
import ProvableZdr.Gate.Contracts.Wire.ReadyPath
import ProvableZdr.Gate.Contracts.Wire.ReadyZero
import ProvableZdr.Gate.Contracts.Wire.Completion

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- The initial reply uses the archived write CALL and SYSCALL. A resume
returns to the already parked wrapper. Neither case assumes successor control. -/
inductive WriteReturnHistory (h pre : List Edge) (issued e : Edge)
    (value : BitVec 64) (events : List Event) : Prop where
  | reply {answers final} {caller : KernelData.PendingSyscall e.before.external pid1}
      (decision : e.decision = .reply answers) (path : ReadyWritePath h pre issued)
      (found : e.before.external.pendingSyscall? pid1 = some caller)
      (ran : Syscalls.execute e.before.external (Engine.syscallNumber caller.entry.context)
        (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) =
        .ok ⟨.returns value,final,events⟩)
      (sockets : final = {e.before.external with sockets := final.sockets})
      (refresh : caller.task.rseqNotify = false) : WriteReturnHistory h pre issued e value events
  | resume (away : ∀ a, e.decision ≠ .reply a)
      (handler : ReturningHandler e.before 0x400170 value events e.decision)
      (kernel : PacketKernelUpdate e.before e.after)
      (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true) :
      WriteReturnHistory h pre issued e value events

private theorem WriteReturnHistory.facts {h pre issued e value events w}
    (ret : WriteReturnHistory h pre issued e value events) (inv : Invariant installed h e.before w)
    (pc : issued.before.RIP.toNat ∈ ReleasePC.frameWrites)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    ReturningHandler e.before 0x400170 value events e.decision ∧ PacketKernelUpdate e.before e.after ∧
      Control.MachineControl (h ++ [e]) e.after ∧
      ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true := by
  obtain ⟨s,d,u,es⟩ := e
  cases ret with
  | reply decision path found ran sockets refresh =>
    dsimp only at decision
    subst d
    obtain ⟨rip,control⟩ := path.machine inv pc found ran sockets refresh step
    obtain ⟨handler,frame⟩ := socket_returning_reply inv found ran sockets refresh
    exact ⟨rip ▸ handler,frame _ _ step,control,path.entry inv pc⟩
  | resume away handler kernel entry =>
    exact ⟨handler,kernel,ready_resumed_ret_machine inv kernel handler away step,entry⟩

/-- Classification of the scalar VSOCK handler at a pending write. The count
of a completed iterator is cumulative, including packets from earlier decisions. -/
inductive WriteOutcome (h pre : List Edge) (issued e : Edge) (c : Call) (ch : SessionFd) (f : Frame) : Prop where
  | wait (empty : e.events = []) (cut : CreditBlock e.after c ch f (monAt installed h).sentBytes)
      (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
      (kernel : PacketKernelUpdate e.before e.after) : WriteOutcome h pre issued e c ch f
  | error {value} (ret : WriteReturnHistory h pre issued e value [])
      (short : value.toInt < Int.ofNat f.encode.size) : WriteOutcome h pre issued e c ch f
  | blocked {bs stop} (events : e.events = [.socketOutput ch.socket (.stream bs)])
      (cut : CreditBlock e.after c ch f stop) (grew : (monAt installed h).sentBytes < stop)
      (short : stop < f.encode.size) (copy : octets bs = f.encode.extract (monAt installed h).sentBytes stop)
      (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
      (kernel : PacketKernelUpdate e.before e.after) : WriteOutcome h pre issued e c ch f
  | returned {bs stop value} (ret : WriteReturnHistory h pre issued e value [.socketOutput ch.socket (.stream bs)])
      (count : value.toInt = Int.ofNat stop) (grew : (monAt installed h).sentBytes < stop)
      (bound : stop ≤ f.encode.size) (copy : octets bs = f.encode.extract (monAt installed h).sentBytes stop) :
      WriteOutcome h pre issued e c ch f

theorem public_write_count {rx f} (pub : publicOrSealed rx f) :
    (BitVec.ofNat 64 f.encode.size).toInt = Int.ofNat f.encode.size := by
  have bound := public_frame_bound pub
  have size := wire_size f
  have count : (BitVec.ofNat 64 f.encode.size).toNat = f.encode.size := Nat.mod_eq_of_lt (by omega)
  exact (BitVec.toInt_eq_toNat_of_lt (by rw [count]; omega)).trans (congrArg Int.ofNat count)

/-- A backward handler classification for the CALL recovered by the invariant. -/
def WriteCoverage (h : List Edge) (w : Cursor) (e : Edge) (c : Call) : Prop :=
  ∀ pre issued old ch f next b j, PendingSend installed h e c w pre issued old ch f next b j →
    WriteOutcome h pre issued e c ch f

def SendCall (h : List Edge) (w : Cursor) (e : Edge) : Prop :=
  ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧ WriteCoverage h w e c

end ProvableZdr.Gate.Contracts.Wire
