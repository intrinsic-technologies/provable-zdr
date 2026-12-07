import ProvableZdr.Gate.Contracts.Wire.PublicWrite
import ProvableZdr.Gate.Contracts.Wire.FrameExecution
import ProvableZdr.Gate.Contracts.Wire.PublicWriteFailure

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls

/-- Classify the successful Linux copy at the first reply, from the archived
wrapper path, the resolved descriptor and the available transport credit.
At zero credit Linux asks for no allocation or copy answer. -/
theorem first_write_outcome_on_open {h s w u es c pre issued old ch f next b j answers}
    (inv : Invariant installed h s w)
    (p : PendingSend installed h ⟨s,.reply answers,u,es⟩ c w pre issued old ch f next b j)
    (path : ReadyWritePath h pre issued) {caller : KernelData.PendingSyscall s.external pid1}
    (selected : s.external.pendingSyscall? pid1 = some caller)
    (number : Engine.syscallNumber caller.entry.context = 1)
    (args : Engine.syscallArguments caller.entry.context = c.args)
    (fd : ReadyFd s.external c.args ch) {sock peer q}
    (socket : s.external.socket? ch.socket = some sock) (connected : sock.protocolState = .vsock (.connected peer q))
    (writeOpen : sock.shutdown.write = false)
    (peerOpen : q.peerReadShut = false) (port : (peer.port == -1) = false)
    (refresh : caller.task.rseqNotify = false) (unregistered : caller.task.rseq = none)
    (answer : answers = if q.sendSpace = 0 then [] else readyAnswers)
    (step : Engine.step P s (.reply answers) = .next u es) :
    WriteOutcome h pre issued ⟨s,.reply answers,u,es⟩ c ch f := by
  have initial : (monAt installed h).sentBytes = 0 := p.iterator
  by_cases short : q.sendSpace < f.encode.size
  · obtain ⟨bytes,copy,events,cut,kernel,_⟩ := frame_credit_reply_on_open inv p number args fd socket connected
      writeOpen peerOpen port short selected (by simp [refresh,unregistered])
      (congrArg Decision.reply answer) step
    have entry := path.entry inv p.pc
    by_cases zero : q.sendSpace = 0
    · exact .wait (by simpa [zero] using events) (by simpa only [initial,zero] using cut) entry kernel
    · exact .blocked (by simpa [zero] using events) cut (initial ▸ Nat.pos_of_ne_zero zero) short
        (by simpa only [initial] using copy) entry kernel
  · have encoding := wire_size f
    have positive : 0 < f.encode.size := by omega
    have credit : f.encode.size ≤ q.sendSpace := Nat.le_of_not_gt short
    have full : answers = readyAnswers := by rw [answer,ite_eq_right (by omega)]
    obtain rfl := full
    have run := frame_full_execution_on_open inv p number args
      ⟨fd.table,fd.entry,fd.file,fd.tab,fd.descriptor,fd.opened,fd.target,fd.writable⟩
      socket connected writeOpen peerOpen port credit
    have count := public_write_count p.prepared.authorized.public
    apply WriteOutcome.returned (.reply rfl path selected run rfl refresh) count (initial ▸ positive) (Nat.le_refl _)
    simp [initial,octets,bytes_list]

theorem first_write_failure_on_open (fault : ReadyFailure) {h w c pre issued old ch f next b j} {e : Edge}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    (path : ReadyWritePath h pre issued)
    {caller : KernelData.PendingSyscall e.before.external pid1}
    (number : Engine.syscallNumber caller.entry.context = 1) (args : Engine.syscallArguments caller.entry.context = c.args)
    (fd : WritableSocket e.before.external c.args ch.socket) {sock peer q}
    (found : e.before.external.socket? ch.socket = some sock) (connected : sock.protocolState = .vsock (.connected peer q))
    (writeOpen : sock.shutdown.write = false)
    (peerOpen : q.peerReadShut = false) (port : (peer.port == -1) = false)
    (credit : 0 < q.sendSpace)
    (selected : e.before.external.pendingSyscall? pid1 = some caller)
    (refresh : caller.task.rseqNotify = false)
    (reply : e.decision = .reply fault.answers) : WriteOutcome h pre issued e c ch f := by
  have run := public_failure_execution_on_open fault inv p number args fd found connected writeOpen peerOpen port credit
  apply WriteOutcome.error (.reply reply path selected run rfl refresh)
  have negative : fault.errno.result.toInt < 0 := by cases fault <;> decide
  exact Int.lt_of_lt_of_le negative (Int.natCast_nonneg _)

end ProvableZdr.Gate.Contracts.Wire
