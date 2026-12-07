import ProvableZdr.Gate.Contracts.Reply.Classified
import ProvableZdr.Gate.Contracts.Cleanup.RetrySchedule
import ProvableZdr.Gate.Contracts.Cleanup.TimerPacket
import ProvableZdr.Gate.Contracts.Wire.ReleaseWake

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs Wire

private theorem unchanged_wire {h : List Edge} {e : Edge} (w : Cursor) (empty : e.events = []) :
    rawAt installed (h ++ [e]) = rawAt installed h ∧
      planned installed (h ++ [e]) w = planned installed h w := by
  have obs : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut,empty]
  have raw := congrArg (fun out => (channels out).session) obs
  exact ⟨raw,by simp only [planned,show framesAt installed (h ++ [e]) = framesAt installed h from congrArg records raw]⟩

/-- All accepted quiet absolute-sleep resumes have the two sampled clock
words, a zero return register, no packet, and the original wire prefix. -/
theorem release_sleep_packet {h s w d u es answers task entry timer} (inv : Invariant installed h s w)
    (decision : d = .resume pid1 answers) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.sleep timer)) (off : s.external.current ≠ some pid1)
    (number : (Engine.syscallNumber entry.context).toNat = 230) (ran : Engine.step P s d = .next u es) :
    ∃ sec ns time, answers = [.value sec,.value ns] ∧ sec < 2^64 ∧
      s.external.time.observe timer.deadline.clock ⟨BitVec.ofNat 64 sec,ns⟩ = some time ∧
      timer.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds ∧
      es = [] ∧ (Edge.mk s d u es).call = some ⟨pid1,230,Engine.syscallArguments entry.context,some 0⟩ ∧
      u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      rawAt installed (h ++ [⟨s,d,u,es⟩]) = rawAt installed h ∧
      planned installed (h ++ [⟨s,d,u,es⟩]) w = planned installed h w := by
  subst d
  obtain ⟨sec,ns,time,rfl,fits,sample,expired⟩ := Cleanup.pid1_sleep_resume_packet inv.endpoint.noKvm
    found blocked off (inv.endpoint.pid1Quiet.not_pending found) ran
  obtain ⟨empty,call⟩ := deadline_expiry_call inv.endpoint.noKvm found blocked off fits sample expired ran
  rw [number] at call
  exact ⟨sec,ns,time,rfl,fits,sample,expired,empty,call,
    Cleanup.pid1_sleep_expiry_nsmRequests inv.endpoint.noKvm found blocked off fits sample expired ran,
    unchanged_wire (h := h) (e := ⟨s,.resume pid1 [.value sec,.value ns],u,es⟩) w empty⟩

end ProvableZdr.Gate.Contracts.Reply
