import ProvableZdr.Gate.Proof.Files.WeightsDispatch
import ProvableZdr.Gate.Proof.Files.WeightsFrame
import LinuxUserProofs.VM.Reply

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

/-- Bound on the bytes admitted on the observed reply, including a short
successful prefix followed by a storage error. -/
def WeightsReplyBound (e : Edge) (c : Call) : Prop :=
  ∀ f, e.callFile c = some f → ∀ pos, writePosition? e.before.external 7 f f.offset = some pos →
    ∀ n, 0 < n → n ≤ maxRwCount → c.result = some (Int.ofNat n) → pos + n ≤ weightsBytes

theorem weights_int_of_count {n : Nat} (bounded : n ≤ maxRwCount) :
    (BitVec.ofNat 64 n).toInt = Int.ofNat n := by
  have small : n < 2^64 := by change n ≤ 2147479552 at bounded; omega
  have natural : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt small
  have twice : 2 * (BitVec.ofNat 64 n).toNat < 2^64 := by
    rw [natural]
    change n ≤ 2147479552 at bounded
    omega
  exact (BitVec.toInt_eq_toNat_of_lt twice).trans (congrArg Int.ofNat natural)

/-- Tie the transfer bound to the return value observed at syscall completion. -/
theorem weights_reply_dispatch {h s w answers es c u}
    (inv : Invariant installed h s w) (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (desc : Receive.WeightsFileDescriptor ⟨s,.reply answers,u,es⟩ c)
    (storage : WeightsStorage 222 s.external) (bounds : WeightsReplyBound ⟨s,.reply answers,u,es⟩ c) :
    ∃ r value, Syscalls.execute s.external 1 c.args answers (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s pid1 r = .next u es ∧ r.outcome = .returns value ∧
      (c.result = some value.toInt → WeightsStorage 222 r.kernel ∧ WeightsFileFrame 222 s.external r.kernel) := by
  obtain ⟨r,ran,done_⟩ := pid1_dispatch inv.endpoint.pid1Process step observed pid
  rw [nr] at ran
  obtain ⟨f,found,target,fd⟩ := weights_reply_description observed desc
  have ro := reached_model_read_only inv.reached (fun e mem => (inv.edges e mem).files)
  obtain ⟨value,out,applyBound⟩ := weights_write_dispatch storage ro target fd ran
  refine ⟨r,value,ran,done_,out,fun actual => ?_⟩
  exact applyBound (fun pos atPos n positive maxCount result =>
    bounds f found pos atPos n positive maxCount (by rw [actual,result,weights_int_of_count maxCount]))

end ProvableZdr.Gate.Proof.Files
