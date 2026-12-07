import ProvableZdr.Gate.Proof.CryptoReturn
import ProvableZdr.Gate.CryptoBridge.Result
import Prelude.Memory.Region

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate X86 LinuxUser LinuxUserProofs Prelude CryptoBridge

/-- The RAM invocation and the gate's interval share the return PC and popped SP.
The certificate handles every instruction and intervening kernel decision. -/
structure CallCertificate [Machine.Bindings] (s t : KernelState) (r : Machine.RamState)
    (watch : BitVec 64 → Prop) (pc sp : Nat) where
  interval : UntilReturn pc sp s t
  forms : Machine.RamState → Prop
  live : UserProcess.ReturnBoundary → Machine.RamState → KernelState → Prop
  certificate : ∀ b, nearReturn64Boundary r = .ok b →
    Bridge.Certificate pid1 b (fun _ _ _ => True) forms (live b) (Done pid1 b watch)
  starts : ∀ b, nearReturn64Boundary r = .ok b → live b r s
  inside : ∀ {b a k}, live b a k → ¬ (ParentUser k ∧ k.RIP.toNat = pc ∧ reg k .rsp = sp)
  pc_agrees : ∀ b, nearReturn64Boundary r = .ok b → b.rip.toNat = pc
  sp_agrees : ∀ b, nearReturn64Boundary r = .ok b → b.rsp.toNat = sp

theorem CallCertificate.returned [Machine.Bindings] {s t r watch pc sp fuel f}
    (c : CallCertificate s t r watch pc sp) (run : UniqueExecution r fuel f) :
    ∃ b, Done pid1 b watch f t := by
  obtain ⟨b, boundary, path⟩ := Bridge.path_of_unique run
  refine ⟨b, c.interval.of_path (c.certificate b boundary) c.inside ?_ path (c.starts b boundary)⟩
  intro a k done
  obtain ⟨selected, user, rip, rsp, _⟩ := done.caller
  exact ⟨⟨selected, user⟩, (congrArg BitVec.toNat rip).trans (c.pc_agrees b boundary),
    (congrArg BitVec.toNat rsp).trans (c.sp_agrees b boundary)⟩

/-- At the certified first return, the gate observes the same EAX status as the RAM caller. -/
theorem returned_success {b watch r k} (done : Done pid1 b watch r k) :
    success k ↔ (r.regValue .rax).setWidth 32 = 0 := by
  unfold success
  rw [done.caller.2.2.2.2]

/-- A result written to a watched output region is read from PID 1's actual address space. -/
theorem returned_bytes {b watch r k a} {data : ByteArray} (done : Done pid1 b watch r k)
    (bound : a + data.size ≤ AddressSpace.userAddressLimit)
    (covers : ∀ i < data.size, watch (BitVec.ofNat 64 (a+i)))
    (bytes : (⟨a, data.size⟩ : MemoryRegion).HasBytes r.external data) :
    bytesAt k a data := by
  apply done.memory a data bound covers
  intro i hi
  simpa [ByteArray.getElem_eq_getElem_data] using bytes.2 ⟨i, by simpa using hi⟩

end ProvableZdr.Gate.Proof.Crypto
