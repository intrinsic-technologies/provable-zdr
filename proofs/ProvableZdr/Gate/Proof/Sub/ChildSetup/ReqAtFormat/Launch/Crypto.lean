import ProvableZdr.Gate.Proof.ReceiveArgs
import ProvableZdr.Gate.Proof.Certificates
import ProvableZdr.Gate.Proof.Crypto.History
import ProvableZdr.Gate.Proof.Crypto.Messages
import ProvableZdr.Gate.Contracts.CallSetup.SetupGcmOpen

/-! # The GCM open of the REQ/END record, from the caller's facts at the call

`Receive.record_open_history` (`ReceiveArgs.lean`) gives the open's result at the first return of
the call at `0x401256`. It takes the caller's setup as the global `Crypto.AtCall Crypto.openOp`,
which is proved for every reached call and so sits above the history induction.

`recordOpen` is the same statement with the setup of this one call edge in its place. The caller's
registers are among the hypotheses already, so only the direction flag is added; the setup is
then `callSetup_gcmOpen_at`'s argument at the edge, and the result is the certified invocation's
(`Crypto.gcmOpen`, `Crypto.aesGcmCertificate`), as in `Crypto.AtCall.result`. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs ProvableZdr.Gate.Proof.Crypto CallSetup
open AesGcm.Spec.Program
open Receive (OpenLabel OpenReturn)

local instance openBindings : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0

/-- Copy of `Receive.record_open_history`, with the caller's setup proved at the call edge
(a copy of `callSetup_gcmOpen_at`, `Crypto.AtCall.invocationFor` and `Crypto.AtCall.result` for this
edge) instead of taken from the global `Crypto.AtCall Crypto.openOp`. -/
theorem recordOpen {pre post e t w keys index} {f : Frame} (finish : Bool)
    (inv : Invariant installed (pre ++ e :: post) t w) (call : CryptoCall .aesGcm e 0x40125b)
    (pc : e.before.RIP = 0x401256)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = 0x40125b ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = 0x40125b ∧ reg t .rsp = reg e.before .rsp)
    (direction : e.before.RFLAGS.DF = 0)
    (keysIn : keysAt e.before keys) (body : bytesAt e.before 0x4510c0 f.body)
    (size : 8 ≤ f.body.size ∧ f.body.size ≤ 1048)
    (iv : bytesAt e.before (Control.phaseSP + 0x1e0) (nonce (if finish then 1 else 0) index))
    (keyPtr : reg e.before .rdi = 0x451060) (ivPtr : reg e.before .rsi = Control.phaseSP + 0x1e0)
    (aadPtr : reg e.before .rdx = 0x407000 + (if finish then OpenLabel.finish else .request).offset)
    (aadLen : reg e.before .rcx = 15) (dataPtr : reg e.before .r8 = 0x4510c8)
    (dataLen : reg e.before .r9 = f.body.size - 8) :
    OpenReturn t 0x4510c8 keys.req (nonce (if finish then 1 else 0) index)
      (if finish then endAAD else reqAAD) (f.body.extract 8 f.body.size) := by
  have row : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x401256 → r.2.1 = 0x30001240 := by decide +kernel
  have entry : e.after.RIP.toNat = 0x30001240 := row _ call.call (by rw [pc]; rfl)
  obtain ⟨_, before, interval⟩ := crypto_interval_of_history inv call entry inside returned
  have machine := before.endpoint.refined.machine
  -- the caller's registers at the call
  let site : GcmSite := if finish then .finish else .request
  have sitePc : e.before.RIP.toNat = site.pc := by
    rw [pc]; cases finish <;> rfl
  have decrypt : site.tagBytes = 0 ∧ site.returnBytes = 8 := by
    cases finish <;> exact ⟨rfl, rfl⟩
  have caller : GcmRegisters site e.before := by
    have len : reg e.before .r9 ≤ 0x100008 := by rw [dataLen]; omega
    cases finish
    · exact ⟨keyPtr, ivPtr, aadPtr, aadLen, dataPtr, len, direction⟩
    · exact ⟨keyPtr, ivPtr, aadPtr, aadLen, dataPtr, len, direction⟩
  -- the setup at this edge (`callSetup_gcmOpen_at`)
  have regs := caller.pushed machine call
  obtain ⟨a, seen⟩ := gcm_observed machine call regs
  have tag : (if e.after.RIP.toNat = 0x30001380 then 16 else 0) = site.tagBytes := by
    rw [entry, decrypt.1]; decide
  obtain ⟨r, v, ready, foot, layout, _⟩ := gcm_entry_frame site machine call sitePc regs
    aes128gcmDecryptInPlace rfl tag a seen
  rw [decrypt.1, decrypt.2, Nat.add_zero] at layout
  have valid : openOp.valid r a := gcmOpenEntryAt v entry seen layout
  -- the certified invocation and its result (`Crypto.AtCall.invocationFor`, `Crypto.AtCall.result`)
  obtain ⟨fuel, final, run⟩ := Crypto.gcmOpen.1 r a ready valid
  obtain ⟨c, same⟩ := Crypto.aesGcmCertificate.onRam .openGcm a r v rfl before.reached
    before.endpoint call entry trivial seen ready valid foot run
  have actual := Receive.openReturn
    (Crypto.gcmOpen.2 before.reached call interval a seen c (same.symm ▸ ready) (same.symm ▸ valid))
  obtain ⟨k, n, ad, d, buffer⟩ := Receive.record_observed finish machine call pc seen keysIn body
    size iv keyPtr ivPtr aadPtr aadLen dataPtr dataLen
  simpa only [buffer, k, n, ad, d] using actual

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
