import ProvableZdr.Gate.Proof.Sub.SealSite.SendSource
import ProvableZdr.Gate.Contracts.Reply.SealCut
import ProvableZdr.Gate.Contracts.Reply.LoadKey
import ProvableZdr.Gate.Contracts.CallSetup.BufferPush
import ProvableZdr.Gate.Contracts.CallSetup.Literals
import ProvableZdr.Gate.CryptoBridge.AesGcm.CallerMemory
import ProvableZdr.Gate.Proof.Crypto.History
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolMonitor

/-! The encoded reply frame at the first return of the reply AES call.

At the call (0x40659f) the session waits to send `f = sealRep keys w.next m` (a premise
here), the record holds `m`, and the sixteen bytes before it hold the wire header and the counter
(`Header.lean`). The call seals `m` in place with the keys in the key slot and the nonce of the
counter (`Registers.lean`, `Nonce.lean`); the slot keys are the session's (`session_keys`). Its
writes miss the header. So at the return the 0x3641 bytes at 0x5510e1 are `f.encode`. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser
open ProvableZdr.Gate.Contracts.Reply (cls cutMon monK)

local instance aesFrameBindings : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0

/-- `Plain.replySealPlaintext`: at the reply AES call the session waits to send
the seal of the bytes in the record. -/
def ReplyPlaintext : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40659f →
    ∃ keys r f m, (monAt installed h).session.phase = .waitingToReply keys w.next r f ∧
      sealRep keys w.next m = some f ∧ bytesAt s 0x5510f1 m

theorem replyHeader_size (n : Nat) : (replyHeader n).size = 16 := by
  simp [replyHeader, be_size, show "ZG1".utf8ByteSize = 3 by decide]

/-- A session waiting to reply holds the received LOAD keys. -/
theorem session_keys (site : Contracts.Reply.NsmReplySite) (attest : Contracts.Reply.AttestRequestSite)
    {h s w keys i r f} (inv : Invariant installed h s w)
    (phase : (monAt installed h).session.phase = .waitingToReply keys i r f) :
    HasKeys (rxAt installed h) keys := by
  have ok := ReadParts.monitor_ok installed (history h)
  have size : i + 1 = (monitor installed (history h)).attempts.size :=
    ok.index (i + 1) (by
      rw [show (monitor installed (history h)).session.phase = .waitingToReply keys i r f from phase]
      rfl)
  have lt : 0 < (monitor installed (history h)).attempts.size := by omega
  have link := Contracts.Reply.load_key_link_of site attest (tr := history h) inv
    (Array.getElem?_eq_getElem lt)
  have serving : cls (monK h h.length).session.phase = .serving keys i := by
    have eq : (monK h h.length).session.phase = .waitingToReply keys i r f := by
      simpa only [monK, cutMon, List.take_length] using phase
    rw [eq]
    rfl
  exact ReplyFrame.keys_at_cut link serving

private theorem edges_end {tid A k xs v v'} (p : CryptoBridge.Edges tid A k xs v)
    (q : CryptoBridge.Edges tid A k xs v') : v = v' := by
  induction p with
  | nil => cases q; rfl
  | cons _ _ _ ih => cases q with | cons _ _ rest => exact ih rest

private theorem edges_split {tid A k y v z} {ys : List Edge} :
    ∀ {xs : List Edge}, CryptoBridge.Edges tid A k (xs ++ y :: ys) v →
      CryptoBridge.Edges tid A k xs z → y.before = z
  | [], p, q => by cases q; cases p; rfl
  | _ :: _, p, q => by
    cases p with
    | cons _ _ restP => cases q with | cons _ _ restQ => exact edges_split restP restQ

/-- At the first return of the reply AES call: the session's frame at the call, encoded, is the
0x3641 bytes at 0x5510e1. The call is the one `seal_origin_at_return` recovers. -/
theorem frame_at_return (coverage : CallSetup.GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (table : SelectedTable) (frame : FramePointerAtHeader) (plain : ReplyPlaintext)
    (site : Contracts.Reply.NsmReplySite) (attest : Contracts.Reply.AttestRequestSite)
    (seals : Crypto.AtCall Crypto.sealOp)
    {pre call body u w args} (inv : Invariant installed (pre ++ call :: body) u w)
    (found : Contracts.Reply.ReturnedSeal call body u args) :
    ∃ old keys r f m, Invariant installed pre call.before old ∧
      (monAt installed pre).session.phase = .waitingToReply keys old.next r f ∧
      HasKeys (rxAt installed pre) keys ∧ sealRep keys old.next m = some f ∧
      bytesAt u 0x5510e1 f.encode := by
  obtain ⟨old, atCall⟩ := inv.prefix pre.length call (by simp)
  rw [show (pre ++ call :: body).take pre.length = pre by simp] at atCall
  have sel : Control.selected call.before := CallSetup.active found.issued
  have pc : call.before.RIP = 0x40659f := BitVec.toNat_inj.mp found.caller
  obtain ⟨keys, r, f, m, phase, sealed, record⟩ := plain atCall sel pc
  have hasKeys := session_keys site attest atCall phase
  obtain ⟨k, hk, slot, -, -, -⟩ := atCall.endpoint.memory.serving sel.1 (by simp [pc])
  have same : k = keys := by
    obtain ⟨kw, rest, l1⟩ := hk
    obtain ⟨kw', rest', l2⟩ := hasKeys
    exact congrArg (fun x => x.2.1) (Option.some.inj (l1.symm.trans l2))
  subst same
  have regs := replySealRegisters_of_source coverage machine (sealSource_of_table table frame)
    atCall sel pc
  have iv := replySealNonce_of_source coverage machine (nonceSource_of_table table) atCall sel pc
  have header := replySealHeader_of_source coverage machine (headerSource_of_table table) atCall sel pc
  obtain ⟨ct, gcm, -, size, -, rfl, encoded⟩ := reply_encode sealed
  have m0 := atCall.endpoint.refined.machine
  have push := CallSetup.call_push m0 found.issued
  have stack := CallSetup.call_stack m0 found.issued
  rw [ite_eq_left pc] at stack
  have sp : reg call.before .rsp = 0x4479b0 := stack.1
  have spA : reg call.after .rsp = 0x4479a8 := stack.2
  have abi := m0.dispatcher.replySeal _ (Control.activeContext sel.1 sel.2) pc
  have r8 : reg call.after .r8 = 0x5510f1 := (push.registers .r8 (by decide)).trans regs.2.2.2
  have ivSize : (nonce 0 old.next).size = 12 := by simp [nonce, be_size]
  have gcmArgs : GcmArgs call.after k.rep (nonce 0 old.next) repAAD m := by
    refine ⟨slot.2.1, ivSize, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [push.registers .rdi (by decide), regs.1]
      exact CallSetup.call_preserves_buffer m0 found.issued (by rw [sp]; decide)
        (by rw [slot.2.1]; decide) slot.2.2.2
    · rw [(push.registers .rsi (by decide)).trans abi.2.2.2.2]
      exact CallSetup.call_preserves_buffer m0 found.issued (by rw [sp]; decide)
        (by rw [ivSize]; decide) iv
    · rw [push.registers .rdx (by decide), regs.2.1]
      exact CallSetup.call_literal m0 found.issued (by decide +kernel)
    · exact (push.registers .rcx (by decide)).trans regs.2.2.1
    · rw [r8]
      exact CallSetup.call_preserves_buffer m0 found.issued (by rw [sp]; decide)
        (by rw [size]; decide) record
    · rw [size]
      exact (push.registers .r9 (by decide)).trans (congrArg BitVec.toNat abi.2.2.2.1)
  obtain ⟨keyEq, ivEq, aadEq, dataEq⟩ := Contracts.Reply.seal_arguments found.observed gcmArgs
  obtain ⟨bs, sealedBs, -, out⟩ := Crypto.AtCall.resultOfHistory .sealGcm seals inv
    (by rw [found.caller]; decide) found.issued found.entry found.first found.returned
    Crypto.aesGcmCertificate args found.observed
  rw [keyEq, ivEq, aadEq, dataEq] at sealedBs
  obtain rfl : bs = ct := Option.some.inj (sealedBs.symm.trans gcm)
  rw [r8] at out
  -- The header survives the call: the push misses it, and so does every AES write.
  have header1 : bytesAt call.after 0x5510e1 (replyHeader old.next) :=
    CallSetup.call_preserves_buffer m0 found.issued (by rw [sp]; decide)
      (by rw [replyHeader_size]; decide) header
  obtain ⟨c⟩ := Crypto.AtCall.invocation .sealGcm seals atCall.reached atCall
    (by rw [found.caller]; decide) found.issued found.entry Crypto.aesGcmCertificate
  have trace := (CallSetup.last_segment inv.reached).2
  have apart : ∀ j < 16, ¬ c.wrapper.writeFootprint (CryptoImage.aesGcm.output call.after)
      (reg call.after .rsp) (reg call.before .rsp) (0x5510e1 + j) := by
    intro j hj
    have lo : (CryptoImage.aesGcm.output call.after).1 = 0x5510f1 := r8
    rw [sp, spA]
    generalize CryptoImage.aesGcm.output call.after = o at lo
    obtain ⟨o1, o2⟩ := o
    cases c.wrapper <;>
      simp only [CryptoBridge.Wrapper.writeFootprint, CryptoBridge.Wrapper.mayWrite,
        CryptoBridge.inRange, CryptoBridge.Wrapper.arena, CryptoBridge.Wrapper.stackBudget] at lo ⊢ <;>
      omega
  have kept : memory u pid1 0x5510e1 16 = memory call.after pid1 0x5510e1 16 := by
    rcases c.caller_memory_until_return (Refined.soloAtCryptoCall atCall found.issued) trace
        0x5510e1 16 (by decide) apart with ⟨keep, -⟩ | ⟨front, rest, z, split, part, done, keep⟩
    · exact keep.2
    · have atZ : z = u := by
        cases rest with
        | nil =>
          rw [List.append_nil] at split
          subst split
          exact edges_end part trace
        | cons x xs =>
          rw [split] at trace found
          have before := edges_split trace part
          obtain ⟨ref, -⟩ := done.user
          have user : ParentUser z :=
            ⟨ref.selected, by rw [← Option.some_get ref.present]; exact ref.user⟩
          exact (found.first x (by simp) ⟨before ▸ user,
            before ▸ ((congrArg BitVec.toNat done.pc).trans c.returnPC),
            before ▸ congrArg BitVec.toNat (done.sp.trans c.returnSP)⟩).elim
      subst atZ
      exact keep.2
  have headerU : bytesAt u 0x5510e1 (replyHeader old.next) := by
    unfold bytesAt at header1 ⊢
    rw [replyHeader_size] at header1 ⊢
    rw [kept]
    exact header1
  exact ⟨old, k, r, _, m, atCall, phase, hasKeys, sealed, encoded_at headerU out encoded⟩

end ProvableZdr.Gate.Proof.Sub.SealSite
