import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestGuards
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.OpenReturnCut

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser X86 X86Proofs Census CallSetup CryptoBridge Sub.Kept

def Failed (h : List Edge) : Prop := ∃ next, (monAt installed h).session.phase = .sending fail next

/-- The return from the common GCM routine either follows a rejected frame or
restores the frame kind and data pointer with a successful authentication. -/
def Decision (h : List Edge) (s : KernelState) : Prop :=
  Failed h ∨ success s ∧ s.regValue .r14 = 0x4510c8 ∧
    ((s.regValue .r13).setWidth 32 = 6 → bytesAt s 0x4510c8 "END".toUTF8)

private theorem accepted_result {u : KernelState} {a : Input}
    (sz : a.body.size = if a.finish then 27 else 1048) (ok : a.accepted = true)
    (result : Receive.OpenReturn u 0x4510c8 a.keys.req (nonce (if a.finish then 1 else 0) a.index)
      (if a.finish then endAAD else reqAAD) (a.body.extract 8 a.body.size)) :
    success u ∧ (a.finish = true → bytesAt u 0x4510c8 "END".toUTF8) := by
  cases fin : a.finish
  · cases opened : Hpke.gcmOpen a.keys.req (nonce 0 a.index) reqAAD (a.body.extract 8 a.body.size) with
    | none =>
      simp [Input.accepted,fin,openReq,guard,opened,bind,Option.bind,failure,Alternative.failure] at ok
      split at ok <;> cases ok
    | some plain =>
      simp only [fin, Bool.false_eq_true,ite_false,Receive.OpenReturn,opened] at result
      exact ⟨result.1, by intro eq; contradiction⟩
  · have decoded : Hpke.gcmOpen a.keys.req (nonce 1 a.index) endAAD (a.body.extract 8 27) = some "END".toUTF8 := by
      simp [Input.accepted,fin,validEnd] at ok
      exact ok.2
    have size : a.body.size = 27 := by simpa [fin] using sz
    simp only [fin, ite_true, size, Receive.OpenReturn, decoded] at result
    exact ⟨result.1, fun _ => result.2⟩

theorem decisionAtReturn {h s w i u es v} (inv : Invariant installed h s w)
    (live : Control.LiveCrypto h s) (selected : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) (ip : u.RIP.toNat = 0x40125b)
    (ch : 0x401256 :: chain <+: callSites h)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) : Decision (h ++ [⟨s,.run i,u,es⟩]) u := by
  obtain ⟨cut⟩ := openCut (callPc := 0x401256) (retPc := 0x40125b) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) inv live selected step ip ch
  have addr : cut.call.before.RIP = 0x401256 := BitVec.eq_of_toNat_eq cut.pc
  have active := cryptoCall_selected cut.issued
  obtain ⟨a,mat,fields⟩ := atPrefix ⟨29, by decide⟩ cut.source active addr cut.caller
  cases accepted : a.accepted with
  | false => exact .inl ⟨_, cut.phase _ _ (mat.refused accepted)⟩
  | true =>
    have limits : 8 ≤ a.body.size ∧ a.body.size ≤ 1048 := by rw [mat.size]; split <;> decide
    have result := Receive.record_open_history (f := ⟨a.kind,a.body⟩) a.finish (cut.split ▸ after)
      cut.issued addr cut.first cut.returned Crypto.aesGcmCertificate Crypto.LateCalls.gcmOpen
      ⟨mat.keySize,mat.replySize,mat.key,mat.reply⟩ mat.body limits
      (nonceAt cut.source active mat.bound (fields.low (by decide)) (fields.high (by decide)))
      (congrArg BitVec.toNat (fields.regs .key (by decide) (by decide)))
      (congrArg BitVec.toNat (fields.regs .iv (by decide) (by decide)))
      (by
        have reg : cut.call.before.regValue .rdx = a.label := fields.regs .aad (by decide) (by decide)
        change (cut.call.before.regValue .rdx).toNat = _
        rw [reg,Input.label]
        cases a.finish <;> rfl)
      (congrArg BitVec.toNat (fields.regs .aadLen (by decide) (by decide)))
      (congrArg BitVec.toNat (fields.regs .data (by decide) (by decide)))
      (by
        have r9 : cut.call.before.regValue .r9 = a.lengthWord := fields.regs .dataLen (by decide) (by decide)
        change (cut.call.before.regValue .r9).toNat = a.body.size - 8
        rw [r9,mat.size,Input.lengthWord]
        cases a.finish <;> decide)
    obtain ⟨good, marker⟩ := accepted_result mat.size accepted result
    refine .inr ⟨good, (cut.saved .r14 (by decide)).trans (fields.regs .buffer (by decide) (by decide)), fun kind => marker ?_⟩
    have tag : u.regValue .r13 = BitVec.ofNat 64 a.kind.toNat :=
      (cut.saved .r13 (by decide)).trans (fields.regs .savedTag (by decide) (by decide))
    rw [tag,Input.kind] at kind
    cases fin : a.finish with
    | false => rw [fin] at kind; exact absurd kind (by decide)
    | true => rfl

end ProvableZdr.Gate.Proof.Pid1Entries.Request
