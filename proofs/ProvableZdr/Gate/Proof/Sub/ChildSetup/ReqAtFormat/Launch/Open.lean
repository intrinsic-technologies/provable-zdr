import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Fields
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Cut
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Crypto

/-! # The GCM open's return for the REQ/END record, with the plaintext

Source-local counterpart of `Request.decisionAtReturn` (`RequestOpen.lean`, above
the history induction). At the return `0x40125b` of the open called at `0x401256` under the record
caller, `openedAtReturn` gives the record PID 1 passed to the call, the session's account of it
(`Started`) carried over the call's quiet interval, and for a REQ record the open's result
(`Receive.OpenReturn`): the launch header needs the whole plaintext and the request it is. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser X86 X86Proofs Census CallSetup CryptoBridge Sub.Kept
open Pid1Entries.Request (chain)

/-- The return from the GCM open at `0x401256` under the record caller: the record PID 1 passed
to the call, the session's account of it at the return, and for a REQ record the open's result. -/
theorem openedAtReturn {h s w i u es v} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (live : Control.LiveCrypto h s) (selected : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) (ip : u.RIP.toNat = 0x40125b)
    (ch : 0x401256 :: chain <+: callSites h)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) :
    ∃ a : Input, Started a (h ++ [⟨s,.run i,u,es⟩]) ∧
      (a.finish = false → Receive.OpenReturn u 0x4510c8 a.keys.req (nonce 0 a.index) reqAAD
        (a.body.extract 8 a.body.size)) := by
  obtain ⟨pre, call, post, _, split, source, srcCall, issued, callPc, caller, first, returned,
    quiet⟩ := openCut (callPc := 0x401256) (retPc := 0x40125b) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) inv src live selected step ip ch
  have addr : call.before.RIP = 0x401256 := BitVec.eq_of_toNat_eq callPc
  have active := cryptoCall_selected issued
  obtain ⟨a, m, fields⟩ := recordAtPrefix ⟨29, by decide⟩ source srcCall active addr caller
  have mat := m.mat
  have limits : 8 ≤ a.body.size ∧ a.body.size ≤ 1048 := by rw [mat.size]; split <;> decide
  have result := recordOpen (f := ⟨a.kind,a.body⟩) a.finish (split ▸ after)
    issued addr first returned (srcCall.machine.pid1Ctx.df active)
    ⟨mat.keySize,mat.replySize,mat.key,mat.reply⟩ mat.body limits
    (nonceAt source active mat.bound (fields.low (by decide)) (fields.high (by decide)))
    (congrArg BitVec.toNat (fields.regs .key (by decide) (by decide)))
    (congrArg BitVec.toNat (fields.regs .iv (by decide) (by decide)))
    (by
      have reg : call.before.regValue .rdx = a.label := fields.regs .aad (by decide) (by decide)
      change (call.before.regValue .rdx).toNat = _
      rw [reg,Input.label]
      cases a.finish <;> rfl)
    (congrArg BitVec.toNat (fields.regs .aadLen (by decide) (by decide)))
    (congrArg BitVec.toNat (fields.regs .data (by decide) (by decide)))
    (by
      have r9 : call.before.regValue .r9 = a.lengthWord :=
        fields.regs .dataLen (by decide) (by decide)
      change (call.before.regValue .r9).toNat = a.body.size - 8
      rw [r9,mat.size,Input.lengthWord]
      cases a.finish <;> decide)
  refine ⟨a, ?_, fun fin => ?_⟩
  · rw [split]
    exact m.started.keep _ quiet
  · simpa only [fin, Bool.false_eq_true, ↓reduceIte] using result

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
