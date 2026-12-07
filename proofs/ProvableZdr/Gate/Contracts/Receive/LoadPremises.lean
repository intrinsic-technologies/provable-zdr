import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor

/-! The LOAD site's own named obligations and the entry fact it takes from the
readFrame site. Their statements need only the invariant and the frozen monitor. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Crypto chain and LOAD dispatch: at the CALL of the creating open, the
monitor holds the keys LOAD derived and stored, and they are the spec's `loadKeys`. -/
def LoadOutcome : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400fdc →
    ∃ kw keys, (monAt installed h).session.phase = .creating kw keys ∧ kw.size = 16 ∧
      keysAt s keys ∧ bytesAt s 0x4510a0 kw ∧
      (∃ rest, loadKeys (rxAt installed h) = some (kw,keys,rest)) ∧ w.ready = false ∧ w.next = 0

/-- From LOAD's crypto chain, and from the create result: at each jump from LOAD to
the FAIL header 0x40114b (JS at 0x400fd6 with SF set, JA at 0x400fed with CF and ZF clear), the
monitor is sending FAIL and then pauses. -/
def LoadFailReady : Prop :=
  ∀ {h s w}, Invariant installed h s w → gateUser s →
    (s.RIP = 0x400fd6 ∧ s.RFLAGS.getLsbD 7 = true) ∨
      (s.RIP = 0x400fed ∧ s.RFLAGS.getLsbD 0 = false ∧ s.RFLAGS.getLsbD 6 = false) →
    (monAt installed h).session.phase = .sending fail .paused

/-- The readFrame premise, with `AttestedKey`: at LOAD's entry the gate holds the key and the LOAD
body, the monitor's phase is the outcome of `openLoad` on them, the monitor's LOAD key is `sk`,
the NSM document has been received, the cursor is the record's, and the key the gate holds is
the session secret `sk`. -/
def LoadEntry : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400fb8 →
    ∃ key body, key.size = 32 ∧ body.size = 97 ∧ bytesAt s 0x451040 key ∧ bytesAt s 0x4510c0 body ∧
      (monAt installed h).session.phase =
        (match openLoad key body with
         | some (kw, keys) => .creating kw keys
         | none => .sending fail .paused) ∧
      (∀ k, HistKey installed h k → sk (rxAt installed h) = some k) ∧
      (∃ raw d, (rxAt installed h).nsm.head? = some raw ∧ document raw = some d) ∧
      w.ready = false ∧ w.next = 0 ∧ sk (rxAt installed h) = some key

/-- LOAD's crypto chain: at the creating open's CALL, the history runs back to LOAD's
entry with no change to the monitor's session, the received inputs or the cursor, and the gate's
own `openLoad` on the entry's key and body succeeded with its results stored. -/
def LoadCrypto : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400fdc →
    ∃ pre x mid key body cursor, h = pre ++ x :: mid ∧ Invariant installed pre x.before cursor ∧
      Control.selected x.before ∧ x.before.RIP = 0x400fb8 ∧ key.size = 32 ∧ body.size = 97 ∧
      bytesAt x.before 0x451040 key ∧ bytesAt x.before 0x4510c0 body ∧
      (∀ j, (monAt installed (pre ++ (x :: mid).take j)).session = (monAt installed pre).session) ∧
      rxAt installed h = rxAt installed pre ∧ (cursor.ready = false ∧ cursor.next = 0 →
        w.ready = false ∧ w.next = 0) ∧
      ∃ kw keys, openLoad key body = some (kw, keys) ∧ kw.size = 16 ∧ keysAt s keys ∧
        bytesAt s 0x4510a0 kw

end ProvableZdr.Gate.Proof.Receive
