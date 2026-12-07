import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplyIndex
import ProvableZdr.Gate.Proof.Machine.Cut.CursorUnique
import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReplySite
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKeptSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Top
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.RepRawSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.RecordKeysSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.TagStepSrc

/-! # The REP write from its send window

`rep_authorized` gives the reservation and the continuation record at the REP write `0x400f7d`,
the REP clause of `frame_authorized` (`ParentFrameEvidence.lean`). `rep_of_window` derives both
from the send window. The cursor is the anchor's, so its counter is the index the session waited to
reply to, and a terminal REP keeps the exhausted counter. The window is
`rep_window`. Its supplier is `frame_window` (`SendKept.lean`) with its premises moved onto
`SourceFacts`, together with the wake that enters the send and the `sendRow` byte rows from the
reply AES call. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The received inputs keep their keys along a longer history. -/
private theorem hasKeys_suffix {h0 : List Edge} (tail : List Edge) {k : Keys}
    (keys : HasKeys (rxAt installed h0) k) : HasKeys (rxAt installed (h0 ++ tail)) k := by
  obtain ⟨kw, rest, loaded⟩ := keys
  obtain ⟨fr, dr, ns⟩ := Contracts.Reply.received_prefix installed h0 tail
  obtain ⟨extra, eq⟩ := fr
  exact ⟨kw, rest ++ extra, Contracts.Reply.loadKeys_extends loaded eq.symm dr ns⟩

/-- The REP write from its window. The cursor is the anchor's, because no session byte moved
since. At the anchor the session waited to reply to request `j` of a serving state, so the
counter is `j` and READY is reserved. The frame reserves nonce `j`. The continuation is the
next serving state, or for `j + 1 = 2^64` the pause with the exhausted counter still stored. -/
theorem rep_of_window {h s w u f next} (inv : Invariant installed h s w)
    {pre suf s0 old keys j r} (split : h = pre ++ suf) (inv0 : Invariant installed pre s0 old)
    (anchor : (monAt installed pre).session.phase = .waitingToReply keys j r f)
    (keys0 : HasKeys (rxAt installed pre) keys)
    (raw : rawAt installed h = rawAt installed pre)
    (cont : next = if j + 1 == 2^64 then .paused else .ready keys (j + 1))
    (tag : bytesAt u 0x5510e0 (octets [3])) («slots» : keysAt u keys)
    (counter : bytesAt u 0x5510d0 (littleBytes 8 j)) :
    ∃ b c, Reserve (rxAt installed h) w.ready w.next f b c ∧ SendRecord u (rxAt installed h) f next w := by
  subst split
  have same : w = old := Cut.cursor_of_suffix inv0 inv (congrArg records raw) raw
  subst same
  have index : w.next = j := by
    rcases inv0.index.next j (by rw [anchor]; rfl) with eq | ⟨g, nx, other, -, -⟩
    · exact eq
    · rw [anchor] at other; cases other
  have ready : w.ready = true := inv0.index.ready (.inl (by rw [anchor]; trivial))
  obtain ⟨plain, sealed⟩ : ∃ plain, sealRep keys j plain = some f := by
    have p := Pid1Entries.Reply.prov_monAt pre
    rw [anchor] at p
    exact p
  have bound : j < 2^64 := (reply_wire sealed).1
  have kind : f.kind = 0x82 := Contracts.Attempt.sealRep_kind sealed
  have held : HasKeys (rxAt installed (pre ++ suf)) keys := hasKeys_suffix suf keys0
  refine ⟨true, j + 1, by rw [ready, index]; exact .reply held sealed, ?_⟩
  subst cont
  by_cases limit : (j + 1 == 2^64) = true
  · -- A terminal REP: the counter it exhausted is still stored.
    rw [ite_eq_left_of_eq_true _ _ (eq_true limit)]
    intro _
    rw [index]
    exact ⟨counter, beq_iff_eq.mp limit⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false limit)]
    show (if f.kind = 0x82 then RecordMemory u (rxAt installed (pre ++ suf)) (.ready keys w.next) true w.next ∧
      j + 1 = w.next + 1 else RecordMemory u (rxAt installed (pre ++ suf)) (.ready keys (j + 1)) true (j + 1))
    rw [ite_eq_left_of_eq_true _ _ (eq_true kind), index]
    exact ⟨(⟨tag, held, «slots», counter, bound, rfl, rfl⟩ : bytesAt u 0x5510e0 (octets [3]) ∧
      HasKeys (rxAt installed (pre ++ suf)) keys ∧ keysAt u keys ∧ bytesAt u 0x5510d0 (littleBytes 8 j) ∧
      j < 2^64 ∧ true = true ∧ j = j), rfl⟩

/-- Send-window premise (discharged via `frame_window` in `SendKept.lean` on `SourceFacts`,
the wake that enters the send, and the `sendRow` byte rows from the reply AES call):
at the REP write `0x400f7d` there is an anchor where the session waited to reply with the frame it
now sends, under keys the received inputs carry. No session byte moved since the anchor, and the
send continues from that wait. PID 1's record still holds the serving tag, the keys and the wait's
index. -/
theorem rep_window {h s w i u es f next} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : u.RIP.toNat = ReleasePC.replyWrite)
    (phase : (monAt installed h).session.phase = .sending f next) :
    ∃ pre suf s0 old keys j r, h = pre ++ suf ∧ Invariant installed pre s0 old ∧
      (monAt installed pre).session.phase = .waitingToReply keys j r f ∧
      HasKeys (rxAt installed pre) keys ∧ rawAt installed h = rawAt installed pre ∧
      next = (if j + 1 == 2^64 then .paused else .ready keys (j + 1)) ∧
      bytesAt u 0x5510e0 (octets [3]) ∧ keysAt u keys ∧ bytesAt u 0x5510d0 (littleBytes 8 j) := by
  -- PID 1 steps from the write setup 0x400f76, which writes no memory.
  have target : u.RIP.toNat ∈ [0x400f7d] := List.mem_singleton.mpr pc
  have from_ := gate_sources [0x400f76] [0x400f7d] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) inv src sel run on target
  have pcS : s.RIP = 0x400f76 := BitVec.eq_of_toNat_eq (List.mem_singleton.mp from_)
  have owner := rep_frame_site inv src sel pcS
  obtain ⟨-, ext⟩ := Pid1Entries.plain Census.F400980P2.row400f76 inv.endpoint.refined.machine sel pcS
    run (fun _ => rfl)
  have keep : ∀ (a : Nat) (b : ByteArray), bytesAt s a b → bytesAt u a b := by
    intro a b hb
    unfold bytesAt at hb ⊢
    have same : memory u pid1 a b.size = memory s pid1 a b.size := by simp only [memory, ext]
    rw [same]
    exact hb
  -- The send window from the last reply AES call.
  have onT : ∃ p ∈ Sub.SealSite.tailLive, Sub.Kept.onSpan h (LinuxUser.Machine.ThreadContext.capture s) p :=
    ⟨⟨0x400ed2, 0x400f7d, []⟩, by simp [Sub.SealSite.tailLive],
      by show 0x400ed2 ≤ s.RIP.toNat; rw [pcS]; decide,
      by show s.RIP.toNat ≤ 0x400f7d; rw [pcS]; decide, List.nil_prefix⟩
  obtain ⟨pre, call, inside, e0, rest0, old, keys, r, f', m, win, invC, waiting, hasKeys, -, -, -,
      noAnch, chain, unreached⟩ :=
    Sub.SealSite.frame_window_src Sub.SealSite.sendHoldsAt Sub.SealSite.tailHoldsAt
      Sub.SealSite.returnOriginAt Sub.SealSite.noFailExitAt Sub.SealSite.plaintextAt
      Sub.SealSite.sessionKeysAt inv src owner (.inl (Control.activeContext sel.1 sel.2)) onT
  -- The wake sent the frame of the wait and continues with the next serving state.
  have sending := Sub.SealSite.rep_wake_src inv src sel pcS win waiting
  rw [phase] at sending
  obtain ⟨rfl, rfl⟩ := Phase.sending.inj sending
  -- The keys and the counter at the AES call (`MachineCuts.serving`), kept to the write setup.
  obtain ⟨k, hk, «slots», -, -, counter⟩ :=
    invC.endpoint.memory.serving win.callSel.1 (by simp [win.callPC])
  have same : k = keys := by
    obtain ⟨kw, rest, l1⟩ := hk
    obtain ⟨kw', rest', l2⟩ := hasKeys
    exact congrArg (fun x => x.2.1) (Option.some.inj (l1.symm.trans l2))
  subst same
  obtain ⟨slotsS, counterS⟩ := Sub.SealSite.RecordSrc.rep_keys_counter_src inv src sel pcS win invC
    noAnch chain unreached «slots» counter
  have tag := Sub.SealSite.rep_tag_src inv src sel pcS
  exact ⟨pre, _, call.before, old, _, old.next, r, win.split, invC, waiting, hasKeys,
    rep_raw_src inv src sel pcS run on (by rw [pc]; decide +kernel) win waiting, rfl, keep _ _ tag,
    ⟨slotsS.1, slotsS.2.1, keep _ _ slotsS.2.2.1, keep _ _ slotsS.2.2.2⟩, keep _ _ counterS⟩

/-- The REP write `0x400f7d` reserves the cursor's nonce. The record holds the next serving state,
or for a terminal REP the exhausted counter. -/
theorem rep_authorized {h s w i u es f next} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : u.RIP.toNat = ReleasePC.replyWrite)
    (phase : (monAt installed h).session.phase = .sending f next) :
    ∃ b j, Reserve (rxAt installed h) w.ready w.next f b j ∧ SendRecord u (rxAt installed h) f next w := by
  obtain ⟨pre, suf, s0, old, keys, j, r, split, inv0, anchor, keys0, raw, cont, tag, «slots», counter⟩ :=
    rep_window inv src hist sel run quiet cut on pc phase
  exact rep_of_window inv split inv0 anchor keys0 raw cont tag «slots» counter

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
