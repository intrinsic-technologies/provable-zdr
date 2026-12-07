import ProvableZdr.Gate.Proof.Sub.SealSite.SendKept
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMonitor
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Crypto.LateCallOfInv
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseZeroSrc
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOriginCore
import ProvableZdr.Gate.Proof.Sub.SealSite.SendHoldsSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.SessionKeysSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.SealWindowStack

/-! # The send window at a state with source facts

`frame_window` (`SendKept.lean`) takes its premises at every reachable state (`KeptHolds`,
`ReplyReturnOrigin`, …). Only `Invariant.sourceFacts` supplies facts in that form, and a step
lemma inside the history induction (`QuietRest.ParentWire.rep_window`) cannot use it. Such a
lemma has the source facts of its own history instead. `frame_window_src` is the same proof with
each premise in its `…At` form, a fact at a state with source facts. The proof applies each
premise at a prefix of the history through `src_prefix`.

Premise statements pinned here, with their suppliers:
* `KeptHoldsAt sendRow`, `KeptHoldsAt tailRow` (`sendHoldsAt`, `tailHoldsAt`, closed):
  `Row.holds_srcNP` for the two rows (`SendHoldsSrc.lean`).
* `ReturnOriginAt`, `NoFailExitAt` (`returnOriginAt`, `noFailExitAt`, closed):
  `Kept.reply_return_origin_src` / `Kept.reply_no_fail_exit_src`, the `reply_window` chain on the
  source facts (`ReplyOriginCore.lean`).
* `PlaintextAt` (`plaintextAt`, closed in `PlainSrc/Top.lean`, which imports this module):
  `Plain.replyPlaintext_of_childJoin` on the `InvSrc` mirror (`PlainSrc/`).
* `SessionKeysAt` (`sessionKeysAt`, closed): `session_keys_src`
  (`SessionKeysSrc.lean`), `session_keys` with the two NSM-reply site facts taken at the reply
  edge's source facts (`attestRequestSite_src`, `nsm_reply_enter_none_at`).
* `seal_origin_window_src`, `frame_at_return_src` (closed): `seal_origin_window_stack_on` and
  `frame_at_return` with the GCM-seal setup from `Crypto.LateCalls.gcmSealAt` (`sealOn`) and the
  register, nonce and header walks in their `_when` forms.

The REP write (`rep_window`) also needs three statements about this window:
* `rep_wake_src` (closed): the wake that enters the send, `release_sending`'s chain with
  `ZeroSrc.release_zero` (`ReleaseZeroSrc.lean`) and `WakeSrc.window_sleep`;
* `rep_raw_src` (closed, `Machine/Quiet/Uncovered/RepRawSrc.lean`): the stream is unchanged
  since the reply AES call, from `WakeSrc.window_sleeps` and `FrameRelease.tail_release`;
* `rep_tag_src` (closed, `TagStepSrc.lean`): the session tag at the write setup, from the walk at
  the REQ/END marker and `sendReply`'s spans. The keys and the counter are
  `RecordSrc.rep_keys_counter_src` (closed, `RecordKeysSrc.lean`): a byte row from the reply
  seal's CALL through the AES call to the write setup. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept

local macro "skInvAt" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.SealSite.SendKept ProvableZdr.Gate.Proof.Sub.SealSite.inv_at)
local macro "skInvAfter" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.SealSite.SendKept ProvableZdr.Gate.Proof.Sub.SealSite.inv_after)
local macro "skTailOff" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.SealSite.SendKept ProvableZdr.Gate.Proof.Sub.SealSite.tail_off_failExit)
local macro "skSendOff" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.SealSite.SendKept ProvableZdr.Gate.Proof.Sub.SealSite.send_off_call)
local macro "skTailInSend" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.SealSite.SendKept ProvableZdr.Gate.Proof.Sub.SealSite.tail_in_send)
local macro "afEdgesEnd" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.SealSite.AesFrame ProvableZdr.Gate.Proof.Sub.SealSite.edges_end)
local macro "afEdgesSplit" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.SealSite.AesFrame ProvableZdr.Gate.Proof.Sub.SealSite.edges_split)
local macro "skLastMain" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.SealSite.SendKept ProvableZdr.Gate.Proof.Sub.SealSite.last_main)

/-! ## Premise statements -/

/-- `KeptHolds` at a state with source facts. -/
def KeptHoldsAt (r : Row) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → r.Holds h s

/-- `ReplyReturnOrigin` at a state with source facts. -/
def ReturnOriginAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x400ecf → (s.regValue .rax).msb = false →
    ∃ pre call body, h = pre ++ call :: body ∧ Control.selected call.before ∧
      call.before.RIP = 0x40659f ∧ ∀ e ∈ body, enterSite e.before = none ∨ e.before.RIP = 0x400ecf

/-- `ReplyNoFailExit` at a state with source facts. -/
def NoFailExitAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x400ecf → (s.regValue .rax).msb = false → ∀ pre call body, h = pre ++ call :: body →
    Control.selected call.before → call.before.RIP = 0x40659f →
    (∀ e ∈ body, enterSite e.before = none ∨ e.before.RIP = 0x400ecf) →
    ∀ e ∈ body, Control.selected e.before → e.before.RIP ≠ 0x4057dd

/-- `ReplyPlaintext` at a state with source facts. -/
def PlaintextAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x40659f →
    ∃ keys r f m, (monAt installed h).session.phase = .waitingToReply keys w.next r f ∧
      sealRep keys w.next m = some f ∧ bytesAt s 0x5510f1 m

/-- `session_keys` at a state with source facts: a session waiting to reply holds the received
LOAD keys. -/
def SessionKeysAt : Prop :=
  ∀ {h s w keys i r f}, Invariant installed h s w → SourceFacts h s →
    (monAt installed h).session.phase = .waitingToReply keys i r f →
    HasKeys (rxAt installed h) keys

/-! ## Suppliers -/

/-- `sendRow` holds at a state with source facts (`SendSrc.send_holds_src`, `Row.holds_srcNP`). -/
theorem sendHoldsAt : KeptHoldsAt sendRow := fun inv src => SendSrc.send_holds_src inv src

/-- `tailRow` holds at a state with source facts (`SendSrc.tail_holds_src`). -/
theorem tailHoldsAt : KeptHoldsAt tailRow := fun inv src => SendSrc.tail_holds_src inv src

/-- `reply_return_origin` on the source facts (`Kept.reply_return_origin_src`). -/
theorem returnOriginAt : ReturnOriginAt :=
  fun inv src sel pc sign => reply_return_origin_src inv src sel pc sign

/-- `reply_no_fail_exit` on the source facts (`Kept.reply_no_fail_exit_src`). -/
theorem noFailExitAt : NoFailExitAt :=
  fun inv src sel pc sign => reply_no_fail_exit_src inv src sel pc sign

/-- `session_keys` on the source facts (`session_keys_src`). -/
theorem sessionKeysAt : SessionKeysAt :=
  fun inv src phase => session_keys_src inv src phase

/-! ## The reply AES call on the source facts -/

/-- The GCM-seal setup at every prefix of a history with source facts (`Crypto.LateCalls.gcmSealAt`
at the prefix's endpoint). -/
theorem sealOn {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Crypto.AtCallOn h Crypto.sealOp := by
  refine ⟨fun {pre rest} split => ?_, Crypto.contractOf .sealGcm⟩
  cases rest with
  | nil =>
    rw [List.append_nil] at split
    subst split
    exact Crypto.LateCalls.gcmSealAt inv src
  | cons x tail =>
    obtain ⟨c, invX⟩ := inv.prefix pre.length x (by simp [split])
    have invP : Invariant installed pre x.before c := by rw [split] at invX; simpa using invX
    have srcP : SourceFacts pre x.before := src_prefix src split
    intro e ret w' reach invE site call entry
    exact Crypto.LateCalls.gcmSealAt invP srcP reach invE site call entry

/-- `seal_origin_window` with the GCM-seal setup from the source facts. -/
theorem seal_origin_window_src {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (external : Control.LiveCrypto h s)
    (selected : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es)
    (pc : u.RIP.toNat = 0x4065a4) :
    ∃ pre call inside args, h = pre ++ call :: inside ∧
      Contracts.Reply.ReturnedSeal call (inside ++ [⟨s,.run i,u,es⟩]) u args ∧
      (∀ x ∈ inside, InWindow x.before) ∧
      CallSetup.callStack h = ⟨call, 5⟩ :: CallSetup.callStack pre :=
  seal_origin_window_stack_on inv external selected step pc (sealOn inv src)

/-- `Crypto.AtCall.resultOfHistory` from the setup at the CALL's prefix. -/
theorem result_of_setup (wrapper : CryptoBridge.Wrapper)
    {pre post : List Edge} {e : Edge} {ret t w}
    (setup : Crypto.SetupAt (Crypto.operation wrapper).2 pre)
    (contract : Crypto.Contract (Crypto.operation wrapper).2)
    (inv : Invariant installed (pre ++ e :: post) t w)
    (source : e.before.RIP.toNat ∈ (Crypto.operation wrapper).2.sites)
    (call : CryptoCall (Crypto.operation wrapper).2.image e ret)
    (entry : e.after.RIP.toNat = (Crypto.operation wrapper).2.entry)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = ret ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = ret ∧ reg t .rsp = reg e.before .rsp)
    (image : ImageCertificate (Crypto.operation wrapper).2.image)
    (args : (Crypto.operation wrapper).1) (seen : (Crypto.operation wrapper).2.observed e.after args) :
    (Crypto.operation wrapper).2.result e.after t args := by
  obtain ⟨_, prior, interval⟩ := crypto_interval_of_history inv call entry inside returned
  have caller := setup prior.reached prior source call entry
  obtain ⟨r, v, ready, valid, footprint⟩ := caller.2.2 args seen
  obtain ⟨_, _, run⟩ := contract.1 r args ready valid
  obtain ⟨c, same⟩ := image.onRam wrapper args r v rfl prior.reached prior.endpoint call entry
    caller.1 seen ready valid footprint run
  exact contract.2 prior.reached call interval args seen c (same.symm ▸ ready) (same.symm ▸ valid)

/-- `frame_at_return` on the source facts at the first return: the register, nonce and header
walks run over prefixes of the CALL's history (`_when`, `Q g := ∃ rest, pre = g ++ rest`), with
their transfers and machine invariants from `LateCalls.histFacts` and their source registers from
the source facts at the walk's start (`LateCalls.prefix_source`). The seal setup is
`LateCalls.gcmSealAt` (`sealOn`). -/
theorem frame_at_return_src (plain : PlaintextAt) (sessionKeys : SessionKeysAt)
    {pre call body u w args} (inv : Invariant installed (pre ++ call :: body) u w)
    (src : SourceFacts (pre ++ call :: body) u)
    (found : Contracts.Reply.ReturnedSeal call body u args) :
    ∃ old keys r f m, Invariant installed pre call.before old ∧
      (monAt installed pre).session.phase = .waitingToReply keys old.next r f ∧
      HasKeys (rxAt installed pre) keys ∧ sealRep keys old.next m = some f ∧
      bytesAt u 0x5510e1 f.encode := by
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  obtain ⟨old, atCall⟩ := inv.prefix pre.length call (by simp)
  rw [show (pre ++ call :: body).take pre.length = pre by simp] at atCall
  have srcC : SourceFacts pre call.before := src_prefix src rfl
  have sel : Control.selected call.before := CallSetup.active found.issued
  have pc : call.before.RIP = 0x40659f := BitVec.toNat_inj.mp found.caller
  obtain ⟨keys, r, f, m, phase, sealed, record⟩ := plain atCall srcC sel pc
  have hasKeys := sessionKeys atCall srcC phase
  obtain ⟨k, hk, slot, -, -, -⟩ := atCall.endpoint.memory.serving sel.1 (by simp [pc])
  have same : k = keys := by
    obtain ⟨kw, rest, l1⟩ := hk
    obtain ⟨kw', rest', l2⟩ := hasKeys
    exact congrArg (fun x => x.2.1) (Option.some.inj (l1.symm.trans l2))
  subst same
  -- The three walks to the call, over prefixes of `pre`.
  have q := Crypto.LateCalls.histFacts atCall srcC
  have pm : CallSetup.PastMachine pre := ⟨q.1, q.2.1⟩
  have back : ∀ {g : List Edge} {e : Edge}, (∃ rest, pre = (g ++ [e]) ++ rest) → ∃ rest, pre = g ++ rest :=
    fun {g e} ⟨rest, eq⟩ => ⟨e :: rest, eq.trans (by simp)⟩
  have past : ∀ {g : List Edge}, (∃ rest, pre = g ++ rest) → CallSetup.PastMachine g := by
    rintro g ⟨rest, eq⟩
    rw [eq] at pm
    exact CallSetup.PastMachine.trunc pm
  have regs := replySealRegisters_when (fun g => ∃ rest, pre = g ++ rest) back
    (fun {g _ _} qg iv => sealPath_incoming_on (past qg).1 (past qg).2 iv)
    (fun {g _ _} ⟨rest, eq⟩ prior on at0 => by
      have src' := Crypto.LateCalls.prefix_source atCall srcC eq prior (by rw [at0]; decide)
      exact sealSource_of_holds on at0 src'.extra.pid1Frames.2.2.2.2.1
        (KfSigkill.SealRestore.header prior src' on at0))
    ⟨[], by simp⟩ atCall sel pc
  have iv := replySealNonce_when (fun g => ∃ rest, pre = g ++ rest) back
    (fun {g _ _} qg iv => noncePath_incoming_on (past qg).1 (past qg).2 iv)
    (fun {g _ _} ⟨rest, eq⟩ prior on at0 => by
      have src' := Crypto.LateCalls.prefix_source atCall srcC eq prior (by rw [at0]; decide)
      exact nonceSource_of_holds on at0 src'.extra.pid1Frames.2.2.2.2.1)
    ⟨[], by simp⟩ atCall sel pc
  have header := replySealHeader_when (fun g => ∃ rest, pre = g ++ rest) back
    (fun {g _ _} qg iv => headerPath_incoming_on (past qg).1 (past qg).2 iv)
    (fun {g _ _} ⟨rest, eq⟩ prior on at0 => by
      have src' := Crypto.LateCalls.prefix_source atCall srcC eq prior (by rw [at0]; decide)
      exact headerSource_of_holds on at0 src'.extra.pid1Frames.2.2.2.2.1)
    ⟨[], by simp⟩ atCall sel pc
  have setup : Crypto.SetupAt Crypto.sealOp pre := (sealOn inv src).1 rfl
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
  obtain ⟨bs, sealedBs, -, out⟩ := result_of_setup .sealGcm setup (Crypto.contractOf .sealGcm) inv
    (by rw [found.caller]; decide) found.issued found.entry found.first found.returned
    Crypto.aesGcmCertificate args found.observed
  rw [keyEq, ivEq, aadEq, dataEq] at sealedBs
  obtain rfl : bs = ct := Option.some.inj (sealedBs.symm.trans gcm)
  rw [r8] at out
  -- The header survives the call: the push misses it, and so does every AES write.
  have header1 : bytesAt call.after 0x5510e1 (replyHeader old.next) :=
    CallSetup.call_preserves_buffer m0 found.issued (by rw [sp]; decide)
      (by rw [replyHeader_size]; decide) header
  obtain ⟨c⟩ := Crypto.invocationFrom .sealGcm (Crypto.SetupAt.toFrom setup _)
    (Crypto.contractOf .sealGcm) atCall.reached atCall (by rw [found.caller]; decide) found.issued
    found.entry Crypto.aesGcmCertificate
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
          exact afEdgesEnd part trace
        | cons x xs =>
          rw [split] at trace found
          have before := afEdgesSplit trace part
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

/-! ## The send window -/

/-- Copy of `SendKept`'s private `split_cases` (universe-polymorphic, so not reachable through
`privconst%`). -/
private theorem skSplit {a b c d : List Edge} {x y : Edge}
    (eq : a ++ x :: c = b ++ y :: d) :
    (∃ m, c = m ++ y :: d ∧ b = a ++ x :: m) ∨ (a = b ∧ x = y ∧ c = d) ∨
      (∃ m, d = m ++ x :: c ∧ a = b ++ y :: m) := by
  rcases List.append_eq_append_iff.mp eq with ⟨a', hb, hc⟩ | ⟨c', ha, hd⟩
  · cases a' with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq] at hb hc
      exact .inr (.inl ⟨hb.symm, hc.1, hc.2⟩)
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact .inl ⟨zs, rfl, hb⟩
  · cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq] at ha hd
      exact .inr (.inl ⟨ha, hd.1.symm, hd.2.symm⟩)
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact .inr (.inr ⟨zs, rfl, ha⟩)

private theorem capture_rip (s : KernelState) : (ThreadContext.capture s).RIP = s.RIP := rfl

private theorem here_capture {s : KernelState} (sel : Control.selected s) :
    Here s (ThreadContext.capture s) :=
  .inl (Control.activeContext sel.1 sel.2)

/-- The source facts just after an edge of the history. -/
theorem src_after {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s : KernelState} {w}
    (inv : Invariant installed (h0 ++ e0 :: rest) s w) (src : SourceFacts (h0 ++ e0 :: rest) s) :
    SourceFacts (h0 ++ [e0]) e0.after := by
  obtain ⟨-, path⟩ := CallSetup.last_segment (pre := h0) (e := e0) inv.reached
  cases path with
  | nil => exact src
  | @cons k d u es tail v step allow rest =>
    exact src_prefix src (pre := h0 ++ [e0]) (e := ⟨e0.after, d, u, es⟩) (tail := tail) (by simp)

/-- `frame_window` at a state with source facts. -/
theorem frame_window_src (send : KeptHoldsAt sendRow) (tail : KeptHoldsAt tailRow)
    (origin : ReturnOriginAt) (noFail : NoFailExitAt) (plain : PlaintextAt)
    (sessionKeys : SessionKeysAt)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (owner : siteAt h s = .reply) (here : Here s ctx) (on : ∃ p ∈ tailLive, onSpan h ctx p) :
    ∃ pre call inside e0 rest0 old keys r f m, SendWindow h s pre call inside e0 rest0 ∧
      Invariant installed pre call.before old ∧
      (monAt installed pre).session.phase = .waitingToReply keys old.next r f ∧
      HasKeys (rxAt installed pre) keys ∧ sealRep keys old.next m = some f ∧
      bytesAt s 0x5510e1 f.encode ∧ sendRow.Anchored (pre ++ call :: inside) e0 ∧
      (∀ a x b j, rest0 = a ++ x :: b → x.decision = .run j → Control.selected x.before →
        ¬ sendRow.Anchored (pre ++ call :: (inside ++ e0 :: a)) x) ∧
      wrapperChain <+: callSites pre ∧ ReleasePC.reached e0.before.RIP.toNat = false := by
  have onS : ∃ p ∈ sendRow.live, onSpan h ctx p := by
    obtain ⟨p, mem, onp⟩ := on
    exact ⟨p, skTailInSend mem, onp⟩
  obtain ⟨h0, e0, w0, rest0, i0, split0, inv0, run0, sel0, anch0, -, bytes0, stay0, last0⟩ :=
    send inv src ctx here onS
  subst split0
  have anchKeep := anch0
  rcases anch0 with ⟨reach0, p, mem, lo, hi, -⟩ | ⟨p, mem, pre, e, suf, im, ret, eq, cc, cs, onp, live, rip⟩
  · -- The failure exit: excluded.
    exfalso
    have pc0 : e0.before.RIP.toNat = 0x4057dd := by
      simp only [sendRow, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      simp only [capture_rip] at lo hi
      omega
    obtain ⟨h1, e1, w1, rest1, i1, split1, inv1, run1, sel1, anch1, -, -, stay1, last1⟩ :=
      tail inv src ctx here on
    have pc1 : e1.before.RIP = 0x400ecf := by
      rcases anch1 with ⟨-, q, memq, loq, hiq, -⟩ | ⟨q, memq, -⟩
      · simp only [tailRow, List.mem_cons, List.not_mem_nil, or_false] at memq
        subst memq
        simp only [capture_rip] at loq hiq
        exact BitVec.eq_of_toNat_eq (by simp; omega)
      · simp [tailRow] at memq
    rcases skSplit split1 with ⟨mid, restEq, h1Eq⟩ | ⟨-, same, -⟩ | ⟨mid, restEq, -⟩
    · -- e0 before e1: the last marker is a launch return after e0.
      subst h1Eq
      rw [split1] at owner on
      obtain ⟨a, y, b, eq1, selY, pcY, msbY⟩ := skLastMain owner here on sel1 pc1 stay1
      have restY : rest0 = (mid ++ a) ++ y :: b := by rw [restEq, eq1]; simp
      have hY : h0 ++ e0 :: rest0 = (h0 ++ e0 :: (mid ++ a)) ++ y :: b := by rw [restY]; simp
      have srcY := src_prefix src hY
      rw [hY] at inv
      obtain ⟨wy, invY⟩ := skInvAt inv
      obtain ⟨preC, call, bodyC, eqC, selC, pcC, clearC⟩ := origin invY srcY selY pcY msbY
      have never := noFail invY srcY selY pcY msbY preC call bodyC eqC selC pcC clearC
      rcases skSplit eqC with ⟨m', midEq, -⟩ | ⟨-, same, -⟩ | ⟨m', bodyEq, -⟩
      · obtain ⟨q, memq, loq, hiq, -⟩ := stay0 m' call (bodyC ++ y :: b)
          (by rw [restY, midEq]; simp) _ (here_capture selC) (by rw [capture_rip, pcC]; decide +kernel)
        rw [capture_rip, pcC] at loq hiq
        exact skSendOff memq loq hiq
      · rw [same, pcC] at pc0
        exact absurd pc0 (by decide)
      · exact never e0 (by rw [bodyEq]; simp) sel0 (BitVec.eq_of_toNat_eq pc0)
    · rw [same, pc1] at pc0
      exact absurd pc0 (by decide)
    · -- e1 before e0: PID 1 at 0x4057dd is off `tailRow`.
      obtain ⟨q, memq, loq, hiq, -⟩ := stay1 mid e0 rest0 restEq _ (here_capture sel0)
        (by rw [capture_rip]; exact reach0)
      rw [capture_rip, pc0] at loq hiq
      exact skTailOff memq loq hiq
  · -- The AES return.
    have pcE : e.before.RIP.toNat = 0x40659f := by
      simp only [sendRow, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      obtain ⟨lo, hi, -⟩ := onp
      simp only [capture_rip] at lo hi
      omega
    have retPC : ret = 0x4065a4 := by
      have listed := cc.call
      rw [pcE] at listed
      simp [ReleasePC.cryptoCalls] at listed
      exact listed.2
    subst retPC
    obtain ⟨b0, d0, a0, es0⟩ := e0
    change d0 = .run i0 at run0
    subst run0
    have step0 := (CallSetup.last_segment (pre := h0) (e := ⟨b0, .run i0, a0, es0⟩) inv.reached).1
    have pcA : a0.RIP.toNat = 0x4065a4 := by
      change a0.RIP = BitVec.ofNat 64 0x4065a4 at rip
      rw [rip]
      decide
    have src0 : SourceFacts h0 b0 := src_prefix src (pre := h0) (e := ⟨b0, .run i0, a0, es0⟩) rfl
    obtain ⟨preC, call, inside, args, eqC, found, window, stackC⟩ :=
      seal_origin_window_src inv0 src0 live sel0.1 step0 pcA
    -- the CALL's frame is the anchor's crypto frame, so the CALL runs under `wrapperChain`
    have chainC : wrapperChain <+: callSites preC := by
      have chainA : wrapperChain <+: callSites pre := by
        simp only [sendRow, List.mem_cons, List.not_mem_nil, or_false] at mem
        subst mem
        exact onp.2.2
      have stacks : CallSetup.callStack pre = CallSetup.callStack preC :=
        (List.cons.inj (cs.symm.trans stackC)).2
      have sites : callSites pre = callSites preC := by unfold callSites; rw [stacks]
      exact sites ▸ chainA
    have unreached : ReleasePC.reached b0.RIP.toNat = false :=
      (Census.LiveCryptoDF.liveCrypto_step_stack inv0 live sel0 step0).1
    obtain ⟨wA, invA⟩ := skInvAfter inv
    have srcA := src_after inv src
    rw [eqC, show (preC ++ call :: inside) ++ [⟨b0, .run i0, a0, es0⟩] =
      preC ++ call :: (inside ++ [⟨b0, .run i0, a0, es0⟩]) by simp] at invA srcA
    obtain ⟨old, keys, r, f, m, invC, phase, hasKeys, sealed, bytesA⟩ :=
      frame_at_return_src plain sessionKeys invA srcA found
    subst eqC
    refine ⟨preC, call, inside, ⟨b0, .run i0, a0, es0⟩, rest0, old, keys, r, f, m,
      ⟨by simp, BitVec.toNat_inj.mp found.caller, cryptoCall_selected found.issued, window, sel0,
        ⟨i0, rfl⟩, pcA, fun a x b eq ctx' hx reach => by
          simpa using stay0 a x b eq ctx' hx reach⟩, invC, phase, hasKeys, sealed, ?_,
      anchKeep, fun a x b j eq dj sx => by simpa using last0 a x b j eq dj sx, chainC, unreached⟩
    have size := Contracts.Wire.reply_write_length sealed
    refine bytesAt_of_same bytesA (by rw [size]; decide) fun k hk => ?_
    rw [size] at hk
    exact bytes0 _ ⟨(0x5510e1, 0x554722), by simp [sendRow, frameBytes], by simp, by simp; omega⟩

/-! ## The wake that enters the send -/

namespace WakeSrc

theorem reached_40659f : ReleasePC.reached 0x40659f = true := by decide +kernel

/-- The zero-result sleep of `ZeroSrc.release_zero` is in the window after the AES return (a copy of
`sleep_after_return`). -/
theorem sleep_after_return {h s pre call inside e0 rest0 pre' e post'}
    (win : SendWindow h s pre call inside e0 rest0) (split : h = pre' ++ e :: post')
    (hidden : Control.scrubContext e.before = none)
    (loop : ∀ x ∈ post', Control.selected x.before → ReleasePC.reached x.before.RIP.toNat = true →
      ZeroSrc.loopPC x.before.RIP.toNat = true) :
    ∃ a, rest0 = a ++ e :: post' := by
  have shown : ∀ {x : Edge}, Control.selected x.before → x ≠ e := by
    rintro x sel rfl
    rw [Control.activeContext sel.1 sel.2] at hidden
    cases hidden
  have eq := win.split.symm.trans split
  rcases List.append_eq_append_iff.mp eq with ⟨a', _, hrest⟩ | ⟨c', _, hpost⟩
  · rcases List.cons_eq_append_iff.mp hrest with ⟨_, h2⟩ | ⟨a'', _, h3⟩
    · exact absurd (List.cons.inj h2).1.symm (shown win.callSel)
    · rcases List.append_eq_append_iff.mp h3 with ⟨a3, _, h5⟩ | ⟨c3, h4, h5⟩
      · rcases List.cons_eq_append_iff.mp h5 with ⟨_, h6⟩ | ⟨a4, _, h7⟩
        · exact absurd (List.cons.inj h6).1.symm (shown win.retSel)
        · exact ⟨a4, h7⟩
      · rcases List.cons_eq_append_iff.mp h5 with ⟨_, h6⟩ | ⟨c4, hc, _⟩
        · exact absurd (List.cons.inj h6).1 (shown win.retSel)
        · subst hc
          exact absurd rfl (shown (win.window e (by rw [h4]; simp)).selected)
  · rcases List.cons_eq_append_iff.mp hpost with ⟨_, h2⟩ | ⟨as', _, h3⟩
    · exact absurd (List.cons.inj h2).1 (shown win.callSel)
    · exfalso
      have mem : call ∈ post' := by rw [h3]; simp
      have ip : call.before.RIP.toNat = 0x40659f := by rw [win.callPC]; rfl
      have l := loop call mem win.callSel (by rw [ip]; exact reached_40659f)
      rw [ip] at l
      exact absurd l (by decide)

/-- On `sendRow`'s spans the only measured SYSCALLs are the sleep and the write. -/
theorem send_rows_calls : Coverage.syscallRows.all (fun r =>
    !(sendRow.live ++ sendRow.anchors).any (fun p => decide (p.lo ≤ r.1) && decide (r.1 ≤ p.hi)) ||
      (r.1 == 0x400349 && r.2 == 230) || r.1 == 0x40016e) = true := by decide +kernel

theorem off_400170 : (sendRow.live ++ sendRow.anchors).all
    (fun p => !(decide (p.lo ≤ 0x400170) && decide (0x400170 ≤ p.hi))) = true := by decide +kernel

theorem reached_400170 : ReleasePC.reached 0x400170 = true := by decide +kernel

/-- A completed PID-1 call of an edge of the window that another edge of the window follows is a
`clock_nanosleep` (a copy of `window_sleep`, on the source facts). -/
theorem window_sleep {h s w pre call inside e0 rest0}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (win : SendWindow h s pre call inside e0 rest0)
    {a t : List Edge} {y : Edge} (eq : rest0 = a ++ y :: t) (more : t ≠ []) : SleepEdge y := by
  intro c call' pid
  cases hres : c.result with
  | none => exact .inl rfl
  | some n =>
    right
    obtain ⟨z, b, rfl⟩ : ∃ z b, t = z :: b := by
      cases t with
      | nil => exact (more rfl).elim
      | cons z b => exact ⟨z, b, rfl⟩
    have splitY : h = (pre ++ call :: (inside ++ e0 :: a)) ++ y :: z :: b := by
      rw [win.split, eq]; simp
    have splitZ : h = ((pre ++ call :: (inside ++ e0 :: a)) ++ [y]) ++ z :: b := by
      rw [splitY]; simp
    obtain ⟨_, invY⟩ := ZeroSrc.invSplit inv splitY
    obtain ⟨_, invZ⟩ := ZeroSrc.invSplit inv splitZ
    have srcY := src_prefix src splitY
    have srcZ := src_prefix src splitZ
    have reachY : Reached installed ((pre ++ call :: (inside ++ e0 :: a)) ++ y :: z :: b) s :=
      splitY ▸ inv.reached
    obtain ⟨stepY, nextY⟩ := Sub.Kept.after_edge reachY
    have zb : z.before = y.after := by
      rcases nextY with ⟨h0, _⟩ | ⟨x, post, e1, xb⟩
      · cases h0
      · obtain ⟨rfl, -⟩ := List.cons.inj e1
        exact xb
    obtain ⟨task, entry, pc, found, carries, ret, row, here, rip⟩ :=
      call_site_of_machine srcY.machine call' pid
    have reached := List.all_eq_true.mp ZeroSrc.rows_reached _ row
    dsimp only at reached
    obtain ⟨p, pm, lo, hi, _⟩ := win.stay a y (z :: b) eq _ here (by rw [rip]; exact reached)
    rw [rip] at lo hi
    have cls := List.all_eq_true.mp send_rows_calls _ row
    have onSpans : (sendRow.live ++ sendRow.anchors).any
        (fun p => decide (p.lo ≤ pc.toNat) && decide (pc.toNat ≤ p.hi)) = true :=
      List.any_eq_true.mpr ⟨p, pm, by simp [lo, hi]⟩
    dsimp only at cls
    rw [onSpans] at cls
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at cls
    rcases cls with ⟨_, nr⟩ | write
    · exact nr
    · exfalso
      have invA : Invariant installed ((pre ++ call :: (inside ++ e0 :: a)) ++ [y]) y.after _ :=
        zb ▸ invZ
      have srcA : SourceFacts ((pre ++ call :: (inside ++ e0 :: a)) ++ [y]) y.after := zb ▸ srcZ
      obtain ⟨ctx, task', entry', shown, found', carries', crip⟩ :=
        ZeroSrc.completion_shown invY srcY invA srcA stepY call' pid hres
      cases Option.some.inj (found.symm.trans found')
      cases carries_inj carries carries'
      have pcEq : pc = 0x40016e := BitVec.eq_of_toNat_eq write
      have r170 : ctx.RIP.toNat = 0x400170 := by rw [crip, ret, pcEq]; rfl
      obtain ⟨p', pm', onp'⟩ := win.stay (a ++ [y]) z b (by rw [eq]; simp) ctx
        (.inl (zb ▸ shown)) (by rw [r170]; exact reached_400170)
      exact Sub.Kept.not_on_of_all off_400170 r170 ⟨p', pm', onp'⟩

/-- The window's edges, at the write setup `0x400f76`: `rest0` ends with the zero-result sleep
`e` and the edges after it. Up to `e` every PID-1 completion is a sleep; after it, PID 1 completes
no call. -/
theorem window_edges {h s w pre call inside e0 rest0}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76)
    (win : SendWindow h s pre call inside e0 rest0) :
    ∃ a e post' c, rest0 = a ++ e :: post' ∧ e.call = some c ∧ c.tid = pid1 ∧ c.nr = 230 ∧
      c.result = some 0 ∧ (∀ y ∈ call :: (inside ++ e0 :: a), SleepEdge y) ∧
      (∀ y ∈ post', QuietEdge y) := by
  obtain ⟨pre', e, post', c, split, callE, pidE, nrE, zero, hidden, noCall, loop⟩ :=
    ZeroSrc.release_zero inv src sel pc
  obtain ⟨a, restEq⟩ := sleep_after_return win split hidden loop
  have shownSleep : ∀ {y : Edge}, Control.selected y.before → SleepEdge y := fun sel c hc tid =>
    absurd tid (ZeroSrc.no_call_of_shown (Control.activeContext sel.1 sel.2) hc)
  have sleeps : ∀ y ∈ call :: (inside ++ e0 :: a), SleepEdge y := by
    intro y mem
    simp only [List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | inY | rfl | aY
    · exact shownSleep win.callSel
    · exact shownSleep (win.window y inY).selected
    · exact shownSleep win.retSel
    · obtain ⟨a1, a2, rfl⟩ := List.append_of_mem aY
      exact window_sleep inv src win (a := a1) (t := a2 ++ e :: post') (by rw [restEq]; simp)
        (by simp)
  exact ⟨a, e, post', c, restEq, callE, pidE, nrE, zero, sleeps,
    fun y mem c hc tid => absurd tid (noCall y mem c hc)⟩

/-- Every edge of the window is a sleep edge. -/
theorem window_sleeps {h s w pre call inside e0 rest0}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76)
    (win : SendWindow h s pre call inside e0 rest0) :
    ∀ y ∈ call :: (inside ++ e0 :: rest0), SleepEdge y := by
  obtain ⟨a, e, post', c, restEq, callE, -, nrE, -, sleeps, quiet⟩ := window_edges inv src sel pc win
  intro y mem
  have where_ : y ∈ call :: (inside ++ e0 :: a) ∨ y = e ∨ y ∈ post' := by
    rw [restEq, show call :: (inside ++ e0 :: (a ++ e :: post')) =
      (call :: (inside ++ e0 :: a)) ++ e :: post' by simp] at mem
    rcases List.mem_append.mp mem with m | m
    · exact .inl m
    · exact .inr (List.mem_cons.mp m)
  rcases where_ with m | rfl | m
  · exact sleeps y m
  · intro c' hc _
    rw [callE] at hc
    cases hc
    exact .inr nrE
  · intro c' hc tid
    exact .inl (quiet y m c' hc tid)

end WakeSrc

/-- The wake that enters the send. At the write setup `0x400f76`, the session sends the frame it
waited to send at the last reply AES call, and continues with the next serving state. This is
`release_sending`'s chain (`release_zero`, `sleep_after_return`, `window_sleep`,
`release_window_sleep`) on the source facts. -/
theorem rep_wake_src {h s w pre call inside e0 rest0 keys j r f}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76)
    (win : SendWindow h s pre call inside e0 rest0)
    (waiting : (monAt installed pre).session.phase = .waitingToReply keys j r f) :
    (monAt installed h).session.phase = .sending f (wakeNext keys j) := by
  obtain ⟨a, e, post', c, restEq, callE, pidE, nrE, zero, sleeps, quiet⟩ :=
    WakeSrc.window_edges inv src sel pc win
  have hEq : h = pre ++ (call :: (inside ++ e0 :: a)) ++ e :: post' := by
    rw [win.split, restEq]; simp
  have valid : (monAt installed (pre ++ (call :: (inside ++ e0 :: a)) ++ e :: post')).valid = true :=
    hEq ▸ inv.endpoint.monitor
  have phase := release_window_sleep waiting sleeps callE pidE nrE zero quiet valid
  rw [← hEq] at phase
  exact phase

end ProvableZdr.Gate.Proof.Sub.SealSite
