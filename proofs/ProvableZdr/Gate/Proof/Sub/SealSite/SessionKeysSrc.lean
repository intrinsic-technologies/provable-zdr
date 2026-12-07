import ProvableZdr.Gate.Contracts.Reply.LoadKey
import ProvableZdr.Gate.Proof.AttestNsmReplyCore
import ProvableZdr.Gate.Proof.Sub.Port.AttestDrawSite
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.MainStack
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SiteCaller
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOriginCore
import ProvableZdr.Gate.Proof.Sub.SealSite.AesFrame

/-! # The session's keys at a state with source facts

`session_keys` (`AesFrame.lean`) on the source facts: a session waiting to reply holds the received
LOAD keys. The two site premises of `Contracts.Reply.load_key_link_of` are needed only at the
NSM-reply edge, which is an edge of the history, so the source facts at its source
(`src_prefix`) supply them:

* `nsm_reply_enter_none_at` (`AttestNsmReplyCore.lean`): no site marker after the reply, from the
  machine invariant at the edge's source;
* `attestRequestSite_src`: the reply edge starts at the ATTEST site. It is `attestRequestSite`
  (`AttestRequestSite.lean`) with the row from `Row.holds_regs_src` and the draw-site invariant
  from `AttestDrawSite.drawSiteInv_when` on the source facts.

No reached-state premise is used. -/

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- `load_key_link_of` with the two site facts asked only at the NSM-reply edge of the trace. -/
theorem load_key_link_at {tr : Trace} {last w} (inv : Invariant installed tr.edges last w)
    (sites : ∀ {pre e post v}, tr.edges = pre ++ e :: post → Invariant installed pre e.before v →
      Engine.step P e.before e.decision = .next e.after e.events → (installed.nsm.observe e).2 ≠ [] →
      enterSite e.after = none ∧ siteAt pre e.before = .attest)
    {i : Nat} {q : Attempt} (idx : (monitor installed tr).attempts[i]? = some q) : LoadKeyLink tr := by
  have pos : 0 < (cutMon tr.edges).attempts.size := by
    rw [← monitor_eq]; have := (Array.getElem?_eq_some_iff.mp idx).1; omega
  obtain ⟨pre, e, post, sk, raw, doc, split, one, hdoc, before, after⟩ : Leaves tr.edges := by
    rcases leaveInv_all tr.edges with ⟨_, z⟩ | ⟨_, z⟩ | l
    · omega
    · omega
    · exact l
  have hr : (installed.nsm.observe e).2 ≠ [] := by rw [one]; simp
  have reach : Reached installed (pre ++ e :: post) last := split ▸ inv.reached
  have stepE := (CallSetup.last_segment reach).1
  obtain ⟨v, invPre⟩ : ∃ v, Invariant installed pre e.before v := by
    obtain ⟨v, src⟩ := inv.prefix pre.length e (by simp [split])
    exact ⟨v, by simpa [split] using src⟩
  obtain ⟨v', invAfter⟩ := after_edge inv split
  have siteAfter : siteAt (pre ++ [e]) e.after = .attest := by
    obtain ⟨none, before⟩ := sites split invPre stepE hr
    simp only [siteAt, none, Option.getD_none, List.foldl_append, List.foldl_cons, List.foldl_nil] at before ⊢
    exact before
  have key := (invAfter.endpoint.refined.wire (by simp)).attested sk (by rw [siteAfter]; simp)
    (.inr ⟨_, after⟩)
  have skRx : Spec.Gate.sk (received installed tr) = some sk := by
    rw [received_eq, split]
    obtain ⟨_, draws, _⟩ := received_prefix installed (pre ++ [e]) post
    exact sk_extends (by simpa using draws) key.derived
  have docRx : ∃ raw d, (received installed tr).nsm.head? = some raw ∧ document raw = some d := by
    refine ⟨raw, doc, ?_, hdoc⟩
    rw [received_eq, nsm_replies_single split one inv.endpoint.nsm]
    rfl
  intro pre' tail sk' split' held
  refine ⟨?_, docRx⟩
  rw [skRx]
  congr 1
  have earlyPre : Early (cutMon pre).session.phase := by rw [before]; exact .inr rfl
  have lateAfter : ¬ Early (cutMon (pre ++ [e])).session.phase := by
    rw [after]; simp [Early, cls]
  rw [split] at split'
  rcases List.append_eq_append_iff.mp split'.symm with ⟨a', hpre, _⟩ | ⟨c', hpre', hc⟩
  · subst hpre
    have early' := early_before a' earlyPre
    have b : base (cutMon pre').session.phase = .nsm sk' := by
      rcases held with k | b
      · rw [early_keyOf early'] at k; cases k
      · exact b
    have := cuts_nsm a' b earlyPre
    rw [before] at this
    cases this; rfl
  · cases c' with
    | nil =>
      simp at hpre'; subst hpre'
      have b : base (cutMon pre').session.phase = .nsm sk' := by
        rcases held with k | b
        · rw [early_keyOf earlyPre] at k; cases k
        · exact b
      rw [before] at b; cases b; rfl
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨hx, _⟩ := hc
      subst hx
      have hp : pre' = (pre ++ [e]) ++ c'' := by simp [hpre']
      subst hp
      have late := cuts_late c'' lateAfter
      have k : keyOf (cutMon ((pre ++ [e]) ++ c'')).session.phase = some sk' := by
        rcases held with k | b
        · exact k
        · exact absurd (.inr (cls_of_base_nsm b)) late
      have := cuts_key_back c'' lateAfter k
      rw [after] at this
      simp [keyOf] at this
      exact this

end ProvableZdr.Gate.Contracts.Reply

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept
open ProvableZdr.Gate.Contracts.Reply (cls cutMon monK)

/-- The CBOR string encoder and its calls to the header encoder and memcpy. -/
private def encoderSpans (start last header copy : Nat) (call : Nat) : List Span :=
  [⟨start, last, [call]⟩, ⟨0x406410, 0x406516, [header, call]⟩,
    ⟨0x4067f0, 0x40681e, [copy, call]⟩]

/-- The path from the attest draw loop through the document request encoder to the ioctl
(`AttestRequestSite.lean`). -/
private def ioctlRow : Row where
  anchors := [.at 0x401db1]
  live := [⟨0x4000e0, 0x4000f6, []⟩, ⟨0x402d20, 0x402efc, []⟩,
    ⟨0x4067f0, 0x40681e, [0x402d35]⟩, ⟨0x4066d0, 0x406714, [0x402d90]⟩] ++
    [0x402df9, 0x402e47, 0x402e89].flatMap (encoderSpans 0x4063b0 0x406407 0x4063c6 0x4063f0) ++
    [0x402e68, 0x402eab].flatMap (encoderSpans 0x406520 0x406577 0x406536 0x406560)

private theorem ioctl_closed : ioctlRow.closed = true := by decide +kernel

private theorem fold_unmarked {xs : List Edge} (quiet : ∀ x ∈ xs, enterSite x.before = none) (init : Site) :
    xs.foldl (fun site e => (enterSite e.before).getD site) init = init := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simpa only [List.foldl_cons, quiet x List.mem_cons_self, Option.getD_none] using
      ih (fun y mem => quiet y (List.mem_cons_of_mem _ mem))

/-- The draw-site invariant at a state with source facts. -/
theorem drawSiteInv_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    AttestDrawSite.DrawSiteInv h s :=
  AttestDrawSite.drawSiteInv_when
    ⟨Pid1Phase.handler_kept, Pid1Phase.exit_kept, Pid1Phase.exec_kept,
      Pid1Phase.start_kept, Pid1Phase.resume_kept⟩
    (Q := fun h s => SourceFacts h s) (fun src split => src_prefix src split)
    (fun src => src.machine) (fun src => Pid1Entries.switchAt_of_src src)
    (fun src => Pid1Entries.liveFramesAt_of_src src) (fun src => Pid1Entries.retAlignedAt_of_src src)
    src inv

/-- `attestRequestSite` at an edge whose source has source facts: an observed NSM response comes
from an ioctl at the ATTEST site. -/
theorem attestRequestSite_src {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (observed : (installed.nsm.observe e).2 ≠ []) :
    siteAt h e.before = .attest := by
  obtain ⟨_, _, _, _, c, _, _, seen, parent, ioctl, _⟩ := Contracts.Reply.nsm_reply_facts observed
  obtain ⟨task, entry, found, carries, number⟩ := Pid1Entries.carried_of_call seen parent
  have row := Pid1Entries.Phase.saved_row src.machine found carries
  have numbers : Coverage.syscallRows.all (fun r => r.2 != 16 || r.1 == 0x4000f6) = true := by
    decide +kernel
  have nr := number.symm.trans ioctl
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4000f6 := by
    simpa [nr] using List.all_eq_true.mp numbers _ row
  have here : Here e.before (Pid1Prov.savedIssueContext entry) := .inr ⟨task, entry, found, carries, rfl⟩
  have since := Row.holds_regs_src ioctlRow ioctl_closed (by simp [ioctlRow]) rfl (by simp [ioctlRow])
    inv src _ here ⟨⟨0x4000e0, 0x4000f6, []⟩, by decide, by simp [onSpan, ip]⟩
  obtain ⟨pre, a, _, rest, _, split, atA, _, selected, anchored, _, _, stay, _⟩ := since
  have anchor : a.before.RIP.toNat = 0x401db1 := by
    rcases anchored with ⟨_, p, member, lo, hi, _⟩ | ⟨p, member, _⟩
    · obtain rfl := List.mem_singleton.mp member
      change 0x401db1 ≤ a.before.RIP.toNat at lo
      change a.before.RIP.toNat ≤ 0x401db1 at hi
      omega
    · simp [ioctlRow] at member
  have draw := drawSiteInv_src atA (src_prefix src split)
  have first := (draw.ctxOk _ (Control.activeContext selected.1 selected.2)).1 (Or.inl (by
    change decide (0x4013fd ≤ a.before.RIP.toNat ∧ a.before.RIP.toNat < 0x401dc5) = true
    rw [anchor]; decide))
  have quiet (x : Edge) (mem : x ∈ rest) : enterSite x.before = none := by
    apply Classical.byContradiction
    intro marked
    obtain ⟨on, site⟩ := enterSite_some marked
    obtain ⟨left, right, eq⟩ := List.append_of_mem mem
    obtain ⟨span, hs, lo, hi, _⟩ := stay left x right eq _ (here_capture on)
      (List.all_eq_true.mp sitePCs_reached _ site)
    have apart : (ioctlRow.live ++ ioctlRow.anchors).all
        (fun p => sitePCs.all (fun pc => !p.has pc)) = true := by decide +kernel
    have miss := List.all_eq_true.mp (List.all_eq_true.mp apart span hs) _ site
    change span.lo ≤ x.before.RIP.toNat at lo
    change x.before.RIP.toNat ≤ span.hi at hi
    simp [Span.has, lo, hi] at miss
  have off : enterSite e.before = none := by
    apply Classical.byContradiction
    intro mark
    exact Sub.Pid1Stack.noCarries_of_selected (enterSite_some mark).1 found carries
  simpa only [siteAt, off, split, Option.getD_none, List.foldl_append, List.foldl_cons, fold_unmarked quiet]
    using first

/-- `session_keys` on the source facts: a session waiting to reply holds the received LOAD keys. -/
theorem session_keys_src {h s w keys i r f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (phase : (monAt installed h).session.phase = .waitingToReply keys i r f) :
    HasKeys (rxAt installed h) keys := by
  have ok := ReadParts.monitor_ok installed (history h)
  have size : i + 1 = (monitor installed (history h)).attempts.size :=
    ok.index (i + 1) (by
      rw [show (monitor installed (history h)).session.phase = .waitingToReply keys i r f from phase]
      rfl)
  have lt : 0 < (monitor installed (history h)).attempts.size := by omega
  have link := Contracts.Reply.load_key_link_at (tr := history h) inv
    (fun {pre e post v} split invPre step observed =>
      have srcPre : SourceFacts pre e.before := src_prefix src split
      ⟨nsm_reply_enter_none_at invPre srcPre.machine step observed,
        attestRequestSite_src invPre srcPre observed⟩)
    (Array.getElem?_eq_getElem lt)
  have serving : cls (monK h h.length).session.phase = .serving keys i := by
    have eq : (monK h h.length).session.phase = .waitingToReply keys i r f := by
      simpa only [monK, cutMon, List.take_length] using phase
    rw [eq]
    rfl
  exact ReplyFrame.keys_at_cut link serving

end ProvableZdr.Gate.Proof.Sub.SealSite
