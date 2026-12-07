import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRows
import ProvableZdr.Gate.Proof.Sub.SealSite.Nonce
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400400

/-! The reply plaintext, the last stretch: from the two joins to the seal call.

From the end of the collection to the AES call the gate runs `Request::cleanup` and the
straight-line tail that stores the header and the nonce. Three rows of the "kept since" engine
cover the stretch up to the instruction before the AES call:

* `F1`: from the two entries of the stretch (0x403a61, the no-child join, and 0x405d66, the end of
  the collection) to the child test in `Request::cleanup`;
* `K`: the kill and wait4 arm of `Request::cleanup`, from its `kill` CALL. It keeps no bytes; it
  says that PID 1 leaves the arm only after that CALL, which a waiting session rules out
  (`no_kill_while_waiting`);
* `F2`: from the child test through the fd loop, the return, the release time, the header and
  the nonce stores, to 0x40659c in the seal wrapper.

`F1` and `F2` keep the record `[0x5510f1, 0x554712)`. The AES call site itself is on no row with
bytes (the call encrypts the record in place), so the last instruction is one step of the
parent's path walk (`noncePath`, position 22).

Each row's `Holds` is a named hypothesis. The two entries (`Entry`) are hypotheses here;
`PlainNoChild.lean` proves the first. -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.Proof.Census ProvableZdr.Gate.CryptoBridge ProvableZdr.Gate.Proof.WriteCensus
open ProvableZdr.Gate.Proof.Sub.Kept

/-- From the two entries to the child test of `Request::cleanup` (called at 0x403a64 or 0x405d69). -/
def F1 : Row where
  anchors := [.at 0x403a61, .at 0x405d66]
  live := [.at 0x403a64, .at 0x405d69,
    ⟨0x400400, 0x40041a, [0x403a64]⟩, .at 0x40045d [0x403a64],
    ⟨0x400400, 0x40041a, [0x405d69]⟩, .at 0x40045d [0x405d69]]
  bytes := recordBytes

/-- The kill and wait4 arm of `Request::cleanup`, since its `kill` CALL. -/
def K : Row where
  anchors := [.at 0x40041a [0x403a64], .at 0x40041a [0x405d69]]
  live := [
    ⟨0x400280, 0x400297, [0x40041a, 0x403a64]⟩, ⟨0x40041f, 0x400446, [0x403a64]⟩,
    ⟨0x400260, 0x400272, [0x400446, 0x403a64]⟩, ⟨0x40044b, 0x40045b, [0x403a64]⟩,
    ⟨0x400280, 0x400297, [0x40041a, 0x405d69]⟩, ⟨0x40041f, 0x400446, [0x405d69]⟩,
    ⟨0x400260, 0x400272, [0x400446, 0x405d69]⟩, ⟨0x40044b, 0x40045b, [0x405d69]⟩]

/-- From the child test of `Request::cleanup` to the instruction before the AES call. The five
PCs in `byHand` store through a pointer the provenance table gives no fixed object: the fd slot
(0x400487), the release time (0x403a81, 0x403a88) and the frame header (0x403a99, 0x403aaa),
which ends at 0x5510f1. -/
def F2 : Row where
  anchors := [.at 0x40045d [0x403a64], .at 0x40045b [0x403a64],
    .at 0x40045d [0x405d69], .at 0x40045b [0x405d69]]
  live := [
    ⟨0x40045f, 0x400509, [0x403a64]⟩, ⟨0x400220, 0x400234, [0x4004c7, 0x403a64]⟩,
    ⟨0x40045f, 0x400509, [0x405d69]⟩, ⟨0x400220, 0x400234, [0x4004c7, 0x405d69]⟩,
    ⟨0x403a69, 0x403af3, []⟩, ⟨0x405d6e, 0x405d86, []⟩, ⟨0x406580, 0x40659c, []⟩]
  bytes := recordBytes
  byHand := [0x400487, 0x403a81, 0x403a88, 0x403a99, 0x403aaa]

theorem F1_bytes (k : Nat) (hk : k < 0x3621) : F1.Q (0x5510f1 + k) := record_Q k hk
theorem F2_bytes (k : Nat) (hk : k < 0x3621) : F2.Q (0x5510f1 + k) := record_Q k hk

theorem F1_quiet : quietSpans (F1.live ++ F1.anchors) = true := by decide +kernel
theorem F2_quiet : quietSpans (F2.live ++ F2.anchors) = true := by decide +kernel

section
variable (machine : Receive.ReachedMachineInv) (f1 : RowHolds F1) (noChild : Entry 0x403a61)
  (collected : Entry 0x405d66)
include machine f1 noChild collected

/-- On `F1`: up to the child test of `Request::cleanup`. -/
theorem plain_first {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (sel : Control.selected s) (on : ∃ p ∈ F1.live, onSpan h (ThreadContext.capture s) p) : Plain h s := by
  refine plain_of_holds machine rfl F1_bytes F1_quiet ?_ inv (f1 inv) sel on
  intro h0 e0 w0 i inv0 sel0 anchor step
  obtain ⟨p, mem, lo, hi, _⟩ := anchor
  change p.lo ≤ e0.before.RIP.toNat at lo
  change e0.before.RIP.toNat ≤ p.hi at hi
  simp only [F1, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact noChild inv0 sel0 (Nat.le_antisymm hi lo) step
  · exact collected inv0 sel0 (Nat.le_antisymm hi lo) step

/-- PID 1 is not at the `kill` CALL of this `Request::cleanup`. -/
theorem not_at_kill {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (sel : Control.selected s) {p : Span} (mem : p ∈ K.anchors)
    (on : onSpan h (ThreadContext.capture s) p) : False := by
  obtain ⟨lo, hi, chain⟩ := on
  change p.lo ≤ s.RIP.toNat at lo
  change s.RIP.toNat ≤ p.hi at hi
  simp only [K, List.mem_cons, List.not_mem_nil, or_false] at mem
  have pc : s.RIP.toNat = 0x40041a := by
    rcases mem with rfl | rfl <;> exact Nat.le_antisymm hi lo
  have live : ∃ q ∈ F1.live, onSpan h (ThreadContext.capture s) q := by
    rcases mem with rfl | rfl
    · exact ⟨⟨0x400400, 0x40041a, [0x403a64]⟩, by simp [F1], by change 0x400400 ≤ s.RIP.toNat; omega,
        by change s.RIP.toNat ≤ 0x40041a; omega, chain⟩
    · exact ⟨⟨0x400400, 0x40041a, [0x405d69]⟩, by simp [F1], by change 0x400400 ≤ s.RIP.toNat; omega,
        by change s.RIP.toNat ≤ 0x40041a; omega, chain⟩
  obtain ⟨keys, i, r, f, m, wm, _, _⟩ := plain_first machine f1 noChild collected inv sel live
  exact no_kill_while_waiting inv wm sel (by rw [pc]; decide)

variable (k : RowHolds K) (f2 : RowHolds F2)
include k f2

/-- On `F2`: from the child test of `Request::cleanup` to the instruction before the AES call. -/
theorem plain_second {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (sel : Control.selected s) (on : ∃ p ∈ F2.live, onSpan h (ThreadContext.capture s) p) : Plain h s := by
  refine plain_of_holds machine rfl F2_bytes F2_quiet ?_ inv (f2 inv) sel on
  intro h0 e0 w0 i inv0 sel0 anchor step
  obtain ⟨p, mem, lo, hi, chain⟩ := anchor
  change p.lo ≤ e0.before.RIP.toNat at lo
  change e0.before.RIP.toNat ≤ p.hi at hi
  have here := Control.activeContext sel0.1 sel0.2
  -- The child test: `F1` gives the statement before the step, and the step writes no memory.
  have skipped : ∀ c, p = .at 0x40045d [c] → (.at 0x40045d [c] : Span) ∈ F1.live → Plain h0 e0.after := by
    rintro c rfl listed
    have pc : e0.before.RIP.toNat = 0x40045d := Nat.le_antisymm hi lo
    obtain ⟨keys, j, r, f, m, wm, sealed, rec⟩ :=
      plain_first machine f1 noChild collected inv0 sel0 ⟨_, listed, lo, hi, chain⟩
    exact ⟨keys, j, r, f, m, wm, sealed,
      rec.unwritten W400400.write40045d inv0 sel0 (BitVec.toNat_inj.mp pc) step⟩
  -- The end of the kill arm: PID 1 came through the `kill` CALL.
  have killed : ∀ c, p = .at 0x40045b [c] → (⟨0x40044b, 0x40045b, [c]⟩ : Span) ∈ K.live → Plain h0 e0.after := by
    rintro c rfl listed
    have lo' : 0x40045b ≤ e0.before.RIP.toNat := lo
    have since := k inv0 _ (.inl here) ⟨_, listed, by change 0x40044b ≤ e0.before.RIP.toNat; omega, hi, chain⟩
    obtain ⟨hk, ek, wk, _, _, _, invk, _, selk, anchored, _⟩ := since
    obtain ⟨q, listedq, onq⟩ := anchored_plain (r := K) rfl anchored
    exact (not_at_kill machine f1 noChild collected invk selk listedq onq).elim
  simp only [F2, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact skipped _ rfl (by simp [F1])
  · exact killed _ rfl (by simp [K])
  · exact skipped _ rfl (by simp [F1])
  · exact killed _ rfl (by simp [K])

variable (coverage : GateTransferCoverage)
include coverage

/-- At the AES call: one more instruction (0x40659c) after `F2`. -/
theorem plain_at_seal {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x40659f) : Plain h s := by
  refine (historyField_of_path_steps_when (b := noncePath) (fun _ => True) (fun _ => trivial)
    (fun _ => noncePath_incoming coverage machine) 22
    (fun _ h t => Solo pid1 t ∧ Plain h t) (by decide +kernel) ?_ ?_ trivial inv (k := 23)
    (by decide) (by decide) ⟨_, Control.activeContext sel.1 sel.2, pc⟩).2.2
  · intro j h e view fact
    obtain ⟨solo, keys, i, r, f, m, wm, sealed, rec⟩ := fact
    refine ⟨view.solo solo, keys, i, r, f, m, waiting_one wm ?_, sealed,
      fun n hn => (Receive.byte_view view _).trans (rec n hn)⟩
    intro c call parent
    obtain ⟨task, entry, found, ph, _⟩ := call_saved call parent
    obtain ⟨t, tf, user⟩ := solo.user
    cases Option.some.inj (found.symm.trans tf)
    rcases ph with p | ⟨_, p⟩ <;> rw [user] at p <;> cases p
  · intro j le h t w i u es v _ prior on ip _ run _ _
    have at22 : j.val = 22 := by have := j.isLt; change j.val < 23 at this; omega
    rw [at22] at ip
    have m := prior.endpoint.refined.machine
    obtain ⟨eff, _⟩ := F406580.row40659c.step m on ip run
    have kept := kept_of_effect (d := .r9) eff rfl
    have pcn : t.RIP.toNat = 0x40659c := by rw [ip]; rfl
    obtain ⟨keys, i', r, f, mm, wm, sealed, rec⟩ := plain_second machine f1 noChild collected k f2 prior on
      ⟨⟨0x406580, 0x40659c, []⟩, by simp [F2], by change 0x406580 ≤ t.RIP.toNat; omega,
        by change t.RIP.toNat ≤ 0x40659c; omega, List.nil_prefix⟩
    exact ⟨kept.tables, (dispatcher_solo prior.endpoint on (by rw [pcn]; decide)).of_tables kept.tables,
      keys, i', r, f, mm, waiting_run wm, sealed, rec.unwritten W406580.write40659c prior on ip run⟩

/-- The index of the reply the session waits to send is the cursor's. The main proof has no such link:
`MachineCuts.serving` gives `w.next` and the stored counter, the monitor gives the session's
index, and nothing relates the two between the record point and the seal call. -/
def ReplyIndex : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {keys : Keys} {i r : Nat} {f : Frame},
    Invariant installed h s w → Control.selected s → s.RIP = 0x40659f →
    (monAt installed h).session.phase = .waitingToReply keys i r f → i = w.next

variable (index : ReplyIndex)
include index

/-- The reply plaintext from the two entries. -/
theorem replySealPlaintext_of_entries {h : List Edge} {s : KernelState} {w : Cursor} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x40659f) :
    ∃ keys r f m, (monAt installed h).session.phase = .waitingToReply keys w.next r f ∧
      sealRep keys w.next m = some f ∧ bytesAt s 0x5510f1 m := by
  obtain ⟨keys, i, r, f, m, wm, sealed, rec⟩ :=
    plain_at_seal machine f1 noChild collected k f2 coverage inv sel pc
  have ph : (monAt installed h).session.phase = .waitingToReply keys i r f := wm
  obtain rfl := index inv sel pc ph
  refine ⟨keys, r, f, m, ph, sealed, ?_⟩
  have fs : frameSize = 0x3621 := by decide
  have size : m.size = 0x3621 := by
    apply Classical.byContradiction
    intro bad
    have no : ¬ (w.next < 2^64 ∧ m.size = frameSize) := fun ok => bad (ok.2.trans fs)
    simp [sealRep, Bool.and_eq_true, no, guard, failure, Alternative.failure, bind, Option.bind] at sealed
  have mc := inv.endpoint.refined.machine
  obtain ⟨ref, _, sid⟩ := mc.user sel
  obtain ⟨_, _, _, sp, _, vm, _⟩ := mc.images.source
  refine Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm) fun n => ?_
  have len : m.data.toList.length = 0x3621 := (Array.length_toList).trans size
  have lt : n.val < 0x3621 := Nat.lt_of_lt_of_eq n.isLt len
  rw [rec n.val lt]
  simp

end

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
