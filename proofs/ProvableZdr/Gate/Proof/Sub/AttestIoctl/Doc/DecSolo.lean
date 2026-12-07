import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

/-! # PID 1 is alone inside the CBOR decoders

The decoder functions `head` (`0x405e70`), `take` (`0x406010`), `tstr` (`0x406060`), `map_max`
(`0x4062b0`) and `bstr_max` (`0x406310`) lie in `ChildWindow`, so `dispatcher_solo` does not
apply there. `dec_solo`: at every selected state at one of their PCs, `Solo pid1`.

Proof. `decRow` is a kept row with no registers and no bytes: its live spans are the five
functions (any stack), its anchors the five CALLs of the ATTEST arm into `map_max`, `tstr` and
`bstr_max`. These are the only CALLs into the family, and its own CALLs (to `head`, `take` and
the panics, which never return) stay in it, so the row is closed. `Row.Since` at a decoder state
gives the last anchor step `e0` (outside `ChildWindow`, so no child then) and says that PID 1 has
stayed on the row since. The family has no SYSCALL, so PID 1 carried no call since `e0`, so no
edge since completed a PID-1 `fork`, so `outstandingChild` is still `none`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CryptoBridge CallSetup Sub.Kept

/-- The decoder family as a kept row. -/
def decRow : Row where
  anchors := [Span.at 0x402f52, Span.at 0x402fd3, Span.at 0x402f84, Span.at 0x403005,
    Span.at 0x40304d]
  live := [⟨0x405e70, 0x405ffd, []⟩, ⟨0x406010, 0x406055, []⟩, ⟨0x406060, 0x40629e, []⟩,
    ⟨0x4062b0, 0x406304, []⟩, ⟨0x406310, 0x40639c, []⟩]
  byHand := [0x405e70, 0x405e72, 0x405e74, 0x405e96, 0x405ebc, 0x405ebf, 0x405ed1, 0x405ed5,
    0x405f08, 0x405f1e, 0x405f35, 0x405f6f, 0x405fa8, 0x405fdd, 0x405fe3, 0x405ff7, 0x405ffd,
    0x406023, 0x406027, 0x40603f, 0x406043, 0x406046, 0x40604b, 0x406055,
    0x406060, 0x406061, 0x406063, 0x406073, 0x4060a7, 0x4060ad, 0x4060b2, 0x4060da, 0x40628c,
    0x406295, 0x40629e,
    0x4062b0, 0x4062bd, 0x4062e4, 0x4062ea, 0x4062ef, 0x4062f7, 0x4062fd,
    0x406310, 0x406312, 0x406320, 0x406348, 0x40634e, 0x406351, 0x406373, 0x406389, 0x40638d,
    0x406390, 0x40639c]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem decRow_closed : decRow.closed = true := by kept_closed decRow

/-- A PC of the decoder family. -/
def DecPC (pc : Nat) : Bool := decRow.live.any fun p => p.has pc

theorem decRow_hand : ∀ pc ∈ decRow.byHand, OwnStepKeeps decRow pc := by
  intro pc _ h s w i u es _ _ _ _ _ _ _ a q
  obtain ⟨b, mem, _⟩ := q
  simp [decRow] at mem

theorem decRow_holds {h s w} (inv : Invariant installed h s w) : decRow.Holds h s :=
  Row.holds_regs decRow decRow_closed decRow_hand rfl (fun _ mem => by simp [decRow] at mem) inv

/-- No SYSCALL row lies on the row. -/
theorem decRow_noSyscall : Coverage.syscallRows.all (fun row =>
    !((decRow.live ++ decRow.anchors).any fun p => p.has row.1)) = true := by decide +kernel

theorem syscallRows_reached : Coverage.syscallRows.all (fun row => ReleasePC.reached row.1) = true := by
  decide +kernel

/-- An edge that completes a PID-1 call starts with PID 1 carrying it. -/
theorem carries_of_call {x : Edge} {c : Call} (call : x.call = some c) (tid : c.tid = pid1) :
    ∃ task entry, x.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry := by
  unfold Edge.call at call
  cases d : x.decision with
  | reply answers =>
    rw [d] at call
    cases cur : x.before.external.current with
    | none => simp [cur, bind, Option.bind] at call
    | some t =>
      cases pend : x.before.external.pendingSyscall? t with
      | none => simp [cur, pend, bind, Option.bind] at call
      | some caller =>
        simp only [cur, pend, bind, Option.bind, pure, Option.some.injEq] at call
        subst call
        change t = pid1 at tid
        subst tid
        exact ⟨caller.task, caller.entry, TaskAt.lookup caller.toTaskAt, .inl (pending_phase caller)⟩
  | resume who answers =>
    rw [d] at call
    cases tk : x.before.external.task? who with
    | none => simp [tk, bind, Option.bind] at call
    | some task =>
      cases ph : task.phase with
      | blocked entry wait =>
        simp only [tk, ph, bind, Option.bind, pure, Option.some.injEq] at call
        subst call
        change who = pid1 at tid
        subst tid
        exact ⟨task, entry, tk, .inr (.inl ⟨wait, ph⟩)⟩
      | _ => simp [tk, ph, bind, Option.bind] at call
  | _ => rw [d] at call; simp [bind, Option.bind] at call

/-- No edge after `e0` completes a PID-1 call: PID 1 has stayed on the row, which has no
SYSCALL. -/
private theorem no_pid1_call {h0 : List Edge} {e0 : Edge} {rest : List Edge}
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ decRow.live ++ decRow.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    (machine : ∀ x ∈ rest, MachineInv x.before) :
    ∀ x ∈ rest, ∀ c, x.call = some c → c.tid ≠ pid1 := by
  intro x mem c call tid
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  obtain ⟨task, entry, found, carries⟩ := carries_of_call call tid
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries (machine x mem) found carries
  have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - (2 : BitVec 64) = pc
    rw [rip]
    exact BitVec.add_sub_cancel _ _
  have reached0 : ReleasePC.reached pc.toNat = true :=
    List.all_eq_true.mp syscallRows_reached (pc.toNat, _) regs.row
  have reached : ReleasePC.reached (Pid1Prov.savedIssueContext entry).RIP.toNat = true := by
    rw [issue]
    exact reached0
  obtain ⟨p, pmem, lo, hi, _⟩ :=
    stay pre x post split _ (.inr ⟨task, entry, found, carries, rfl⟩) reached
  rw [issue] at lo hi
  have none : (!((decRow.live ++ decRow.anchors).any fun p => p.has pc.toNat)) = true :=
    List.all_eq_true.mp decRow_noSyscall (pc.toNat, _) regs.row
  have hit : ((decRow.live ++ decRow.anchors).any fun p => p.has pc.toNat) = true :=
    List.any_eq_true.mpr ⟨p, pmem, Span.has_iff.mpr ⟨lo, hi⟩⟩
  rw [hit] at none
  cases none

private theorem fold_none {l : List Edge} (quiet : ∀ x ∈ l, ∀ c, x.call = some c → c.tid ≠ pid1) :
    l.foldl childAfter none = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have step : childAfter none x = none := by
      unfold childAfter
      cases got : x.call with
      | none => rfl
      | some c =>
        have ne := quiet x List.mem_cons_self c got
        simp [ne]
    simp only [List.foldl_cons, step]
    exact ih (fun y m => quiet y (List.mem_cons_of_mem _ m))

/-- **PID 1 is alone in the decoders.** -/
theorem dec_solo {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : DecPC s.RIP.toNat = true) : Solo pid1 s := by
  unfold DecPC at pc
  obtain ⟨p, pmem, has⟩ := List.any_eq_true.mp pc
  rw [Span.has_iff] at has
  have live : ∃ p ∈ decRow.live, onSpan h (ThreadContext.capture s) p := by
    refine ⟨p, pmem, has.1, has.2, ?_⟩
    simp only [decRow, List.mem_cons, List.not_mem_nil, or_false] at pmem
    rcases pmem with rfl | rfl | rfl | rfl | rfl <;> exact List.nil_prefix
  obtain ⟨h0, e0, w0, rest, i, split, inv0, dec, sel0, anch, _, _, stay, _⟩ :=
    decRow_holds inv _ (here_capture sel) live
  have atAnchor : ¬ ChildWindow e0.before.RIP.toNat := by
    rcases anch with ⟨_, a, amem, on⟩ | ⟨a, amem, _⟩
    · obtain ⟨lo, hi, _⟩ := on
      change a.lo ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ a.hi at hi
      simp only [decRow, List.mem_cons, List.not_mem_nil, or_false] at amem
      rcases amem with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [Span.at] at lo hi
          rw [show e0.before.RIP.toNat = _ from Nat.le_antisymm hi lo]
          decide
    · simp [decRow] at amem
  have before : outstandingChild h0 = none := by
    cases child : outstandingChild h0 with
    | none => rfl
    | some tid =>
      exact (atAnchor (inv0.endpoint.refined.lifetime.parent tid child sel0.1 sel0.2)).elim
  have quiet : ∀ x ∈ e0 :: rest, ∀ c, x.call = some c → c.tid ≠ pid1 := by
    intro x mem c call
    rcases List.mem_cons.mp mem with rfl | later
    · rw [show x.call = none by unfold Edge.call; rw [dec]; rfl] at call
      cases call
    · refine no_pid1_call stay (fun y ym => ?_) x later c call
      obtain ⟨pre, post, cut⟩ := List.append_of_mem ym
      obtain ⟨_, src⟩ := inv_split inv (show h = (h0 ++ e0 :: pre) ++ y :: post by simp [split, cut])
      exact (parts_of_inv src).machine
  have none : outstandingChild h = none := by
    rw [split]
    unfold outstandingChild
    rw [List.foldl_append]
    change List.foldl childAfter (outstandingChild h0) (e0 :: rest) = none
    rw [before]
    exact fold_none quiet
  exact Receive.solo_of_selected inv sel none

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
