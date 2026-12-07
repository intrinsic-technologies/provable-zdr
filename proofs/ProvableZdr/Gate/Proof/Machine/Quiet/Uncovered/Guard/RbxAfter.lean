import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.LoadWindow
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc

/-! # `rbx = 0x44e040` at an ordinary-run successor in `gate_phase`

`RunAfter.rbxSession`: at a successor `u` on a live span of `Sub.Kept.Session.rbxRow` whose PC is
in `rbxTargets`, `rbx` is the session pointer. No new fact: the row is carried to `u` by the
engine's own step (`Sub.Kept.track_step`, from `RunAfter.inv` and the source facts, as
`Row.holds_src`, so nothing here goes through `Invariant.sourceFacts`), and its snapshot is
identified with the one at `s`:

* the step `s → u` is not an anchor step of the row: every anchor is a fall-through instruction
  whose next PC is not in `rbxTargets` (`anchorNext`, one kernel check over `All.allEntries`);
* so `s` is on a live span (`Row.Since` at `u` keeps PID 1 on the row), where
  `Sub.Kept.Session.Src.rbx_at` gives `rbx = 0x44e040`;
* the last anchor step before `s` and before `u` is the same edge (`last_anchor`), so the two
  snapshots agree. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Census Census.Prov
open Sub.Kept

/-- The last anchor step of a row in a history is unique. -/
theorem last_anchor {r : Row} {H h0 h1 : List Edge} {e0 e1 : Edge} {rest0 rest1 : List Edge}
    (eq0 : H = h0 ++ e0 :: rest0) (eq1 : H = h1 ++ e1 :: rest1) {i0 i1 : StepInputs}
    (dec0 : e0.decision = .run i0) (sel0 : Control.selected e0.before) (a0 : r.Anchored h0 e0)
    (dec1 : e1.decision = .run i1) (sel1 : Control.selected e1.before) (a1 : r.Anchored h1 e1)
    (no0 : ∀ pre x post j, rest0 = pre ++ x :: post → x.decision = .run j →
      Control.selected x.before → ¬ r.Anchored (h0 ++ e0 :: pre) x)
    (no1 : ∀ pre x post j, rest1 = pre ++ x :: post → x.decision = .run j →
      Control.selected x.before → ¬ r.Anchored (h1 ++ e1 :: pre) x) :
    e0 = e1 := by
  rcases List.append_eq_append_iff.mp (eq0.symm.trans eq1) with ⟨a', hh, tl⟩ | ⟨c', hh, tl⟩
  · cases a' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at tl
      exact tl.1
    | cons b pre =>
      simp only [List.cons_append, List.cons.injEq] at tl
      obtain ⟨rfl, tl⟩ := tl
      exact (no0 pre e1 rest1 i1 tl dec1 sel1 (hh ▸ a1)).elim
  · cases c' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at tl
      exact tl.1.symm
    | cons b pre =>
      simp only [List.cons_append, List.cons.injEq] at tl
      obtain ⟨rfl, tl⟩ := tl
      exact (no1 pre e0 rest0 i0 tl dec0 sel0 (hh ▸ a0)).elim

/-- The PCs of `rbxRow`'s anchors (each anchor span is one PC). -/
def rbxAnchorPCs : List Nat :=
  [0x4011b1, 0x4060b9, 0x4062f5, 0x406303, 0x40635c, 0x406398, 0x406400, 0x406570, 0x4067e7]

/-- The successor PCs at which the residue modules read `rbx` through this file. -/
def rbxTargets : List Nat :=
  [0x4011dc, 0x4011e6, 0x401347, 0x401dc5, 0x402c68, 0x403115, 0x4031cb, 0x40320e, 0x403297,
    0x4032e4, 0x40331d, 0x403360, 0x4033ef]

theorem rbxAnchors_at : ∀ p ∈ Sub.Kept.Session.rbxRow.anchors, p.lo = p.hi ∧ p.lo ∈ rbxAnchorPCs := by
  decide

/-- At an anchor PC the measured step falls through to a PC outside `targets`. -/
def anchorNext (anchors targets : List Nat) (p : BitVec 64 × StepKind) : Bool :=
  if anchors.contains p.1.toNat then
    match p.2 with
    | .ord _ (.fall nxt) => !targets.contains nxt.toNat
    | _ => false
  else true

set_option maxRecDepth 65536 in
theorem allEntries_anchorNext : All.allEntries.all (anchorNext rbxAnchorPCs rbxTargets) = true := by
  decide +kernel

namespace RunAfter

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

/-- A step from an anchor PC does not reach `targets`. -/
theorem not_from_anchor (r : RunAfter h s w i u) {anchors targets : List Nat}
    (ok : All.allEntries.all (anchorNext anchors targets) = true)
    (anch : s.RIP.toNat ∈ anchors) (intoT : u.RIP.toNat ∈ targets) : False := by
  have pcS := Census.gate_reached_of_gateInstruction r.gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached pcS
  have spec := specFn r.inv r.on rfl r.step
  have c := List.all_eq_true.mp ok _ mem
  have hc : anchors.contains s.RIP.toNat = true := List.contains_iff_mem.mpr anch
  cases kind with
  | sys => simp [anchorNext, anch] at c
  | ord se np =>
    obtain ⟨_, _, next⟩ := spec
    cases np with
    | fall n =>
      rw [next.1] at intoT
      simp [anchorNext, anch, intoT] at c
    | _ => simp [anchorNext, anch] at c

private theorem rbx_checked : Checked Sub.Kept.Session.rbxRow (fun _ _ => True) :=
  ⟨Sub.Kept.Session.rbx_closed, fun _ m => by simp [Sub.Kept.Session.rbxRow] at m, .inl rfl,
    fun _ m => by simp [Sub.Kept.Session.rbxRow] at m, fun _ _ => trivial⟩

/-- `rbx = 0x44e040` at a successor on a live span of `rbxRow` whose PC is in `targets`, given
that no anchor step of the row falls through into `targets` (`ok`, one kernel check). -/
theorem rbxSessionIn (r : RunAfter h s w i u) {targets : List Nat}
    (ok : All.allEntries.all (anchorNext rbxAnchorPCs targets) = true)
    {p : Span} (pmem : p ∈ Sub.Kept.Session.rbxRow.live)
    (on : onSpan (h ++ [⟨s, .run i, u, []⟩]) (ThreadContext.capture u) p)
    (intoT : u.RIP.toNat ∈ targets) : u.regValue .rbx = 0x44e040 := by
  have ck := rbx_checked
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := past_of_src r.src
  have old := track_of_parts ck h.length (Nat.le_refl _) trivial r.inv past
  have new := track_step ck trivial r.inv (parts_of_src r.src) past old r.step
  obtain ⟨h0, e0, w0, rest, i0, eq, _, dec0, sel0, anch0, regs0, _, stay0, no0⟩ :=
    new.holds _ (here_capture r.after) ⟨p, pmem, on⟩
  have val : u.regValue .rbx = e0.after.regValue .rbx := by
    rw [← capture_get]
    exact regs0 .rbx (by simp [Sub.Kept.Session.rbxRow])
  rw [val]
  have reachedS := Census.gate_reached_of_gateInstruction r.gate
  rcases List.eq_nil_or_concat rest with rfl | ⟨pre, x, hr⟩
  · -- the step `s → u` would be the anchor step
    obtain ⟨rfl, last⟩ := List.append_inj' eq rfl
    simp only [List.cons.injEq, and_true] at last
    subst last
    exfalso
    rcases anch0 with ⟨_, a, amem, aon⟩ | ⟨a, amem, _⟩
    · obtain ⟨_, pcIn⟩ := rbxAnchors_at a amem
      have lo := aon.1
      have hi := aon.2.1
      have at_ : s.RIP.toNat = a.lo := by
        change a.lo ≤ s.RIP.toNat at lo
        change s.RIP.toNat ≤ a.hi at hi
        omega
      exact r.not_from_anchor ok (by rw [at_]; exact pcIn) intoT
    · simp [Sub.Kept.Session.rbxRow] at amem
  · rw [List.concat_eq_append] at hr
    subst hr
    have eq' : h ++ [⟨s, .run i, u, []⟩] = (h0 ++ e0 :: pre) ++ [x] := by rw [eq]; simp
    obtain ⟨hEq, last⟩ := List.append_inj' eq' rfl
    simp only [List.cons.injEq, and_true] at last
    subst last
    -- PID 1 at `s` is on the row, and not at an anchor
    obtain ⟨q, qmem, qon⟩ := stay0 pre _ [] rfl _ (here_capture r.on) reachedS
    have notA := no0 pre _ [] i rfl rfl r.on
    rw [← hEq] at qon notA
    rcases List.mem_append.mp qmem with live | anchor
    · have rbxS := Sub.Kept.Session.Src.rbx_at _ (Nat.le_refl _) r.inv r.src _ (here_capture r.on)
        ⟨q, live, qon⟩
      obtain ⟨h1, e1, w1, rest1, i1, eq1, _, dec1, sel1, anch1, regs1, _, _, no1⟩ :=
        old.holds _ (here_capture r.on) ⟨q, live, qon⟩
      have same : e0 = e1 := last_anchor hEq eq1 dec0 sel0 anch0 dec1 sel1 anch1
        (fun pre' x post j split => no0 pre' x (post ++ [⟨s, .run i, u, []⟩]) j
          (by rw [split]; simp)) no1
      rw [same, ← regs1 .rbx (by simp [Sub.Kept.Session.rbxRow])]
      exact rbxS
    · exact (notA (.inl ⟨reachedS, q, anchor, qon⟩)).elim

/-- `rbx = 0x44e040` at a successor on a live span of `rbxRow` whose PC is in `rbxTargets`. -/
theorem rbxSession (r : RunAfter h s w i u) {p : Span} (pmem : p ∈ Sub.Kept.Session.rbxRow.live)
    (on : onSpan (h ++ [⟨s, .run i, u, []⟩]) (ThreadContext.capture u) p)
    (intoT : u.RIP.toNat ∈ rbxTargets) : u.regValue .rbx = 0x44e040 :=
  r.rbxSessionIn allEntries_anchorNext pmem on intoT

/-- `[rbx + d]` at a successor in `rbxTargets` on a live span of `rbxRow` (`gate_phase`'s own
frame), the bytes in the gate BSS. -/
theorem rbxLoad (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs)
    {lo hi : Nat} {d : Disp} {L wd : Nat} {eff : KernelState → X86Proofs.Effect}
    (span : (⟨lo, hi, []⟩ : Span) ∈ Sub.Kept.Session.rbxRow.live)
    (at_ : decide (lo ≤ p.toNat ∧ p.toNat ≤ hi ∧ p.toNat ∈ rbxTargets) = true)
    (fits : decide (0x408000 ≤ 0x44e040 + d.value.toNat ∧
      0x44e040 + d.value.toNat + wd ≤ 0x554728) = true)
    (noMem : ∀ st : KernelState, ((eff st).components.all fun c => !c.isMem) = true) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 3 d) s (p + BitVec.ofNat 64 L)) wd))
      eff (attemptState t k.bits) (attemptState t k.bits).external := by
  have ok := of_decide_eq_true at_
  have pn : u.RIP.toNat = p.toNat := by rw [rip]
  have v := r.rbxSession span
    ⟨by change lo ≤ u.RIP.toNat; omega, by change u.RIP.toNat ≤ hi; omega, List.nil_prefix⟩
    (by rw [pn]; exact ok.2.2)
  have facts := r.facts frame k
  rw [rip] at facts
  refine baseLoad_guard (lo := 0x44e040) (hi := 0x44e040) facts ?_ fits (noMem _)
  have same : AddrMode.reg64 3 (attemptState t k.bits) = u.regValue .rbx := frame.regValue .rbx
  rw [same, v]
  decide

end RunAfter

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
