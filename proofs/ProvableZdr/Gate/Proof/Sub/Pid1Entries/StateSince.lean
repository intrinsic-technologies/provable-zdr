import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateDefs
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.StateSrcDefs
import ProvableZdr.Gate.Proof.Machine.Cut.Start

/-! # The state byte since a row's anchor

`since_byte`: at a state where a row holds (`Row.Since`), the state byte is the byte at the end of
the anchor step, provided no live span of the row contains a writer PC (`WritersOff`). Along the
edges after the anchor, PID 1's own instruction at a writer would sit at a live or anchor
position (the stay clause); not a live one, by `WritersOff`; not an anchor one, since then that
edge would be a later anchor step. Every other edge keeps the byte by `StateStep`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Sub.Kept
open LinuxUser.Machine (ThreadContext)

/-- No live span of the row contains a writer PC. -/
def WritersOff (r : Row) : Bool :=
  writerPCs.all fun pc => r.live.all fun p => !(decide (p.lo ≤ pc ∧ pc ≤ p.hi))

theorem writers_reached : ∀ pc ∈ writerPCs, ReleasePC.reached pc = true := by decide +kernel

/-- The invariant at the source of an edge of the history (`Sub.Kept.inv_split`, without
`OfInv.lean`). -/
theorem inv_cut {h s w pre x tail} (inv : Invariant installed h s w)
    (split : h = pre ++ x :: tail) : ∃ c, Invariant installed pre x.before c := by
  have hget : h[pre.length]? = some x := by rw [split]; simp
  obtain ⟨c, inv'⟩ := inv.prefix pre.length x hget
  rw [split, List.take_left] at inv'
  exact ⟨c, inv'⟩

theorem past_parts (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) {h s w}
    (inv : Invariant installed h s w) :
    ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := by
  intro pre x tail split
  obtain ⟨c, inv'⟩ := inv_cut inv split
  exact partsOf inv'

/-- The byte is kept along the edges after the anchor step `e0` (on the reversed suffix). -/
theorem byte_suffix_rev (r : Row) (off : WritersOff r = true) (step : StateStep)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) (h0 : List Edge) (e0 : Edge) :
    ∀ (l : List Edge) {s w}, Invariant installed (h0 ++ e0 :: l.reverse) s w →
      (∀ pre x post, l.reverse = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) →
      (∀ pre x post j, l.reverse = pre ++ x :: post → x.decision = .run j →
        Control.selected x.before → ¬ r.Anchored (h0 ++ e0 :: pre) x) →
      Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  intro l
  induction l with
  | nil =>
    intro s w inv _ _
    rw [(Cut.reached_snoc (g := h0) (x := e0) inv.reached).2]
  | cons x l ih =>
    intro s w inv stay noAnch
    have split : h0 ++ e0 :: (x :: l).reverse = (h0 ++ e0 :: l.reverse) ++ [x] := by simp
    rw [split] at inv
    obtain ⟨stepX, xs⟩ := Cut.reached_snoc inv.reached
    obtain ⟨c, invX⟩ := inv_cut inv (pre := h0 ++ e0 :: l.reverse) (x := x) (tail := []) rfl
    have old := ih invX
      (fun pre y post eq => stay pre y (post ++ [x]) (by rw [List.reverse_cons, eq]; simp))
      (fun pre y post j eq => noAnch pre y (post ++ [x]) j (by rw [List.reverse_cons, eq]; simp))
    rw [← xs, step invX (partsOf invX) (past_parts partsOf invX) stepX ?_, old]
    intro i dec sel wr
    have here : Here x.before (ThreadContext.capture x.before) :=
      .inl (Control.activeContext sel.1 sel.2)
    have reached : ReleasePC.reached (ThreadContext.capture x.before).RIP.toNat = true :=
      writers_reached _ wr
    obtain ⟨p, mem, on⟩ := stay l.reverse x [] (by simp) _ here reached
    rcases List.mem_append.mp mem with live | anc
    · have m := List.all_eq_true.mp (List.all_eq_true.mp off _ wr) p live
      have lo := on.1
      have hi := on.2.1
      change p.lo ≤ x.before.RIP.toNat at lo
      change x.before.RIP.toNat ≤ p.hi at hi
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and, Nat.not_le] at m
      exact absurd (m lo) (Nat.not_lt.mpr hi)
    · exact noAnch l.reverse x [] i (by simp) dec sel (.inl ⟨reached, p, anc, on⟩)

/-- The byte is kept along the edges after the anchor step `e0`. -/
theorem byte_suffix (r : Row) (off : WritersOff r = true) (step : StateStep)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) (h0 : List Edge) (e0 : Edge)
    (rest : List Edge) {s w} (inv : Invariant installed (h0 ++ e0 :: rest) s w)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    (noAnch : ∀ pre x post j, rest = pre ++ x :: post → x.decision = .run j →
        Control.selected x.before → ¬ r.Anchored (h0 ++ e0 :: pre) x) :
    Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  rw [← List.reverse_reverse rest] at inv stay noAnch
  exact byte_suffix_rev r off step partsOf h0 e0 rest.reverse inv stay noAnch

/-- **The state byte since the anchor.** Where the row holds, the byte is the byte at the end of
its last anchor step. -/
theorem since_byte {r : Row} (off : WritersOff r = true) (step : StateStep)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) {h s w}
    {val : X86.Syntax.Reg → BitVec 64} (inv : Invariant installed h s w) (since : r.Since h s val) :
    ∃ h0 e0 w0 rest i, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      e0.decision = .run i ∧ Control.selected e0.before ∧ r.Anchored h0 e0 ∧
      Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, _, stay, noAnch⟩ := since
  subst eq
  exact ⟨h0, e0, w0, rest, i, rfl, inv0, dec, sel0, anch,
    byte_suffix r off step partsOf h0 e0 rest inv stay noAnch⟩

/-! ### Not 2 since the anchor

For the send arms only `≠ 2` matters. `gate_phase`'s writers store 1 and 3 (`WriterValues`), so a
row may keep them live; only the LOAD arm's `movb $2` at `0x400ff9` and `gate_stop`'s scrub at
`0x4000a7` must be off its live spans. -/

/-- The writers whose value is not known: the LOAD arm's store and the terminal scrub. -/
def offPCs : List Nat := [0x400ff9, 0x4000a7]

/-- No live span of the row contains a writer of `offPCs`. -/
def LoadOff (r : Row) : Bool :=
  offPCs.all fun pc => r.live.all fun p => !(decide (p.lo ≤ pc ∧ pc ≤ p.hi))

theorem not2_suffix_rev (r : Row) (off : LoadOff r = true) (step : StateStep) (vals : WriterValues)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) (h0 : List Edge) (e0 : Edge)
    (start : Control.gateByte e0.after stateAddr ≠ some 2) :
    ∀ (l : List Edge) {s w}, Invariant installed (h0 ++ e0 :: l.reverse) s w →
      (∀ pre x post, l.reverse = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) →
      (∀ pre x post j, l.reverse = pre ++ x :: post → x.decision = .run j →
        Control.selected x.before → ¬ r.Anchored (h0 ++ e0 :: pre) x) →
      Control.gateByte s stateAddr ≠ some 2 := by
  intro l
  induction l with
  | nil =>
    intro s w inv _ _
    rw [← (Cut.reached_snoc (g := h0) (x := e0) inv.reached).2]
    exact start
  | cons x l ih =>
    intro s w inv stay noAnch
    have split : h0 ++ e0 :: (x :: l).reverse = (h0 ++ e0 :: l.reverse) ++ [x] := by simp
    rw [split] at inv
    obtain ⟨stepX, xs⟩ := Cut.reached_snoc inv.reached
    obtain ⟨c, invX⟩ := inv_cut inv (pre := h0 ++ e0 :: l.reverse) (x := x) (tail := []) rfl
    have old := ih invX
      (fun pre y post eq => stay pre y (post ++ [x]) (by rw [List.reverse_cons, eq]; simp))
      (fun pre y post j eq => noAnch pre y (post ++ [x]) j (by rw [List.reverse_cons, eq]; simp))
    rw [← xs]
    by_cases own : ∃ i, x.decision = .run i ∧ Control.selected x.before
    · obtain ⟨i, dec, sel⟩ := own
      have stepI : Engine.step P x.before (.run i) = .next x.after x.events := dec ▸ stepX
      have v := vals invX sel stepI
      by_cases p1 : x.before.RIP.toNat = 0x402d77
      · rw [v.1 p1]; decide
      by_cases p3 : x.before.RIP.toNat = 0x4032bb
      · rw [v.2 p3]; decide
      by_cases p2 : x.before.RIP.toNat ∈ offPCs
      · exfalso
        have here : Here x.before (ThreadContext.capture x.before) :=
          .inl (Control.activeContext sel.1 sel.2)
        have reached : ReleasePC.reached (ThreadContext.capture x.before).RIP.toNat = true := by
          show ReleasePC.reached x.before.RIP.toNat = true
          have all : offPCs.all ReleasePC.reached = true := by decide +kernel
          exact List.all_eq_true.mp all _ p2
        obtain ⟨p, mem, on⟩ := stay l.reverse x [] (by simp) _ here reached
        rcases List.mem_append.mp mem with live | anc
        · have m := List.all_eq_true.mp (List.all_eq_true.mp off _ p2) p live
          have lo := on.1
          have hi := on.2.1
          change p.lo ≤ x.before.RIP.toNat at lo
          change x.before.RIP.toNat ≤ p.hi at hi
          simp [lo, hi] at m
        · exact noAnch l.reverse x [] i (by simp) dec sel (.inl ⟨reached, p, anc, on⟩)
      · rw [step invX (partsOf invX) (past_parts partsOf invX) stepX (fun j _ _ wr => by
          simp only [writerPCs, List.mem_cons, List.not_mem_nil, or_false] at wr
          rcases wr with e | e | e | e
          · exact p2 (by rw [e]; simp [offPCs])
          · exact p1 e
          · exact p3 e
          · exact p2 (by rw [e]; simp [offPCs]))]
        exact old
    · rw [step invX (partsOf invX) (past_parts partsOf invX) stepX
        (fun j dec sel _ => own ⟨j, dec, sel⟩)]
      exact old

/-- **Not 2 since the anchor.** Where the row holds and the byte after its last anchor step is not
2, the byte is not 2. -/
theorem since_not2 {r : Row} (off : LoadOff r = true) (step : StateStep) (vals : WriterValues)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) {h s w}
    {val : X86.Syntax.Reg → BitVec 64} (inv : Invariant installed h s w) (since : r.Since h s val)
    (start : ∀ {h0 e0 w0 rest i}, h = h0 ++ e0 :: rest → Invariant installed h0 e0.before w0 →
      e0.decision = .run i → Control.selected e0.before → r.Anchored h0 e0 →
      (∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) →
      Control.gateByte e0.after stateAddr ≠ some 2) :
    Control.gateByte s stateAddr ≠ some 2 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, _, stay, noAnch⟩ := since
  have st := start eq inv0 dec sel0 anch stay
  subst eq
  rw [← List.reverse_reverse rest] at inv stay noAnch
  exact not2_suffix_rev r off step vals partsOf h0 e0 st rest.reverse inv stay noAnch

/-! ### At a state with source facts

The same statements with `StateStepS`/`WriterValuesS`: the source facts at each edge after the
anchor come from the archive of the current state's (`Sub.Kept.src_prefix`). -/

theorem byte_suffix_revS (r : Row) (off : WritersOff r = true) (step : StateStepS)
    (h0 : List Edge) (e0 : Edge) :
    ∀ (l : List Edge) {s w}, Invariant installed (h0 ++ e0 :: l.reverse) s w →
      SourceFacts (h0 ++ e0 :: l.reverse) s →
      (∀ pre x post, l.reverse = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) →
      (∀ pre x post j, l.reverse = pre ++ x :: post → x.decision = .run j →
        Control.selected x.before → ¬ r.Anchored (h0 ++ e0 :: pre) x) →
      Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  intro l
  induction l with
  | nil =>
    intro s w inv _ _ _
    rw [(Cut.reached_snoc (g := h0) (x := e0) inv.reached).2]
  | cons x l ih =>
    intro s w inv src stay noAnch
    have split : h0 ++ e0 :: (x :: l).reverse = (h0 ++ e0 :: l.reverse) ++ [x] := by simp
    rw [split] at inv src
    obtain ⟨stepX, xs⟩ := Cut.reached_snoc inv.reached
    obtain ⟨c, invX⟩ := inv_cut inv (pre := h0 ++ e0 :: l.reverse) (x := x) (tail := []) rfl
    have srcX : SourceFacts (h0 ++ e0 :: l.reverse) x.before := src_prefix src (tail := []) rfl
    have old := ih invX srcX
      (fun pre y post eq => stay pre y (post ++ [x]) (by rw [List.reverse_cons, eq]; simp))
      (fun pre y post j eq => noAnch pre y (post ++ [x]) j (by rw [List.reverse_cons, eq]; simp))
    rw [← xs, step invX srcX stepX ?_, old]
    intro i dec sel wr
    have here : Here x.before (ThreadContext.capture x.before) :=
      .inl (Control.activeContext sel.1 sel.2)
    have reached : ReleasePC.reached (ThreadContext.capture x.before).RIP.toNat = true :=
      writers_reached _ wr
    obtain ⟨p, mem, on⟩ := stay l.reverse x [] (by simp) _ here reached
    rcases List.mem_append.mp mem with live | anc
    · have m := List.all_eq_true.mp (List.all_eq_true.mp off _ wr) p live
      have lo := on.1
      have hi := on.2.1
      change p.lo ≤ x.before.RIP.toNat at lo
      change x.before.RIP.toNat ≤ p.hi at hi
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and, Nat.not_le] at m
      exact absurd (m lo) (Nat.not_lt.mpr hi)
    · exact noAnch l.reverse x [] i (by simp) dec sel (.inl ⟨reached, p, anc, on⟩)

/-- `since_byte` at a state with source facts. -/
theorem since_byteS {r : Row} (off : WritersOff r = true) (step : StateStepS) {h s w}
    {val : X86.Syntax.Reg → BitVec 64} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (since : r.Since h s val) :
    ∃ h0 e0 w0 rest i, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      e0.decision = .run i ∧ Control.selected e0.before ∧ r.Anchored h0 e0 ∧
      Control.gateByte s stateAddr = Control.gateByte e0.after stateAddr := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, _, stay, noAnch⟩ := since
  subst eq
  refine ⟨h0, e0, w0, rest, i, rfl, inv0, dec, sel0, anch, ?_⟩
  rw [← List.reverse_reverse rest] at inv src stay noAnch
  exact byte_suffix_revS r off step h0 e0 rest.reverse inv src stay noAnch

theorem not2_suffix_revS (r : Row) (off : LoadOff r = true) (step : StateStepS)
    (vals : WriterValuesS) (h0 : List Edge) (e0 : Edge)
    (start : Control.gateByte e0.after stateAddr ≠ some 2) :
    ∀ (l : List Edge) {s w}, Invariant installed (h0 ++ e0 :: l.reverse) s w →
      SourceFacts (h0 ++ e0 :: l.reverse) s →
      (∀ pre x post, l.reverse = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) →
      (∀ pre x post j, l.reverse = pre ++ x :: post → x.decision = .run j →
        Control.selected x.before → ¬ r.Anchored (h0 ++ e0 :: pre) x) →
      Control.gateByte s stateAddr ≠ some 2 := by
  intro l
  induction l with
  | nil =>
    intro s w inv _ _ _
    rw [← (Cut.reached_snoc (g := h0) (x := e0) inv.reached).2]
    exact start
  | cons x l ih =>
    intro s w inv src stay noAnch
    have split : h0 ++ e0 :: (x :: l).reverse = (h0 ++ e0 :: l.reverse) ++ [x] := by simp
    rw [split] at inv src
    obtain ⟨stepX, xs⟩ := Cut.reached_snoc inv.reached
    obtain ⟨c, invX⟩ := inv_cut inv (pre := h0 ++ e0 :: l.reverse) (x := x) (tail := []) rfl
    have srcX : SourceFacts (h0 ++ e0 :: l.reverse) x.before := src_prefix src (tail := []) rfl
    have old := ih invX srcX
      (fun pre y post eq => stay pre y (post ++ [x]) (by rw [List.reverse_cons, eq]; simp))
      (fun pre y post j eq => noAnch pre y (post ++ [x]) j (by rw [List.reverse_cons, eq]; simp))
    rw [← xs]
    by_cases own : ∃ i, x.decision = .run i ∧ Control.selected x.before
    · obtain ⟨i, dec, sel⟩ := own
      have stepI : Engine.step P x.before (.run i) = .next x.after x.events := dec ▸ stepX
      have v := vals invX srcX sel stepI
      by_cases p1 : x.before.RIP.toNat = 0x402d77
      · rw [v.1 p1]; decide
      by_cases p3 : x.before.RIP.toNat = 0x4032bb
      · rw [v.2 p3]; decide
      by_cases p2 : x.before.RIP.toNat ∈ offPCs
      · exfalso
        have here : Here x.before (ThreadContext.capture x.before) :=
          .inl (Control.activeContext sel.1 sel.2)
        have reached : ReleasePC.reached (ThreadContext.capture x.before).RIP.toNat = true := by
          show ReleasePC.reached x.before.RIP.toNat = true
          have all : offPCs.all ReleasePC.reached = true := by decide +kernel
          exact List.all_eq_true.mp all _ p2
        obtain ⟨p, mem, on⟩ := stay l.reverse x [] (by simp) _ here reached
        rcases List.mem_append.mp mem with live | anc
        · have m := List.all_eq_true.mp (List.all_eq_true.mp off _ p2) p live
          have lo := on.1
          have hi := on.2.1
          change p.lo ≤ x.before.RIP.toNat at lo
          change x.before.RIP.toNat ≤ p.hi at hi
          simp [lo, hi] at m
        · exact noAnch l.reverse x [] i (by simp) dec sel (.inl ⟨reached, p, anc, on⟩)
      · rw [step invX srcX stepX (fun j _ _ wr => by
          simp only [writerPCs, List.mem_cons, List.not_mem_nil, or_false] at wr
          rcases wr with e | e | e | e
          · exact p2 (by rw [e]; simp [offPCs])
          · exact p1 e
          · exact p3 e
          · exact p2 (by rw [e]; simp [offPCs]))]
        exact old
    · rw [step invX srcX stepX (fun j dec sel _ => own ⟨j, dec, sel⟩)]
      exact old

/-- `since_not2` at a state with source facts. -/
theorem since_not2S {r : Row} (off : LoadOff r = true) (step : StateStepS) (vals : WriterValuesS)
    {h s w} {val : X86.Syntax.Reg → BitVec 64} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (since : r.Since h s val)
    (start : ∀ {h0 e0 w0 rest i}, h = h0 ++ e0 :: rest → Invariant installed h0 e0.before w0 →
      e0.decision = .run i → Control.selected e0.before → r.Anchored h0 e0 →
      (∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) →
      Control.gateByte e0.after stateAddr ≠ some 2) :
    Control.gateByte s stateAddr ≠ some 2 := by
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, _, _, stay, noAnch⟩ := since
  have st := start eq inv0 dec sel0 anch stay
  subst eq
  rw [← List.reverse_reverse rest] at inv src stay noAnch
  exact not2_suffix_revS r off step vals h0 e0 st rest.reverse inv src stay noAnch

end ProvableZdr.Gate.Proof.Pid1Entries.State
