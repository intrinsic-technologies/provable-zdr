import ProvableZdr.Gate.Proof.Sub.Kept.Check

/-! # Checking `Row.closed` one span at a time

On a real row a single `decide +kernel` of `r.closed = true` runs out of memory: the kernel keeps
every reduction of one declaration. `kept_closed r` proves `r.closed = true` with one
`decide +kernel` per live span instead; each `decide +kernel` is checked as its own auxiliary
lemma, so the memory of one span is freed before the next. Use it as

```
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem myRow_closed : myRow.closed = true := by kept_closed myRow
```

`myRow` must be a definition whose `live` field unfolds (by `simp only [myRow]`, with list
appends of literal lists) to a literal list of spans. -/

namespace ProvableZdr.Gate.Proof
namespace Sub.Kept

/-- `Row.closed` from its three parts. -/
theorem Row.closed_of_live {r : Row}
    (bytes : r.bytes.all (fun b => decide (0x408000 ≤ b.1) && decide (b.2 ≤ 0x554728)) = true)
    (anchors : r.anchors.all anchorOK = true) (live : r.live.all (liveOK r) = true) :
    r.closed = true := by
  simp only [Row.closed, bytes, anchors, live, Bool.and_self]

theorem all_cons_intro {α} {f : α → Bool} {a : α} {l : List α} (ha : f a = true)
    (hl : l.all f = true) : (a :: l).all f = true := by
  simp [ha, hl]

theorem all_nil_intro {α} {f : α → Bool} : ([] : List α).all f = true := rfl

/-- `kept_spans`: close `[p₁, …, pₙ].all f = true`, one `decide +kernel` per element. A failing
element stops here with `decide`'s error on that element. -/
syntax "kept_spans" : tactic

macro_rules
  | `(tactic| kept_spans) => `(tactic| first
      | with_reducible exact all_nil_intro
      | (refine all_cons_intro ?_ ?_
         · decide +kernel
         · kept_spans))

/-- `kept_closed r`: prove `r.closed = true`, one `decide +kernel` per live span. -/
syntax "kept_closed " ident : tactic

macro_rules
  | `(tactic| kept_closed $r:ident) => `(tactic| (
      refine Row.closed_of_live (by decide +kernel) (by decide +kernel) ?_
      conv => lhs; arg 1; simp only [$r:ident, List.cons_append, List.nil_append, List.append_nil]
      kept_spans))

end Sub.Kept
end ProvableZdr.Gate.Proof
