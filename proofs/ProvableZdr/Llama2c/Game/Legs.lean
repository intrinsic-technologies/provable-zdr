import ProvableZdr.Llama2c.Pipe.Site

namespace ProvableZdr.Llama2c.Composition

open LinuxUser ProvableZdr.Spec ProvableZdr.Spec.Llama2c

/-- Additional caller resources carried at the physical boundaries. This is
    the physical-state counterpart to Control.Main.Run.Plan.holds. -/
abbrev Carry := Launch → Cut → KernelState → Prop

def Here (carry : Carry) (l : Launch) (c : Cut) (s : KernelState) : Prop :=
  At l c s ∧ carry l c s ∧ PipeFrame l s ∧ CutCharge l s

def Leg (carry : Carry) (l : Launch) (a b : Cut) : Prop :=
  Nonempty (Segment l.initial l.tid l.ports (Here carry l a) (Here carry l b))

def Finish (carry : Carry) (l : Launch) : Prop :=
  Nonempty (Segment l.initial l.tid l.ports (Here carry l .exit) (fun _ => False))

inductive Site where
  | weights | state | tokenizer | sampler | chat | freeSampler | freeTokenizer | freeTransformer

def Site.entry : Site → Cut
  | .weights => .weights | .state => .state | .tokenizer => .tokenizer | .sampler => .sampler
  | .chat => .chat | .freeSampler => .freeSampler | .freeTokenizer => .freeTokenizer
  | .freeTransformer => .freeTransformer

def Site.back : Site → Cut
  | .weights => .weightsBack | .state => .transformerBack | .tokenizer => .tokenizerBack
  | .sampler => .samplerBack | .chat => .chatBack | .freeSampler => .samplerFreed
  | .freeTokenizer => .tokenizerFreed | .freeTransformer => .transformerFreed

/-- Machine-facing specialization of a returning call contract. All entries at
    this site share a budget. Each individual return pops its own stack and
    resumes at its own checked return word. Segment checks every step and every
    completed syscall, including exceptional exits before the normal return. -/
def SatisfiesCallsAt (carry : Carry) (l : Launch) (c : Site) : Prop :=
  ∃ cost, ∀ s, Here carry l c.entry s →
    Word s (reg s .rsp) 8 c.back.pc.toNat →
    ∃ seg : Segment l.initial l.tid l.ports (fun t => t = s)
      (fun t => Here carry l c.back t ∧ reg t .rsp = reg s .rsp + 8), seg.cost ≤ cost

private theorem returnWord {carry : Carry} {l : Launch} (c : Site) {s : KernelState}
    (here : Here carry l c.entry s) : Word s (reg s .rsp) 8 c.back.pc.toNat := by
  have layout := here.1.2.1
  cases c <;> first | exact layout | exact layout.1 | exact layout.2

theorem callWon {carry : Carry} {l : Launch} {c : Site} {tail : Nat}
    (row : SatisfiesCallsAt carry l c)
    (k : ∀ t, Here carry l c.back t → Won l.initial l.tid l.ports t tail) :
    ∃ cost, ∀ s, Here carry l c.entry s → Won l.initial l.tid l.ports s cost := by
  obtain ⟨cost, body⟩ := row
  refine ⟨cost + tail, fun s hs => ?_⟩
  obtain ⟨seg, bound⟩ := body s hs (returnWord c hs)
  obtain ⟨g, j, le, live⟩ := seg.resume (fun t h => k t h.1) s rfl
  exact ⟨g, j, by omega, live⟩

/-- A route either closes in musl exit, crosses an inline segment, or runs one
    returning callee. Each constructor consumes a distinct physical proof. -/
inductive Route (carry : Carry) (l : Launch) : Cut → Prop where
  | exit : Finish carry l → Route carry l .exit
  | leg {a b : Cut} : Leg carry l a b → Route carry l b → Route carry l a
  | call (c : Site) : SatisfiesCallsAt carry l c → Route carry l c.back → Route carry l c.entry

theorem Route.won {carry : Carry} {l : Launch} {c : Cut} (route : Route carry l c) :
    ∃ budget, ∀ s, Here carry l c s → Won l.initial l.tid l.ports s budget := by
  induction route with
  | exit last =>
    obtain ⟨seg⟩ := last
    exact ⟨_, seg.resume (tail := 0) (fun _ h => h.elim)⟩
  | leg leg _ ih =>
    obtain ⟨seg⟩ := leg
    obtain ⟨_, suffix⟩ := ih
    exact ⟨_, seg.resume suffix⟩
  | call c row _ ih =>
    obtain ⟨_, suffix⟩ := ih
    exact callWon row suffix

end ProvableZdr.Llama2c.Composition
