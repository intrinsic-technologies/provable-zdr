import Crypto.Compat.Refine.Layout
import X86Proofs.CFG.Eval
import X86Proofs.Lift.Lemma.Reg

/-!
# Layouts: lemmas

What `Layout.simulation` (`Refine/Simulation.lean`) and `prevm_x86_refine` (`Refine/Tactic.lean`) use:

- **Runs.** `JumpRun.reaches`: a run along jumps is a run of the lifted program's level, whatever
  the stack.
- **Running a block at a time.** `Ahead.here` (the location itself), `Ahead.of_step` (one block,
  then on from its transfer, `Onward`; `_jump`, `_call`, `_ret` towards each UIR transfer's
  target); `Onward.guard` (a guard that holds), `Onward.ite` (a branch, each way), `Onward.jump`
  (on to the next block), `Onward.call`, `Onward.returned` with `CallTo.intro`, `ReturnOf.intro`
  (the final transfer); `Layout.MatchedBy` on each UIR transfer (`matches_jump`, …), and
  `Layout.matches_ite`, a UIR branch each way.
- **Atoms** (simp set `refine_layout`): each atom's meaning (`holds_reg`, `holds_low`, …) and a
  list's (`all_nil`, `all_cons`); an appended list's (`Atom.all_append`).
- **Registers as variables.** `args_eq_vars`: a lifted location's 53 registers as a literal of
  variables, which `prevm_x86_refine` substitutes the layout's register atoms into.
-/

namespace X86Proofs.PreVMRefine

open X86Proofs.Refine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift Prelude

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {lifted : Lifted}
  {Ctx : Type}
  {code : CodeMap}

/-! ### Runs -/

/-- A run along jumps is a run of the lifted program's level, whatever the stack. -/
theorem JumpRun.reaches {l l' : lifted.Location} (h : JumpRun lifted code l l')
    (stack : List lifted.StackFrame) :
    (lifted.program.sem (dialect (σ := Ram) code)).Reaches ⟨l, stack⟩ ⟨l', stack⟩ := by
  induction h with
  | refl => exact .refl _
  | jump hs _ ih =>
    refine .step ?_ ih
    show (lifted.program.runBlock (dialect (σ := Ram) code) _).next (dialect (σ := Ram) code) stack = _
    rw [hs]
    rfl

/-! ### Running a block at a time -/

section Run

variable {E : lifted.Location → Prop}
  {fin : Transfer Value Ram lifted.Label signature legacyRegCount → Prop}

/-- No block: the location itself. -/
theorem Ahead.here {l : lifted.Location} (h : E l) : Ahead lifted code E l := ⟨l, .refl l, h⟩

/-- One block, then on from its transfer: `fin` of a block's transfer is `E` of its location. -/
theorem Ahead.of_step {l : lifted.Location}
    (hfin : ∀ l', fin (lifted.program.runBlock (dialect (σ := Ram) code) l') → E l')
    (h : Onward lifted code E fin (lifted.program.runBlock (dialect (σ := Ram) code) l)) :
    Ahead lifted code E l := by
  cases hs : lifted.program.runBlock (dialect (σ := Ram) code) l with
  | jump l' =>
    rw [hs] at h
    obtain ⟨l'', hr, he⟩ := h
    exact ⟨l'', .jump hs hr, he⟩
  | call l' fr => exact ⟨l, .refl l, hfin l (by rw [hs]; rw [hs] at h; exact h)⟩
  | returned o => exact ⟨l, .refl l, hfin l (by rw [hs]; rw [hs] at h; exact h)⟩
  | stuck => exact ⟨l, .refl l, hfin l (by rw [hs]; rw [hs] at h; exact h)⟩

/-- One block towards a location with `E` (a UIR jump's target). -/
theorem Ahead.of_step_jump {l : lifted.Location}
    (h : Onward lifted code E (fun _ => False) (lifted.program.runBlock (dialect (σ := Ram) code) l)) :
    Ahead lifted code E l :=
  Ahead.of_step (fun _ h => h.elim) h

/-- One block towards a block that calls with `Q`. -/
theorem Ahead.of_step_call {Q : lifted.Location → lifted.StackFrame → Prop} {l : lifted.Location}
    (h : Onward lifted code (fun l' => CallTo Q (lifted.program.runBlock (dialect (σ := Ram) code) l'))
      (CallTo Q)
      (lifted.program.runBlock (dialect (σ := Ram) code) l)) :
    Ahead lifted code (fun l' => CallTo Q (lifted.program.runBlock (dialect (σ := Ram) code) l')) l :=
  Ahead.of_step (fun _ h => h) h

/-- One block towards a block that returns with `Q`. -/
theorem Ahead.of_step_ret {Q : Output Value Ram legacyRegCount → Prop} {l : lifted.Location}
    (h : Onward lifted code (fun l' => ReturnOf Q (lifted.program.runBlock (dialect (σ := Ram) code) l'))
      (ReturnOf Q)
      (lifted.program.runBlock (dialect (σ := Ram) code) l)) :
    Ahead lifted code (fun l' => ReturnOf Q (lifted.program.runBlock (dialect (σ := Ram) code) l')) l :=
  Ahead.of_step (fun _ h => h) h

theorem Onward.jump {l : lifted.Location} (h : Ahead lifted code E l) :
    Onward lifted code E fin (.jump l) := h
theorem Onward.call {l : lifted.Location} {fr : lifted.StackFrame} (h : fin (.call l fr)) :
    Onward lifted code E fin (.call l fr) := h
theorem Onward.returned {o : Output Value Ram legacyRegCount} (h : fin (.returned o)) :
    Onward lifted code E fin (.returned o) := h

/-- A guard that holds. -/
theorem Onward.guard {g : Prop} [Decidable g]
    {x : Transfer Value Ram lifted.Label signature legacyRegCount} (hg : g)
    (h : Onward lifted code E fin x) : Onward lifted code E fin (if g then x else .stuck) := by
  simp only [hg, ↓reduceIte]
  exact h

/-- A branch, each way. -/
theorem Onward.ite {c : Prop} [Decidable c]
    {x y : Transfer Value Ram lifted.Label signature legacyRegCount}
    (hx : c → Onward lifted code E fin x) (hy : ¬c → Onward lifted code E fin y) :
    Onward lifted code E fin (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

end Run

theorem CallTo.intro {Q : lifted.Location → lifted.StackFrame → Prop} {l : lifted.Location}
    {fr : lifted.StackFrame} (h : Q l fr) :
    CallTo Q (.call l fr) := h
theorem ReturnOf.intro {Q : Output Value Ram legacyRegCount → Prop} {o : Output Value Ram legacyRegCount}
    (h : Q o) : ReturnOf (lifted := lifted) Q (.returned o) := h

/-! ### UIR transfers -/

section MatchedBy

variable {L : Layout P D lifted Ctx} {c : Ctx} {l : lifted.Location}

theorem Layout.matches_jump {u : Location UValue UStore ULabel usig} :
    L.MatchedBy code c l (.jump u) = Ahead lifted code (L.Rel code c u) l := rfl

theorem Layout.matches_call {u : Location UValue UStore ULabel usig}
    {uf : CFG.StackFrame UValue ULabel usig results} :
    L.MatchedBy code c l (.call u uf) = Ahead lifted code (fun l' => CallTo (fun l'' lf =>
      ∃ c', L.Rel code c' u l'' ∧ L.Resumes code c' c uf lf)
        (lifted.program.runBlock (dialect (σ := Ram) code) l')) l :=
  rfl

theorem Layout.matches_returned {uo : Output UValue UStore results} :
    L.MatchedBy code c l (.returned uo) =
      Ahead lifted code
        (fun l' => ReturnOf (L.RetRel code c uo) (lifted.program.runBlock (dialect (σ := Ram) code) l')) l :=
  rfl

theorem Layout.matches_stuck : L.MatchedBy code c l .stuck := trivial

/-- A UIR branch, matched each way. -/
theorem Layout.matches_ite {b : Prop} [Decidable b]
    {x y : Transfer UValue UStore ULabel usig results}
    (hx : b → L.MatchedBy code c l x) (hy : ¬b → L.MatchedBy code c l y) :
    L.MatchedBy code c l (if b then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

end MatchedBy

/-! ### Atoms -/

section Holds

variable (code : CodeMap) (args : Values Value legacyRegCount) (mem : Ram)

@[refine_layout] theorem holds_reg (r : Fin legacyRegCount) (v : Value) :
    (Atom.reg r v).Holds code args mem = (args[r] = v) := rfl
@[refine_layout] theorem holds_low (r : Fin legacyRegCount) (w : Nat) (v : BitVec w) :
    (Atom.low r w v).Holds code args mem = (args[r].get w = v) := rfl
@[refine_layout] theorem holds_mem (a : BitVec 64) (w : Nat) (v : BitVec w) :
    (Atom.mem a w v).Holds code args mem = (memLoad mem a w = v) := rfl
@[refine_layout] theorem holds_words (a : BitVec 64) (w : Nat) {n : Nat}
    (vs : Vector (BitVec w) n) : (Atom.words a w vs).Holds code args mem = WordsAt mem a w vs := rfl
@[refine_layout] theorem holds_readable (a : BitVec 64) (len : Nat) :
    (Atom.readable a len).Holds code args mem = Readable mem a len := rfl
@[refine_layout] theorem holds_writable (a : BitVec 64) (len : Nat) :
    (Atom.writable a len).Holds code args mem = Writable code mem a len := rfl
@[refine_layout] theorem holds_fact (p : Prop) : (Atom.fact p).Holds code args mem = p := rfl
@[refine_layout] theorem all_nil : Atom.All code args mem [] = True := rfl
@[refine_layout] theorem all_cons (a : Atom) (as : List Atom) :
    Atom.All code args mem (a :: as) = (a.Holds code args mem ∧ Atom.All code args mem as) := rfl

end Holds

/-- The atoms of an appended list: each part's. -/
theorem Atom.all_append {args : Values Value legacyRegCount} {mem : Ram} :
    ∀ as bs : List Atom, Atom.All code args mem (as ++ bs) ↔
      Atom.All code args mem as ∧ Atom.All code args mem bs
  | [], _ => by simp [Atom.All]
  | a :: as, bs => by
    simp only [List.cons_append, Atom.All, Atom.all_append as bs, and_assoc]

attribute [refine_layout] Atom.gpr List.cons_append List.nil_append List.append_nil

/-! ### Registers as variables -/

/-- A vector of 53 values (a lifted location's registers) as a literal of 53 variables (a list of
`::`, which a list literal of this length is not: it elaborates to a chain of `have`s). -/
theorem args_eq_vars (v : Vector Value legacyRegCount) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
      a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39
      a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 : Value,
      v = ⟨(a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 ::
        a14 :: a15 :: a16 :: a17 :: a18 :: a19 :: a20 :: a21 :: a22 :: a23 :: a24 :: a25 :: a26 ::
        a27 :: a28 :: a29 :: a30 :: a31 :: a32 :: a33 :: a34 :: a35 :: a36 :: a37 :: a38 :: a39 ::
        a40 :: a41 :: a42 :: a43 :: a44 :: a45 :: a46 :: a47 :: a48 :: a49 :: a50 :: a51 :: a52 ::
        []).toArray, rfl⟩ := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 ::
      a15 :: a16 :: a17 :: a18 :: a19 :: a20 :: a21 :: a22 :: a23 :: a24 :: a25 :: a26 :: a27 ::
      a28 :: a29 :: a30 :: a31 :: a32 :: a33 :: a34 :: a35 :: a36 :: a37 :: a38 :: a39 :: a40 ::
      a41 :: a42 :: a43 :: a44 :: a45 :: a46 :: a47 :: a48 :: a49 :: a50 :: a51 :: a52 :: [], _ =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31,
      a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47,
      a48, a49, a50, a51, a52, rfl⟩

/-- Cases on a lifted location's 53 registers: a literal of 53 variables (`prevm_x86_refine` substitutes
the layout's register atoms into it). -/
@[elab_as_elim] theorem args_cases {motive : Vector Value legacyRegCount → Prop}
    (h : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
      a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46
      a47 a48 a49 a50 a51 a52 : Value,
      motive ⟨(a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 ::
        a13 :: a14 :: a15 :: a16 :: a17 :: a18 :: a19 :: a20 :: a21 :: a22 :: a23 :: a24 :: a25 ::
        a26 :: a27 :: a28 :: a29 :: a30 :: a31 :: a32 :: a33 :: a34 :: a35 :: a36 :: a37 :: a38 ::
        a39 :: a40 :: a41 :: a42 :: a43 :: a44 :: a45 :: a46 :: a47 :: a48 :: a49 :: a50 :: a51 ::
        a52 :: []).toArray, rfl⟩)
    (v : Vector Value legacyRegCount) : motive v := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31,
    a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47,
    a48, a49, a50, a51, a52, rfl⟩ := args_eq_vars v
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _

end X86Proofs.PreVMRefine
