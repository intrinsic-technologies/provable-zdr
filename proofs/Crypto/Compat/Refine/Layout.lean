import Crypto.Compat.Lift.Program
import X86Proofs.Refine.Store
import X86Proofs.Refine.LayoutAttr

/-!
# Layouts: where a user IR's values live in a lifted program

A **layout** (`docs/design/cfg-lifting.md`, "Refinement") relates a user IR (UIR: a CFG program `P`
with dialect `D` over the downstream's own values and store, with its own calls and returns) to a
lifted program `lifted` (`Lift/IR.lean`). It is a value, so the relation between the two levels is
defined from it once (`Layout.StateRel`), and `prevm_x86_refine` (`Refine/Tactic.lean`) reads it to prove
the simulation a UIR block at a time (`Layout.simulation`, `Refine/Simulation.lean`). A layout of
functions with generated frames is `Layout.withFrame` of a core (`Refine/Frame.lean`).

Per UIR label `l` a layout gives:
- `start l`, the lifted label the UIR block starts at;
- `Params l`, the values a UIR location there carries (a structure, whose fields `prevm_x86_refine` names
  the hypotheses after), and `args l p`, `store l p`, the UIR location they make;
- `atoms l c p`, what the lifted location holds, given the **context** `c` of the call the location
  is in (the constants of one activation: the stack pointer at entry, the return address, the
  callee-saved registers' values, the memory at entry) and the parameters `p`, as a list of
  `Atom`s:
  - `reg r v`: register `r` (a position of `Lift/Reg.lean`, 0–15 the general-purpose registers)
    holds `v` (`Atom.gpr r x` for a 64-bit `x`), which `prevm_x86_refine` substitutes;
  - `low r w v`: the low `w` bits of register `r` are `v` (a 32-bit value in a register whose upper
    half is unknown, as a `u32` argument), which `prevm_x86_refine` rewrites the register's reads with;
  - `mem a w v`: the `w` bits at `a` are `v`;
  - `words a w vs`: the words `vs` of `w` bits at `a` (`WordsAt`);
  - `readable a len`, `writable a len`: the guards of the loads, and of the stores, inside the `len`
    bytes at `a` hold (`Readable`, `Writable`, `Refine/Store.lean`);
  - `fact p`: a proposition about the context and the parameters.

For a whole activation: `original c` and `regions c`, the memory at its entry and the regions it may
write (the lifted store keeps a `RamWriteFrame` of them), and for its return: `Result`, `output r`
(the UIR output), `retAddr c` (the address its `ret` pops) and `done c r`, the atoms of the lifted
program's returned registers and store.

**Relations.**
- `Layout.Rel L code c u l`: `l` is at `start u.label`, `u`'s arguments and store are `args` and
  `store` of some parameters `p` whose atoms hold of `l`, and `l`'s store keeps the frame.
- `Layout.RetRel L code c uo lo`: a UIR return `uo` is the lifted return `lo`: tagged with the
  return address, `uo` is `output r` with the done atoms of `r` holding of `lo`, and the frame kept.
- `Layout.Resumes L code c' c uf lf`: after a call whose callee runs in context `c'`, from the caller in
  context `c`: whatever the callee returns (`Ret c'`), the lifted frame `lf` accepts it if the UIR
  frame `uf` does, and the two frames resume related (`Rel c`).
- `Layout.StateRel L code c₀ u l`: a UIR state and a lifted state: the locations related in some
  context `c`, and the stacks frame by frame (`StackRel`), each frame's resumption related in its
  caller's context, the outermost caller's being `c₀`.

**A block's obligation** (`Layout.BlockSimulation L code label`): from every UIR location at `label`
related in a context `c` to a lifted location `l`, the lifted program matches the UIR block's
transfer (`Layout.MatchedBy`), running blocks that jump (`JumpRun`) from `l`:
- a UIR jump to `u`: to a location related to `u` (`Ahead`);
- a UIR call of `u` pushing `uf`: to a block that calls a location related to `u` in some context
  `c'`, pushing a frame `lf` with `Resumes c' c uf lf`;
- a UIR return: to a block that returns with `Ret c`.

`Ahead E l` is that the run reaches a location with `E`; `Onward E fin t`, that a block's transfer
`t` goes on to one (a jump), or is a final transfer with `fin` (a call, a return); `prevm_x86_refine`
runs a block at a time with them (`Ahead.here`, `Ahead.of_step`, `Onward.guard`, `Onward.ite`,
`Refine/Lemma/Layout.lean`).
-/

namespace X86Proofs.PreVMRefine

open X86Proofs.Refine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift Prelude

/-! ### Atoms -/

/-- One fact about a lifted location's registers and memory (`Layout`). -/
inductive Atom where
  | reg (r : Fin legacyRegCount) (v : Value)
  | low (r : Fin legacyRegCount) (width : Nat) (v : BitVec width)
  | mem (address : BitVec 64) (width : Nat) (value : BitVec width)
  | words (address : BitVec 64) (width : Nat) {n : Nat} (values : Vector (BitVec width) n)
  | readable (address : BitVec 64) (length : Nat)
  | writable (address : BitVec 64) (length : Nat)
  | fact (p : Prop)

/-- General-purpose register `r` holds the 64-bit value `v`. -/
abbrev Atom.gpr (r : Fin legacyRegCount) (v : BitVec 64) : Atom := .reg r ⟨64, v⟩

/-- An atom holds of lifted registers `args` and memory `mem`, on the program's code `code`. -/
def Atom.Holds (code : CodeMap) (args : Values Value legacyRegCount) (mem : Ram) : Atom → Prop
  | .reg r v => args[r] = v
  | .low r w v => args[r].get w = v
  | .mem a w v => memLoad mem a w = v
  | .words a w vs => WordsAt mem a w vs
  | .readable a len => Readable mem a len
  | .writable a len => Writable code mem a len
  | .fact p => p

/-- Every atom of a list holds. -/
def Atom.All (code : CodeMap) (args : Values Value legacyRegCount) (mem : Ram) : List Atom → Prop
  | [] => True
  | a :: as => a.Holds code args mem ∧ Atom.All code args mem as

/-! ### Layouts -/

/-- A layout of the UIR program `P` with dialect `D` (which fixes its values and store) in the
lifted program `lifted`, with contexts `Ctx`. -/
structure Layout {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat}
    {results : Nat} (P : Program UOp ULabel usig results) (D : Dialect UOp UValue UStore)
    (lifted : Lifted) (Ctx : Type) where
  /-- The lifted label each UIR block starts at. -/
  start : ULabel → lifted.Label
  /-- The values a UIR location at the label carries. -/
  Params : ULabel → Type
  /-- The UIR arguments they make. -/
  args : (l : ULabel) → Params l → Values UValue (usig l)
  /-- The UIR store they make. -/
  store : (l : ULabel) → Params l → UStore
  /-- What the lifted location at `start l` holds. -/
  atoms : (l : ULabel) → Ctx → Params l → List Atom
  /-- What a UIR return carries. -/
  Result : Type
  /-- The UIR output it makes. -/
  output : Result → Output UValue UStore results
  /-- What the lifted program's return holds. -/
  done : Ctx → Result → List Atom
  /-- The address an activation's `ret` pops. -/
  retAddr : Ctx → BitVec 64
  /-- The memory at an activation's entry. -/
  original : Ctx → Ram
  /-- Where an activation may write. -/
  regions : Ctx → List MemoryRegion

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {lifted : Lifted}
  {Ctx : Type}

/-- A UIR location and a lifted one in an activation with context `c`. -/
structure Layout.Rel (L : Layout P D lifted Ctx) (code : CodeMap) (c : Ctx)
    (u : Location UValue UStore ULabel usig) (l : lifted.Location) : Prop where
  label : l.label = L.start u.label
  params : ∃ p, u.arguments = L.args u.label p ∧ u.store = L.store u.label p ∧
    Atom.All code l.arguments l.store (L.atoms u.label c p)
  frame : RamWriteFrame (L.original c) l.store (L.regions c)

/-- A UIR return and a lifted one from an activation with context `c`. -/
structure Layout.RetRel (L : Layout P D lifted Ctx) (code : CodeMap) (c : Ctx)
    (uo : Output UValue UStore results) (lo : Output Value Ram legacyRegCount) : Prop where
  tag : lo.tag = some ⟨64, L.retAddr c⟩
  result : ∃ r, uo = L.output r ∧ Atom.All code lo.values lo.store (L.done c r)
  frame : RamWriteFrame (L.original c) lo.store (L.regions c)

/-- After a call whose callee runs with context `c'`, by a caller with context `c`: every return of
the callee resumes the two frames related, the lifted one accepting it where the UIR one does. -/
def Layout.Resumes (L : Layout P D lifted Ctx) (code : CodeMap) (c' c : Ctx)
    (uf : CFG.StackFrame UValue ULabel usig results) (lf : lifted.StackFrame) : Prop :=
  ∀ uo lo, L.RetRel code c' uo lo → uf.Accepts D uo.tag = true →
    lf.Accepts (dialect (σ := Ram) code) lo.tag = true ∧ L.Rel code c (uf.resume uo) (lf.resume lo)

/-! ### Running the lifted program -/

/-- The lifted program runs from `l` to `l'` along blocks that jump. -/
inductive JumpRun (lifted : Lifted) (code : CodeMap) :
    lifted.Location → lifted.Location → Prop where
  | refl (l : lifted.Location) : JumpRun lifted code l l
  | jump {l l' l'' : lifted.Location} : lifted.program.runBlock (dialect (σ := Ram) code) l = .jump l' →
      JumpRun lifted code l' l'' → JumpRun lifted code l l''

/-- From `l`, the lifted program runs along jumps to a location with `E`. -/
def Ahead (lifted : Lifted) (code : CodeMap) (E : lifted.Location → Prop) (l : lifted.Location) :
    Prop :=
  ∃ l', JumpRun lifted code l l' ∧ E l'

/-- A block's transfer `t` goes on to a location from which the program runs to one with `E` (a
jump), or is a final transfer with `fin`. -/
def Onward (lifted : Lifted) (code : CodeMap) (E : lifted.Location → Prop)
    (fin : Transfer Value Ram lifted.Label signature legacyRegCount → Prop) :
    Transfer Value Ram lifted.Label signature legacyRegCount → Prop
  | .jump l => Ahead lifted code E l
  | t => fin t

/-- A call of a location and a frame with `Q`. -/
def CallTo {lifted : Lifted} (Q : lifted.Location → lifted.StackFrame → Prop) :
    Transfer Value Ram lifted.Label signature legacyRegCount → Prop
  | .call l fr => Q l fr
  | _ => False

/-- A return with `Q`. -/
def ReturnOf {lifted : Lifted} (Q : Output Value Ram legacyRegCount → Prop) :
    Transfer Value Ram lifted.Label signature legacyRegCount → Prop
  | .returned o => Q o
  | _ => False

/-! ### Block obligations -/

/-- What the lifted program, from `l`, must do to match a UIR block's transfer in an activation with
context `c`: a jump by a run to a related location; a call by a run to a block that calls a related
location, in some context, pushing a frame that resumes related; a return by a run to a block that
returns related. A stuck block asks nothing. -/
def Layout.MatchedBy (L : Layout P D lifted Ctx) (code : CodeMap) (c : Ctx) (l : lifted.Location) :
    Transfer UValue UStore ULabel usig results → Prop
  | .jump u => Ahead lifted code (L.Rel code c u) l
  | .call u uf => Ahead lifted code (fun l' => CallTo (fun l'' lf =>
      ∃ c', L.Rel code c' u l'' ∧ L.Resumes code c' c uf lf)
        (lifted.program.runBlock (dialect (σ := Ram) code) l')) l
  | .returned uo => Ahead lifted code (fun l' =>
      ReturnOf (L.RetRel code c uo) (lifted.program.runBlock (dialect (σ := Ram) code) l')) l
  | .stuck => True

/-- Block `label` of the UIR is matched by the lifted program: from every UIR location at `label`
related in a context `c` to a lifted location `l`, the lifted program matches the block's
transfer. -/
def Layout.BlockSimulation (L : Layout P D lifted Ctx) (code : CodeMap) (label : ULabel) : Prop :=
  ∀ (c : Ctx) (arguments : Values UValue (usig label)) (store : UStore) (l : lifted.Location),
    L.Rel code c ⟨label, arguments, store⟩ l →
      L.MatchedBy code c l (P.runBlock D ⟨label, arguments, store⟩)

end X86Proofs.PreVMRefine
