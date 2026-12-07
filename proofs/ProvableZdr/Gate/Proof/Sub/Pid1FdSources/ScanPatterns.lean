import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanWalk

/-! # Finite register patterns for the descriptor iterator

A pattern records the known registers and the number of cleared words. Each
control-flow edge checks that a destination pattern follows by substitution of
the measured register updates. The branch guard removes impossible patterns.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs

abbrev W := BitVec 64

inductive Field where
  | reg (r : Syntax.Reg)
  | byte (r : Syntax.Reg)
  | zero
  deriving DecidableEq, Repr

def flagWord (b : Bool) : W := if b then 1 else 0

def Field.get (ctx : ThreadContext) : Field → W
  | .reg r => ctx.get r
  | .byte r => ((ctx.get r).setWidth 8).setWidth 64
  | .zero => flagWord (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF

abbrev Binding := Field × W

structure Pattern where
  cleared : Nat
  values : List Binding
  deriving DecidableEq, Repr

def Pattern.Holds (p : Pattern) (ctx : ThreadContext) (s : KernelState) : Prop :=
  Cleared s p.cleared ∧ ∀ b ∈ p.values, b.1.get ctx = b.2

theorem Pattern.known {p : Pattern} {ctx s f v} (old : p.Holds ctx s)
    (hit : p.values.lookup f = some v) : Field.get ctx f = v :=
  old.2 (f,v) (by
    generalize hValues : p.values = values at *
    clear old hValues
    induction values with
    | nil => simp at hit
    | cons pair tail ih =>
      obtain ⟨key,value⟩ := pair
      rw [List.lookup_cons] at hit
      split at hit
      · rename_i eq
        obtain rfl : f = key := by simpa using eq
        cases hit
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hit))

inductive Expr where
  | literal (v : W)
  | field (f : Field)
  | add (a b : Expr)
  | eq (a b : Expr)
  | bit (a : Expr)
  deriving Repr

def Expr.eval (get : Field → W) : Expr → W
  | .literal v => v
  | .field f => get f
  | .add a b => a.eval get + b.eval get
  | .eq a b => flagWord (a.eval get == b.eval get)
  | .bit a => a.eval get &&& 1

def Expr.known (p : Pattern) : Expr → Option W
  | .literal v => some v
  | .field f => p.values.lookup f
  | .add a b => return (← a.known p) + (← b.known p)
  | .eq a b => return flagWord ((← a.known p) == (← b.known p))
  | .bit a => return (← a.known p) &&& 1

theorem Expr.sound {p : Pattern} {ctx s} (old : p.Holds ctx s) (e : Expr) {v}
    (known : e.known p = some v) : e.eval (Field.get ctx) = v := by
  induction e generalizing v with
  | literal => exact Option.some.inj known
  | field => exact Pattern.known old known
  | add a b left right =>
    cases x : a.known p <;> cases y : b.known p <;> simp [Expr.known,x,y] at known
    simpa only [Expr.eval, left x, right y] using known
  | eq a b left right =>
    cases x : a.known p <;> cases y : b.known p <;> simp [Expr.known,x,y] at known
    simpa only [Expr.eval, left x, right y] using known
  | bit a ih =>
    cases x : a.known p <;> simp [Expr.known,x] at known
    exact (congrArg (fun a : W => a &&& 1) (ih x)).trans known

/-- An instruction either gives a new expression for a field, forgets it,
or keeps its old value. Flags are forgotten except at measured comparisons. -/
structure Update where
  assign : List (Field × Expr) := []
  forget : List Field := []

def Update.rhs (u : Update) (f : Field) : Option Expr :=
  match u.assign.lookup f with
  | some e => some e
  | none => if f == .zero || u.forget.contains f then none else some (.field f)

def Update.Preserves (u : Update) (fields : List Field) (before after : ThreadContext) : Prop :=
  ∀ f ∈ fields, ∀ e, u.rhs f = some e → f.get after = e.eval (Field.get before)

def compatible (p : Pattern) (guard : Option Binding) : Bool :=
  match guard with
  | none => true
  | some (f,v) => (p.values.lookup f).all (· == v)

def guarded (ctx : ThreadContext) (guard : Option Binding) : Prop :=
  match guard with
  | none => True
  | some (f,v) => f.get ctx = v

private theorem compatible_of {p ctx s guard} (old : p.Holds ctx s)
    (match_ : guarded ctx guard) : compatible p guard = true := by
  cases guard with
  | none => rfl
  | some b =>
    obtain ⟨f,v⟩ := b
    change f.get ctx = v at match_
    cases k : p.values.lookup f with
    | none => simp [compatible,k]
    | some x => simp [compatible,k,(Pattern.known old k).symm.trans match_]

/-- Substitution of the instruction's updates supplies every destination field. -/
def covers (fields : List Field) (u : Update) (old new : Pattern) : Bool :=
  new.values.all fun b => fields.contains b.1 && ((u.rhs b.1).bind (Expr.known old) == some b.2)

def checked (fields : List Field) (u : Update) (guard : Option Binding) (store : Bool)
    (rows next : List Pattern) : Bool :=
  rows.all fun p => !compatible p guard || next.any fun q =>
    (q.cleared == p.cleared + store.toNat) && covers fields u p q

def HasPattern (rows : List Pattern) (ctx : ThreadContext) (s : KernelState) : Prop :=
  ∃ p ∈ rows, p.Holds ctx s

theorem advance {fields u guard store rows next ctx ctx' s t}
    (cert : checked fields u guard store rows next = true) (condition : guarded ctx guard)
    (regs : u.Preserves fields ctx ctx')
    (bytes : ∀ p ∈ rows, p.Holds ctx s → Cleared t (p.cleared + store.toNat))
    (old : HasPattern rows ctx s) : HasPattern next ctx' t := by
  obtain ⟨p,mem,source⟩ := old
  have ok := List.all_eq_true.mp cert _ mem
  rw [compatible_of source condition] at ok
  obtain ⟨q,qmem,pass⟩ := List.any_eq_true.mp ok
  obtain ⟨count,covered⟩ := Bool.and_eq_true_iff.mp pass
  refine ⟨q,qmem,beq_iff_eq.mp count ▸ bytes p mem source,?_⟩
  intro b bm
  obtain ⟨field,assignment⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp covered _ bm)
  obtain ⟨e,rhs,value⟩ := Option.bind_eq_some_iff.mp (beq_iff_eq.mp assignment)
  exact (regs _ (List.contains_iff_mem.mp field) _ rhs).trans (e.sound source value)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan
