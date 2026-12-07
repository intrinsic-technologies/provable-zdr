import ProvableZdr.Llama2c.RunState.Plan

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Call Regs word)

inductive Register where
  | rax | rbp | rsi | r12 | r13 | r14 | r15
  deriving DecidableEq

inductive Cell where
  | object (field : Field)
  | localWord (i : Fin 8)
  | heads | kv
  deriving DecidableEq

/-- Local qwords are indexed from the post-prologue RSP. The two 32-bit fields are heads and kv_dim. -/
def Cell.span : Cell → Bool × Nat × Nat
  | .object f => (true,f.offset,8)
  | .localWord i => (false,8*i.val,8)
  | .heads => (false,0,4)
  | .kv => (false,12,4)

def Cell.overlaps (a b : Cell) : Bool :=
  a.span.1 == b.span.1 &&
    decide (a.span.2.1 < b.span.2.1 + b.span.2.2 ∧ b.span.2.1 < a.span.2.1 + a.span.2.2)

def Cell.addr (c : Call) (a : Cell) : BitVec 64 :=
  (if a.span.1 then word c.args 7 else c.rsp-120)+BitVec.ofNat 64 a.span.2.1

def Cell.width (a : Cell) : Nat := 8*a.span.2.2

def Register.get (v : Regs) : Register → BitVec 64
  | .rax => word v 0 | .rbp => word v 5 | .rsi => word v 6 | .r12 => word v 12
  | .r13 => word v 13 | .r14 => word v 14 | .r15 => word v 15

inductive ValueAt where
  | constant (n : Nat) | config | pointer (f : Field)
  deriving DecidableEq

def ValueAt.read (c : Call) (ptr : Pointers) : ValueAt → BitVec 64
  | .constant n => BitVec.ofNat 64 n | .config => word c.args 6 | .pointer f => ptr f

inductive Source where
  | constant (n : Nat) | reg (r : Register)
  deriving DecidableEq

/-- The exact stores in each call block, in instruction order, before the return-address push. -/
def stores : Field → List (Cell × Source)
  | .x => [(.heads,.constant 32),(.kv,.constant 4096)]
  | .xb => [(.object .x,.reg .rax),(.localWord 7,.reg .rax)]
  | .xb2 => [(.object .xb,.reg .rax),(.localWord 6,.reg .rax)]
  | .hb => [(.object .xb2,.reg .rax),(.localWord 5,.reg .rax)]
  | .hb2 => [(.object .hb,.reg .rax),(.localWord 4,.reg .rax)]
  | .xq => [(.object .hb2,.reg .rax)]
  | .xs | .hs => []
  | .hq => [(.object .xq,.reg .r14),(.object .xs,.reg .rax)]
  | .q => [(.object .hq,.reg .r14),(.object .hs,.reg .rax)]
  | .k => [(.object .q,.reg .rax),(.localWord 3,.reg .rax)]
  | .v => [(.object .k,.reg .rax),(.localWord 2,.reg .rax)]
  | .att => [(.object .v,.reg .rax)]
  | .logits => [(.object .att,.reg .rax)]
  | .keyCache => [(.localWord 0,.reg .rax),(.object .logits,.reg .rax)]
  | .valueCache => [(.object .keyCache,.reg .rax)]

structure Values where
  regs : Register → Option ValueAt
  cells : Cell → Option ValueAt

def Source.lookup (s : Values) : Source → Option ValueAt
  | .constant n => some (.constant n) | .reg r => s.regs r

def writeCell (registers : Values) (cells : Cell → Option ValueAt) (w : Cell × Source) (a : Cell) : Option ValueAt :=
  if a=w.1 then w.2.lookup registers else if a.overlaps w.1 then none else cells a

def spilled (s : Values) (f : Field) := (stores f).foldl (writeCell s) s.cells

def step (s : Values) (f : Field) : Values := ⟨fun r => match r with
  | .rax => some (.pointer f)
  | .rsi => none
  | .rbp => match f with | .k | .att => some (.constant 4096) | .keyCache => some (.constant 536870912) | _ => s.regs .rbp
  | .r12 => if f=.valueCache then s.regs .rax else s.regs .r12
  | .r13 => match f with | .hb => some (.constant 11008) | .logits => s.regs .rax | _ => s.regs .r13
  | .r14 => match f with | .xs | .hs | .att => s.regs .rax | _ => s.regs .r14
  | .r15 => if f=.xq then s.regs .rax else s.regs .r15,spilled s f⟩

def initial : Values := ⟨fun r => match r with
  | .rbp => some (.constant 4096) | .rsi | .r12 => some .config | _ => none,fun _ => none⟩

def atLabel (i : Nat) : Values := (Field.all.take (i-1)).foldl step initial

theorem atFirst : atLabel 1=initial := rfl

theorem atNext (f : Field) : atLabel (f.label+1)=step (atLabel f.label) f := by cases f <;> rfl

theorem order_next (f : Field) : Field.all.take f.label=Field.all.take (f.label-1)++[f] := by cases f <;> rfl

theorem not_before (f : Field) : f∉Field.all.take (f.label-1) := by cases f <;> decide

theorem pointers_other (g : Grants) (new : Grant) {f} (ne : f≠new.field) : pointers (g++[new]) f=pointers g f := by
  unfold pointers
  rw [List.find?_append]
  simp [ne.symm]

theorem pointers_new (g : Grants) (new : Grant) (fresh : new.field∉g.map Grant.field) : pointers (g++[new]) new.field=new.ptr := by
  have gone : g.find? (fun e => e.field==new.field)=none := by
    apply List.find?_eq_none.mpr
    intro e he
    have ne : e.field≠new.field := fun eq => fresh (eq ▸ List.mem_map.mpr ⟨e,he,rfl⟩)
    simp [ne]
  simp [pointers,List.find?_append,gone]

end ProvableZdr.Llama2c.RunState.Constructor
