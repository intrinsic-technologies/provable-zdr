import ProvableZdr.Llama2c.RunState.Constructor.Values

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint AllInjective KeptBytes)
open Mallocng

/-- The local frame and the 128-byte RunState lie on opposite sides of the entry return word. -/
structure Geometry (c : Call) : Prop where
  floor : 128≤c.rsp.toNat
  above : c.rsp.toNat+8≤(word c.args 7).toNat
  limit : (word c.args 7).toNat+128≤Memory.userLimit

theorem Cell.bounds (a : Cell) : 0<a.span.2.2 ∧ a.span.2.2≤8 ∧
    a.span.2.1+a.span.2.2≤(if a.span.1 then 128 else 72) := by
  cases a with
  | object f => cases f <;> decide
  | localWord i => have := i.isLt;change 0<8 ∧ 8≤8 ∧ 8*i.val+8≤72;omega
  | heads | kv => decide

theorem Cell.position {c} (geo : Geometry c) (a : Cell) :
    (a.addr c).toNat=(if a.span.1 then (word c.args 7).toNat else c.rsp.toNat-120)+a.span.2.1 := by
  have bot : (c.rsp-120).toNat=c.rsp.toNat-120 := ProvableZdr.Llama2c.rsp_sub_toNat (a:=c.rsp) (by have := geo.floor;omega : 120≤c.rsp.toNat)
  have bounds := a.bounds
  have high := geo.limit
  have above := geo.above
  unfold Cell.addr
  by_cases obj : a.span.1=true
  · simp only [obj,ite_true] at bounds ⊢
    exact toNat_add_small (by unfold Memory.userLimit at high;omega)
  · simp only [Bool.not_eq_true] at obj
    simp only [obj,Bool.false_eq_true,ite_false] at bounds ⊢
    rw [←bot];exact toNat_add_small (by rw [bot];unfold Memory.userLimit at high;omega)

def Cell.range (c : Call) (a : Cell) : Range := (a.addr c,a.span.2.2)

theorem Cell.part {c} (geo : Geometry c) (a : Cell) :
    Within (a.range c) (if a.span.1 then (word c.args 7,128) else (c.rsp-120,72)) := by
  have floor := geo.floor
  have bot : (c.rsp-120).toNat=c.rsp.toNat-120 := ProvableZdr.Llama2c.rsp_sub_toNat (a:=c.rsp) (by omega : 120≤c.rsp.toNat)
  have b := a.bounds
  unfold Within Cell.range
  cases eq : a.span.1 <;> simp only [eq,Bool.false_eq_true,ite_false,ite_true] at b ⊢ <;>
    rw [a.position geo] <;> simp only [eq,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem Cell.disjoint {c} {a b : Cell} (geo : Geometry c) (dis : a.overlaps b=false) : NumDisjoint (a.range c) (b.range c) := by
  have x := a.bounds;have y := b.bounds;have low := geo.floor;have top := geo.above
  unfold NumDisjoint Cell.range
  dsimp only
  rw [a.position geo,b.position geo]
  unfold Cell.overlaps at dis
  cases l : a.span.1 <;> cases r : b.span.1 <;>
    simp only [l,r,Bool.false_eq_true,ite_false,ite_true,beq_self_eq_true,
      Bool.true_and,decide_eq_false_iff_not] at * <;> omega

def RegisterFacts (c : Call) (ptr : Pointers) (s : Values) (v : Regs) : Prop :=
  ∀ r e, s.regs r=some e → r.get v=e.read c ptr

def CellFacts (c : Call) (ptr : Pointers) (cells : Cell → Option ValueAt) (m : KernelData) : Prop :=
  ∀ a e, cells a=some e → memLoad m (a.addr c) a.width=(e.read c ptr).setWidth a.width

def Source.read (v : Regs) : Source → BitVec 64
  | .constant n => BitVec.ofNat 64 n | .reg r => r.get v

theorem Source.correct {c ptr s v e} (regs : RegisterFacts c ptr s v) {arg : Source}
    (known : arg.lookup s=some e) : arg.read v=e.read c ptr := by
  cases arg with
  | constant n => cases known;rfl
  | reg r => exact regs _ _ known

def store (c : Call) (v : Regs) (m : KernelData) (w : Cell × Source) : KernelData :=
  memStore m (w.1.addr c) ((w.2.read v).setWidth w.1.width)

def WritableCells (c : Call) (m : KernelData) : Prop :=
  ∀ a : Cell, Writable Img.image.code m (a.addr c) a.span.2.2

theorem Cell.bytes (a : Cell) : a.width/8=a.span.2.2 := by unfold Cell.width;omega

theorem store_correct {c ptr s cells v m} (geo : Geometry c) (regs : RegisterFacts c ptr s v)
    (facts : CellFacts c ptr cells m) (wr : WritableCells c m) (inj : AllInjective m) (w : Cell × Source) :
    CellFacts c ptr (writeCell s cells w) (store c v m w) := by
  intro a e known
  by_cases same : a=w.1
  · subst a
    simp only [writeCell,ite_true] at known
    have val := Source.correct regs known
    have read := memLoad_memStore_kernel Img.image.code m (w.1.addr c)
      (by unfold Cell.width;omega) (by have := w.1.bounds;unfold Cell.width;omega)
      ((w.2.read v).setWidth w.1.width) (w.1.bytes ▸ wr w.1)
    exact read.trans (congrArg (BitVec.setWidth w.1.width) val)
  · simp only [writeCell,ite_eq_right same] at known
    cases overlap : a.overlaps w.1 with
    | true => simp [overlap] at known
    | false =>
      simp only [overlap,Bool.false_eq_true,ite_false] at known
      apply Eq.trans _ (facts _ _ known)
      unfold store
      apply (KeptBytes.store m (w.1.addr c) ((w.2.read v).setWidth w.1.width)).load_disj inj
      · rw [a.bytes];exact (wr a).1
      · intro site member;obtain rfl := List.mem_singleton.mp member
        rw [a.bytes,w.1.bytes];exact ⟨(wr w.1).1,Cell.disjoint geo overlap⟩

theorem stores_correct {c ptr s v} (geo : Geometry c) (regs : RegisterFacts c ptr s v) {ws : List (Cell × Source)}
    {m cells} (facts : CellFacts c ptr cells m) (wr : WritableCells c m) (inj : AllInjective m) :
    CellFacts c ptr (ws.foldl (writeCell s) cells) (ws.foldl (store c v) m) := by
  induction ws generalizing cells m with
  | nil => exact facts
  | cons w xs ih =>
    have edit := KeptBytes.store m (w.1.addr c) ((w.2.read v).setWidth w.1.width)
    exact ih (store_correct geo regs facts wr inj w) (fun a => edit.writable (wr a)) (inj.of_space edit.space)

theorem actual_stores {c v} (state : word v 3=word c.args 7) (sp : word v 4=c.rsp-120) (f : Field) (m : KernelData) :
    (stores f).foldl (store c v) m=f.spill v m := by
  have start : BitVec.ofNat 64 (8*Field.x.ctorIdx)=0 := rfl
  cases f <;> simp [stores,Field.spill,store,Cell.addr,Cell.span,Cell.width,Field.offset,start,
    Register.get,Source.read,sp,state] <;> rfl

end ProvableZdr.Llama2c.RunState.Constructor
