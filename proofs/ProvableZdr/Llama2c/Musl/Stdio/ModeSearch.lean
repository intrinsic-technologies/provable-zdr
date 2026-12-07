import ProvableZdr.Llama2c.Musl.Fn.Strchr

/-! The four strchr calls used to validate and decode the release fopen mode. -/

namespace ProvableZdr.Llama2c.Musl.Stdio.ModeSearch
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev Ptr := BitVec 64
abbrev allowed : Ptr := 0x413125

inductive Key where
  | validate | plus | exclusive | cloexec
  deriving DecidableEq

def Key.char : Key → Ptr
  | .validate => 114
  | .plus => 43
  | .exclusive => 120
  | .cloexec => 101

def Key.stop : Key → Nat
  | .validate => 0
  | _ => 2

def Key.ptr (k : Key) (mode : Ptr) := if k = .validate then allowed else mode
def Key.answer (k : Key) : Ptr := if k = .validate then allowed else 0

/-- Both literals include room for the aligned word load in __strchrnul. -/
structure Literals (m : KernelData) (mode : Ptr) : Prop where
  tableRead : Readable m allowed 8
  tableHead : memLoad m allowed 8 = 114
  modeRead : Readable m mode 10
  readMode : memLoad m mode 8 = 114
  binary : memLoad m (mode+1) 8 = 98
  nul : memLoad m (mode+2) 8 = 0

private theorem slice {m : KernelData} {p : Ptr} {n i len : Nat} (rd : Readable m p n)
    (start : i < n) (size : i+len ≤ n) : Readable m (p+BitVec.ofNat 64 i) len := by
  have addr := toNat_add_ofNat rd.1 start
  apply rd.sub <;> rw [addr] <;> omega

theorem Literals.span {m p} (h : Literals m p) (k : Key) :
    Strchrnul.Span m (k.ptr p) k.stop (k.char.setWidth 8) := by
  cases k with
  | validate =>
    refine ⟨?_,?_,?_,Or.inr ?_⟩
    · intro i hi; exact slice h.tableRead (by change i≤0 at hi; omega) (by change i≤0 at hi; omega)
    · intro i hi _; exact slice h.tableRead (by change i≤0 at hi; omega) (by change i≤0 at hi; omega)
    · intro i hi; change i<0 at hi; omega
    · simpa [Key.ptr, Key.stop, Strchrnul.Offset, Key.char] using h.tableHead
  | plus | exclusive | cloexec =>
    all_goals refine ⟨?_,?_,?_,Or.inl h.nul⟩
    all_goals first
      | intro i hi; exact slice h.modeRead (by change i≤2 at hi; omega) (by change i≤2 at hi; omega)
      | intro i hi _; exact slice h.modeRead (by change i≤2 at hi; omega) (by change i≤2 at hi; omega)
      | intro i hi; change i<2 at hi
        have cases' : i=0 ∨ i=1 := by omega
        rcases cases' with rfl | rfl
        · rw [show Strchrnul.Offset _ 0 = p from by simp [Strchrnul.Offset, Key.ptr],h.readMode]; decide
        · change memLoad m (p+1) 8 ≠ 0 ∧ memLoad m (p+1) 8 ≠ _
          rw [h.binary]; decide

structure Context extends Call where
  mode : Ptr
  key : Key

abbrev search (c : Context) : Strchrnul.Context := ⟨c.toCall,c.key.stop⟩
abbrev spills (c : Context) : List (Strchr.Slot × Ptr) :=
  [(1,word c.args 3),(2,Strchr.returnPC),(3,c.key.char)]

structure Ready (c : Context) : Prop where
  ptr : word c.args 7 = c.key.ptr c.mode
  char : word c.args 6 = c.key.char
  literals : Literals c.mem c.mode
  ret : c.Returnable
  room : Room 4 c.toCall
  apart : ∀ i ≤ c.key.stop, ∀ k ∈ spills c,
    Apart c.mem (Strchrnul.Offset (c.key.ptr c.mode) i) 1 (slot c.toCall k.1) 8

theorem saved {c : Context} (h : Ready c) : Strchr.finalSlots (search c) = spills c := by
  simp only [Strchr.finalSlots,Strchr.initialSlots,Strchr.childSlots,Strchr.argument,Strchrnul.needle,h.char,spills]
  cases c.key <;> rfl

private theorem data {c} (h : Ready c) : Strchr.Data (search c) := by
  refine ⟨?_,?_⟩
  · change Strchrnul.Span c.mem (word c.args 7) c.key.stop ((word c.args 6).setWidth 8)
    rw [h.ptr,h.char]; exact h.literals.span _
  · rw [saved h]; change ∀ i ≤ c.key.stop, ∀ k ∈ spills c, Apart c.mem _ 1 _ 8
    simpa only [Strchrnul.start,search,h.ptr] using h.apart

theorem answer {c} (h : Ready c) : Strchr.result (search c) = c.key.answer := by
  simp only [Strchr.result,Strchr.address,Strchrnul.start,Strchrnul.needle,h.ptr,h.char,Strchrnul.Offset]
  cases c.key with
  | validate =>
    change (if memLoad c.mem allowed 8=114 then allowed else 0)=allowed
    rw [h.literals.tableHead,ite_eq_left rfl]
  | plus | exclusive | cloexec =>
    all_goals change (if memLoad c.mem (c.mode+2) 8 = _ then c.mode+2 else 0)=0
    all_goals rw [h.literals.nul,ite_eq_right (by decide)]

def spec : FnSpec KernelData where
  Ctx := Context
  pre c v m := c.Holds v m ∧ Ready c
  post c o := c.Returns o ∧ word o.values 0 = c.key.answer ∧ o.store = save c.toCall (spills c) c.mem

/-- Both fopen validators find the first byte; the three optional flags are absent from rb. -/
theorem within : SatisfiesWithin image "strchr" spec (fun c => 9*c.key.stop+48) := by
  rintro c v m ⟨holds,h⟩
  obtain ⟨t,o,e,steps,ret,ax,mem⟩ := Strchr.within (search c) v m ⟨holds,h.ret,h.room,data h⟩
  exact ⟨t,o,e,steps,ret,ax.trans (answer h),by simpa only [Strchr.finalStore,saved h] using mem⟩

end ProvableZdr.Llama2c.Musl.Stdio.ModeSearch
