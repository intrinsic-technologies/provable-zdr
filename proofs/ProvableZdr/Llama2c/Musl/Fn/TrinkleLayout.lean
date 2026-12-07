import ProvableZdr.Llama2c.Musl.Fn.TrinkleCompare

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

structure Table where
  base : BitVec 64
  sp : BitVec 64
  lp : BitVec 64
  root : Tree
  words : Nat → List UInt8
  maxLength : Nat

inductive Scratch where
  | pc | high | offset | count | path (i : Fin 22)
  deriving DecidableEq

def Table.pathSlot (t : Table) (i : Nat) := t.sp+80+(BitVec.ofNat 64 i <<< 3)
def Table.range (t : Table) : Scratch → Range
  | .pc => (t.sp-8,8) | .high => (t.sp+8,8) | .offset => (t.sp+40,8)
  | .count => (t.sp+60,4) | .path i => (t.pathSlot i.val,8)
def Table.writes (t : Table) := [t.range .pc,t.range .high,t.range .offset,t.range .count] ++
  List.ofFn fun i : Fin 22 => t.range (.path i)

theorem Table.member (t : Table) (s : Scratch) : t.range s ∈ t.writes := by
  cases s
  all_goals simp only [Table.writes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn]
  all_goals first | simp | exact Or.inr ⟨_,rfl⟩

structure Fixed (t : Table) (m : KernelData) (addr value : BitVec 64) : Prop where
  read : Readable m addr 8
  load : memLoad m addr 64 = value
  apart : ∀ w ∈ t.writes, Apart m addr 8 w.1 w.2

theorem Fixed.keep {t m m' addr value W} (h : Fixed t m addr value) (frame : KeptBytes m m' W)
    (sub : ∀ w ∈ W, w ∈ t.writes) : Fixed t m' addr value :=
  ⟨frame.readable h.read,(frame.load (n := 64) h.read.1 (fun w hw => h.apart w (sub w hw))).trans h.load,
    fun w hw => Apart.of_space' frame.space (h.apart w hw)⟩

structure Layout (t : Table) (m : KernelData) : Prop where
  cmp : Fixed t m (t.sp+16) 0x40c08c
  ctx : Fixed t m (t.sp+24) 0x401560
  lp : Fixed t m (t.sp+32) t.lp
  first : Fixed t m (t.sp+48) (cell t.base t.root.root)
  negWidth : Fixed t m (t.sp+64) (-16)
  width : Fixed t m (t.sp+72) 16
  sizes : ∀ k ≤ 21, Fixed t m (t.lp+BitVec.ofNat 64 (8*k)) (BitVec.ofNat 64 (16*size k))
  read : ∀ s, Readable m (t.range s).1 (t.range s).2
  write : ∀ s, Writable code m (t.range s).1 (t.range s).2
  apart : ∀ a b, a≠b → Apart m (t.range a).1 (t.range a).2 (t.range b).1 (t.range b).2
  operand : ∀ i < t.root.endIdx, Bsearch.Operand m (cell t.base i) (t.words i)
  strings : ∀ i < t.root.endIdx, ∀ w ∈ t.writes, Bsearch.separated m (cell t.base i) (t.words i) w
  short : ∀ i < t.root.endIdx, (t.words i).length ≤ t.maxLength

theorem Layout.keep {t m m' W} (h : Layout t m) (frame : KeptBytes m m' W)
    (sub : ∀ w ∈ W, w ∈ t.writes) : Layout t m' := by
  refine ⟨h.cmp.keep frame sub,h.ctx.keep frame sub,h.lp.keep frame sub,h.first.keep frame sub,
    h.negWidth.keep frame sub,h.width.keep frame sub,fun i hi => (h.sizes i hi).keep frame sub,
    fun s => frame.readable (h.read s),fun s => frame.writable (h.write s),
    fun a b ne => Apart.of_space' frame.space (h.apart a b ne),
    fun i hi => (h.operand i hi).kept frame (fun w hw => h.strings i hi w (sub w hw)),?_,h.short⟩
  intro i hi w hw
  obtain ⟨ptr,str⟩ := h.strings i hi w hw
  have stable := frame.load (n := 64) (h.operand i hi).ptr.1 (fun r hr => (h.strings i hi r (sub r hr)).1)
  exact ⟨Apart.of_space' frame.space ptr,by change Apart m' (memLoad m' (cell t.base i) 64) _ _ _; rw [stable]; exact Apart.of_space' frame.space str⟩

theorem Layout.keepAt {t m m' s} (h : Layout t m) (frame : KeptBytes m m' [t.range s]) : Layout t m' :=
  h.keep frame (by intro w hw; rw [List.mem_singleton] at hw; exact hw ▸ t.member s)

theorem Layout.loadAt {t m m' s} (h : Layout t m) (frame : KeptBytes m m' [t.range s])
    (other : Scratch) (ne : other ≠ s) (width : (t.range other).2=8) :
    memLoad m' (t.range other).1 64 = memLoad m (t.range other).1 64 := by
  apply frame.load (n := 64)
  · simpa only [width] using (h.read other).1
  · intro w hw; rw [List.mem_singleton] at hw; subst w
    simpa only [width] using h.apart other s ne

/-- At the release loop header R13 is the current head; R15 holds the forest's
low word. Trusty is zero or one at the header and before the first comparison. -/
structure AtTree (t : Table) (u : Tree) (mask n : Nat) (v : Regs) : Prop where
  sp : word v 4=t.sp
  head : word v 13=cell t.base u.root
  rank : (word v 12).setWidth 32=BitVec.ofNat 32 u.rank
  count : word v 5=BitVec.ofNat 64 n
  low : word v 15=BitVec.ofNat 64 mask

structure AtHead (t : Table) (u : Tree) (mask n : Nat) (trust : Bool) (v : Regs) : Prop extends AtTree t u mask n v where
  trusty : (word v 14).setWidth 32=if trust then 1 else 0

theorem AtTree.keep {t u mask n v w} (h : AtTree t u mask n v) (k : Keep v w) :
    AtTree t u mask n w := by
  obtain ⟨_,sp,bp,r12,r13,_,r15,_⟩ := k
  constructor <;> simp only [word,sp,bp,r12,r13,r15] <;>
    first | exact h.sp | exact h.head | exact h.rank | exact h.count | exact h.low

theorem AtHead.keep {t u mask n trust v w} (h : AtHead t u mask n trust v) (k : Keep v w) :
    AtHead t u mask n trust w := by
  refine ⟨h.toAtTree.keep k,?_⟩
  change (w[14].get 64).setWidth 32 = _
  rw [k.2.2.2.2.2.1]; exact h.trusty

theorem offsetEq {v : Regs} {rank : Nat} (small : rank ≤ 21)
    (rv : (word v 12).setWidth 32=BitVec.ofNat 32 rank) : Site.offset v = BitVec.ofNat 64 (8*rank) := by
  have val : (BitVec.ofNat 32 rank).toNat=rank := Nat.mod_eq_of_lt (by omega)
  have msb := BitVec.msb_eq_false_iff_two_mul_lt.mpr (show 2*(BitVec.ofNat 32 rank).toNat < 2^32 by rw [val]; omega)
  rw [Site.offset,rv,BitVec.signExtend_eq_setWidth_of_msb_false msb,
    BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega),BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.ofNat_mul,BitVec.mul_comm]
  rfl

theorem stepsonArgs {t : Table} {u prev : Tree} {mask n trust v m}
    (reg : AtHead t u mask n trust v) (layout : Layout t m) (small : u.rank ≤ 21)
    (adjacent : prev.endIdx=u.start) :
    Site.access v m .stepson ∧ Site.args v m .stepson=(cell t.base prev.root,cell t.base t.root.root) ∧
      Site.stepsonReg v m .stepson=cell t.base prev.root ∧ Site.leftReg v m .stepson=word v 14 := by
  have addr : Site.sizeAddr v m=t.lp+BitVec.ofNat 64 (8*u.rank) := by
    rw [Site.sizeAddr,Site.localWord,reg.sp,layout.lp.load,offsetEq small reg.rank]
  have sz := layout.sizes u.rank small
  have step : Site.stepsonReg v m .stepson=cell t.base prev.root := by
    rw [Site.stepsonReg,addr,sz.load,reg.head]; exact stepson_address adjacent _
  refine ⟨⟨reg.sp ▸ layout.lp.read,reg.sp ▸ layout.first.read,addr ▸ sz.read,reg.sp ▸ layout.write .offset⟩,
    ?_,step,rfl⟩
  change (Site.stepsonReg v m .stepson,memLoad m (word v 4+48) 64) = _
  rw [step,reg.sp,layout.first.load]

end ProvableZdr.Llama2c.Trinkle
