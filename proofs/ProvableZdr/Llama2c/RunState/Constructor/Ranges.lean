import ProvableZdr.Llama2c.RunState.Constructor.Contents

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint AllInjective KeptBytes)
open Mallocng Llama2c.Calls

/-- The two disjoint destinations of the lifted stores. Locals end immediately before the saved RBX. -/
def localRange (c : Call) : Range := (c.rsp-128,80)
def objectRange (c : Call) : Range := (word c.args 7,128)
def frameRange (c : Call) : Range := (c.rsp-120,128)
def saveRange (c : Call) : Range := (c.rsp-48,56)
def configRange (c : Call) : Range := (word c.args 6,28)

structure Layout (c : Call) (upper : Nat) : Prop extends Geometry c where
  deep : 1184≤c.rsp.toNat
  high : c.rsp.toNat+upper≤Memory.userLimit
  configAbove : c.rsp.toNat+8≤(word c.args 6).toNat
  configEnd : (word c.args 6).toNat+28≤(word c.args 7).toNat
  objectEnd : (word c.args 7).toNat+128≤c.rsp.toNat+upper

theorem Layout.base {c above} (l : Layout c above) {n : Nat} (h : n≤1184) :
    (c.rsp-BitVec.ofNat 64 n).toNat=c.rsp.toNat-n :=
  ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans h l.deep)

theorem Layout.base48 {c upper} (l : Layout c upper) : (c.rsp-48).toNat=c.rsp.toNat-48 :=
  l.base (n:=48) (by decide)

theorem Layout.base120 {c upper} (l : Layout c upper) : (c.rsp-120).toNat=c.rsp.toNat-120 :=
  l.base (n:=120) (by decide)

theorem Layout.base128 {c upper} (l : Layout c upper) : (c.rsp-128).toNat=c.rsp.toNat-128 :=
  l.base (n:=128) (by decide)

theorem Layout.base1184 {c upper} (l : Layout c upper) : (c.rsp-1184).toNat=c.rsp.toNat-1184 :=
  l.base (n:=1184) (by decide)

private theorem combine {a b d : Range} (ab : Within a b) (bd : Within b d) : Within a d :=
  ⟨Nat.le_trans bd.1 ab.1,Nat.le_trans ab.2 bd.2⟩

def Piece (c : Call) (r : Range) : Prop := Within r (localRange c) ∨ Within r (objectRange c)

theorem Layout.pieceWithin {c above} (l : Layout c above) {r} (h : Piece c r) :
    Within r (windowRange c.rsp 1184 above) := by
  have low := l.deep;have hi := l.objectEnd;have top := l.above
  rcases h with local_ | obj
  · apply combine local_
    change (c.rsp-1184).toNat≤(c.rsp-128).toNat ∧ (c.rsp-128).toNat+80≤(c.rsp-1184).toNat+(1184+above)
    rw [l.base1184,l.base128];omega
  · apply combine obj
    change (c.rsp-1184).toNat≤(word c.args 7).toNat ∧ (word c.args 7).toNat+128≤(c.rsp-1184).toNat+(1184+above)
    rw [l.base1184];omega

theorem Cell.piece {c above} (l : Layout c above) (a : Cell) : Piece c (a.range c) := by
  have part := a.part l.toGeometry
  cases tag : a.span.1 with
  | true => exact Or.inr (by simpa only [tag,ite_true,objectRange] using part)
  | false =>
    apply Or.inl;apply combine (b:=(c.rsp-120,72)) _ _
    · simpa only [tag,Bool.false_eq_true,ite_false] using part
    · change (c.rsp-128).toNat≤(c.rsp-120).toNat ∧ (c.rsp-120).toNat+72≤(c.rsp-128).toNat+80
      rw [l.base128,l.base120];have := l.deep;omega

theorem spill_ranges {c v} (sp : word v 4=c.rsp-120) (obj : word v 3=word c.args 7) (f : Field) :
    (stores f).map (fun w => w.1.range c)=f.spillWrites v := by
  have zero (a : BitVec 64) : a+BitVec.ofNat 64 (8*Field.x.ctorIdx)=a := by change a+0=a;bv_omega
  cases f <;> simp [stores,Field.spillWrites,Cell.range,Cell.addr,Cell.span,Field.offset,sp,obj,zero] <;> first | decide | rfl

theorem writes_piece {c v above} (l : Layout c above) (sp : word v 4=c.rsp-120) (obj : word v 3=word c.args 7)
    (f : Field) : ∀ r∈f.writes v, Piece c r := by
  intro r hr
  rcases List.mem_append.mp hr with spill|push
  · rw [←spill_ranges sp obj] at spill
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp spill
    exact w.1.piece l
  · obtain rfl := List.mem_singleton.mp push
    left;rw [sp,show c.rsp-120-8=c.rsp-128 by bv_omega]
    exact ⟨Nat.le_refl _,by change (c.rsp-128).toNat+8≤(c.rsp-128).toNat+80;omega⟩

theorem Layout.saveApart {c above} (l : Layout c above) {r} (h : Piece c r) :
    NumDisjoint (saveRange c) r := by
  have bot := l.base128
  have save := l.base48
  have low := l.deep;have top := l.above
  rcases h with local_|obj
  · right;change r.1.toNat+r.2≤(c.rsp-48).toNat
    have hi : r.1.toNat+r.2≤(c.rsp-128).toNat+80 := local_.2
    omega
  · left;change (c.rsp-48).toNat+56≤r.1.toNat
    have lo : (word c.args 7).toNat≤r.1.toNat := obj.1
    omega

theorem Layout.configApart {c above} (l : Layout c above) {r} (h : Piece c r) :
    NumDisjoint (configRange c) r := by
  have bot := l.base128
  have low := l.deep;have cfg := l.configAbove;have top := l.configEnd
  rcases h with local_|obj
  · right
    have hi : r.1.toNat+r.2≤(c.rsp-128).toNat+80 := local_.2
    change r.1.toNat+r.2≤(word c.args 6).toNat;omega
  · exact Or.inl (Nat.le_trans top obj.1)

end ProvableZdr.Llama2c.RunState.Constructor
