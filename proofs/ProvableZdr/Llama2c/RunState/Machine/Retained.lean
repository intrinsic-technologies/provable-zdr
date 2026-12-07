import ProvableZdr.Llama2c.RunState.Machine.Entry
import ProvableZdr.Llama2c.RunState.Constructor.Initial

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete Mallocng Musl.Stdio
open Llama2c.Main Constructor

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- The state array occupies exactly bytes 216 through 343 of main's frame. -/
def retained (s : KernelState) (base : BitVec 64) : List Range :=
  ([(base,216),(base+344,632),(memLoad s.external (base+8) 64,5),
   (memLoad s.external (base+16) 64,8),(base-1729,1),(base-1217,1),
   (memLoad s.external (base+80+272) 64,7160352768)] ++
    [(Mode.Test.generate.literal,9),(Mode.Test.chat.literal,5),(0x417324,4)]) ++ (Cleanup.mainKeep base).tail

/-- Each retained range is below the deepest nested calloc scratch byte or above
    the saved return address, disjoint from the sixteen mutable pointer cells. -/
def Protected (c : Call) (r : Range) : Prop :=
  r.1.toNat+r.2 ≤ c.rsp.toNat-1184 ∨ c.rsp.toNat+8 ≤ r.1.toNat ∧ NumDisjoint r (objectRange c)

theorem Protected.piece {c above r} (h : Protected c r) (layout : Layout c above)
    {q} (piece : Piece c q) : NumDisjoint r q := by
  have deep := layout.deep
  have localBase := layout.base128
  have objectAbove := layout.above
  rcases h with low | ⟨high,obj⟩
  · left
    rcases piece with l | o
    · have lo : (c.rsp-128).toNat ≤ q.1.toNat := l.1
      omega
    · have lo : (word c.args 7).toNat ≤ q.1.toNat := o.1
      omega
  · rcases piece with l | o
    · right
      have hi : q.1.toNat+q.2 ≤ (c.rsp-128).toNat+80 := l.2
      omega
    · exact NumDisjoint.within (ByteFrame.withinSelf _) o obj

theorem Protected.scratch {c above r} (h : Protected c r) (layout : Layout c above) :
    NumDisjoint r (c.rsp-1184,callocScratch) := by
  have base := layout.base1184
  have deep := layout.deep
  rcases h with low | ⟨high,_⟩
  · exact Or.inl (base ▸ low)
  · right
    change (c.rsp-1184).toNat + 1056 ≤ r.1.toNat
    omega

theorem Protected.saved {c above r} (h : Protected c r) (layout : Layout c above)
    {q} (savedWord : q ∈ savedRanges c) : NumDisjoint r q := by
  obtain ⟨⟨i,value⟩,member,rfl⟩ := List.mem_map.mp savedWord
  have nonzero : i ≠ 0 := by
    simp only [savedWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
    rcases member with a|a|a|a|a|a <;> rw [a.1] <;> decide
  have hi := i.isLt
  have nz : 0 < i.val := Nat.pos_of_ne_zero (fun eq => nonzero (Fin.ext eq))
  have deep := layout.deep
  have atSlot : (StackWords.slot c i).toNat = c.rsp.toNat-8*i.val := layout.base (by omega)
  rcases h with low | ⟨high,_⟩
  · left
    change _ ≤ (StackWords.slot c i).toNat
    omega
  · right
    change (StackWords.slot c i).toNat+8 ≤ r.1.toNat
    omega

theorem retainedPieces {s : KernelState} {base : BitVec 64} (P : Range → Prop)
    (a : P (base,216)) (b : P (base+344,632)) (mode : P (memLoad s.external (base+8) 64,5))
    (tok : P (memLoad s.external (base+16) 64,8)) (term1 : P (base-1729,1))
    (term2 : P (base-1217,1)) (map_ : P (memLoad s.external (base+80+272) 64,7160352768))
    (lit1 : P (Mode.Test.generate.literal,9)) (lit2 : P (Mode.Test.chat.literal,5))
    (gs_ : P (0x417324,4))
    (tail : ∀ r ∈ (Cleanup.mainKeep base).tail, P r) : ∀ r ∈ retained s base, P r := by
  unfold retained
  rw [List.forall_mem_append,List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,tail⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨a,b,mode,tok,term1,term2,map_⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨lit1,lit2,gs_⟩

private theorem middleRanges {c : Call} {base top : BitVec 64}
    (outer : c.rsp.toNat=top.toNat-976) (deep : 32712≤top.toNat)
    (high : c.rsp.toNat+1032 ≤ Memory.userLimit) (fromBase : base.toNat=c.rsp.toNat+8)
    (obj : (word c.args 7).toNat=c.rsp.toNat+224) :
    Protected c (base,216) ∧ Protected c (base+344,632) ∧
    (∀ (ptr : BitVec 64) n, top.toNat≤ptr.toNat → Protected c (ptr,n)) ∧
    Protected c (base-1729,1) ∧ Protected c (base-1217,1) := by
  have afterObj : (base+344).toNat=base.toNat+344 :=
    toNat_add_ofNat (n:=976) (by omega) (by decide)
  have term1 : (base-1729).toNat=base.toNat-1729 := rsp_sub_toNat (k:=1729) (by omega)
  have term2 : (base-1217).toNat=base.toNat-1217 := rsp_sub_toNat (k:=1217) (by omega)
  change (_ ∨ c.rsp.toNat+8≤base.toNat ∧ (base.toNat+216≤(word c.args 7).toNat ∨ _)) ∧
    (_ ∨ c.rsp.toNat+8≤(base+344).toNat ∧ (_ ∨ (word c.args 7).toNat+128≤(base+344).toNat)) ∧
    (∀ (ptr : BitVec 64) n, top.toNat≤ptr.toNat → _ ∨ c.rsp.toNat+8≤ptr.toNat ∧
      (ptr.toNat+n≤(word c.args 7).toNat ∨ (word c.args 7).toNat+128≤ptr.toNat)) ∧
    ((base-1729).toNat+1≤c.rsp.toNat-1184 ∨ _) ∧ ((base-1217).toNat+1≤c.rsp.toNat-1184 ∨ _)
  exact ⟨.inr ⟨by omega,.inl (by omega)⟩,.inr ⟨by omega,.inr (by omega)⟩,
    fun _ _ h => .inr ⟨by omega,.inr (by omega)⟩,.inl (by omega),.inl (by omega)⟩

private theorem lowAndMapping {c : Call} {top p : BitVec 64} {region : Range}
    (outer : c.rsp.toNat=top.toNat-976) (deep : 32712≤top.toNat)
    (floor : 0x419000≤top.toNat-32712) (obj : (word c.args 7).toNat=c.rsp.toNat+224)
    (lo : region.1.toNat≤top.toNat-32712) (hi : top.toNat-32712+32768≤region.1.toNat+region.2)
    (apart : NumDisjoint (p,7160352768) region) :
    Protected c (p,7160352768) ∧ ∀ r : Range, r.1.toNat+r.2≤0x419000 → Protected c r := by
  constructor
  · change (p.toNat+7160352768≤c.rsp.toNat-1184) ∨ c.rsp.toNat+8≤p.toNat ∧
      (p.toNat+7160352768≤(word c.args 7).toNat ∨ (word c.args 7).toNat+128≤p.toNat)
    change p.toNat+7160352768≤region.1.toNat ∨ region.1.toNat+region.2≤p.toNat at apart
    rcases apart with h|h
    · exact .inl (by omega)
    · exact .inr ⟨by omega,.inr (by omega)⟩
  · intro r small
    exact Or.inl (by omega)

theorem retainedProtected {l ds H} (cut : CutState l .state ds H) :
    let s := atPrefix l ds
    let c := callAt s
    let base := reg s .rsp + 8
    ∀ r ∈ retained s base, Protected c r := by
  intro s c base
  have slot : StateSlot l ds H s := cut.extra
  have win := slot.heap.window
  have deep : 32712 ≤ (base+968).toNat := win.low
  have high : (base+968).toNat+56 ≤ Memory.userLimit := win.high
  obtain ⟨sp,_,obj⟩ := entryArgs cut.saved
  change c.rsp = reg s .rsp at sp
  change word c.args 7 = c.rsp+224 at obj
  have outer := win.at_ (k:=976) (by decide)
  have addr : base+968-976 = c.rsp := by dsimp [base];rw [sp];bv_omega
  change (base+968-976).toNat = (base+968).toNat-976 at outer
  rw [addr] at outer
  have upper : c.rsp.toNat+1032 ≤ Memory.userLimit := by omega
  have fromBase : base.toNat = c.rsp.toNat+8 := by
    change (reg s .rsp+8).toNat = _
    rw [←sp]
    exact toNat_add_ofNat upper (by decide : 8<1032)
  have objectAt : (word c.args 7).toNat = c.rsp.toNat+224 := obj ▸ toNat_add_ofNat upper (by decide : 224<1032)
  obtain ⟨head_,tail_,arguments,term1,term2⟩ := middleRanges outer deep upper fromBase objectAt
  obtain ⟨region,contained,lo,hi⟩ := slot.layout.stackForeign
  change region.1.toNat ≤ (base+968-32712).toNat at lo
  change (base+968-32712).toNat+32768 ≤ region.1.toNat+region.2 at hi
  have bottom : (base+968-32712).toNat=(base+968).toNat-32712 := win.base
  rw [bottom] at lo hi
  obtain ⟨mapping,small⟩ := lowAndMapping outer deep slot.layout.stackBase objectAt lo hi
    (slot.weights.mapping.2.2.1 region contained)
  apply retainedPieces (Protected c) head_ tail_ (arguments _ _ slot.argvHigh)
    (arguments _ _ slot.path.2.2.2.2.1) term1 term2 mapping (small _ (by decide)) (small _ (by decide))
    (small _ (by decide))
  have bounded : ∀ r ∈ (Cleanup.mainKeep base).tail, r.1.toNat+r.2≤0x419000 := by
    change ∀ r ∈ FileHeap.staticRanges ++ _, _
    decide +kernel
  exact fun r hr => small r (bounded r hr)

end ProvableZdr.Llama2c.RunState.Machine
