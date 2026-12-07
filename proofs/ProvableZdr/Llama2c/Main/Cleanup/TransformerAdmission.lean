import ProvableZdr.Llama2c.Main.Cleanup.TransformerFields

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls

set_option maxRecDepth 8192

/-- An ordinary inner CALL saves its own return at main RSP − 24. The
    final tail JMP starts the last free with main's return at RSP − 8. -/
def offset (tailCall : Bool) : Nat := if tailCall then 976 else 992

/-- At the final JMP, RBX has already been restored. Every ordinary CALL
    retains the RBX spill at main RSP − 16 for the enclosing destructor. -/
def saved (base : BitVec 64) (tailCall : Bool) : List Range :=
  (if tailCall then [] else [(base-16,8)]) ++ [(base-8,8)]

def protectedRanges (base : BitVec 64) (tailCall : Bool) (underlying : List Range) : List Range :=
  saved base tailCall ++ underlying

private theorem belowMain {s base l} (res : Resources l s base) (n len : Nat)
    (low : n≤32712) (fit : len+968≤n) (r) (hr : r∈mainKeep base) :
    NumDisjoint r (base+968-BitVec.ofNat 64 n,len) := by
  have edge := res.window.at_ low
  have main := res.window.at_ (k:=968) (by decide)
  change ((base+968)-968).toNat = _ at main
  rw [BitVec.add_sub_cancel] at main
  have room := res.window.low
  rcases List.mem_cons.mp hr with rfl|fixed
  · right; change (base+968-BitVec.ofNat 64 n).toNat+len≤base.toNat
    rw [edge,main]; omega
  · left; change r.1.toNat+r.2≤(base+968-BitVec.ofNat 64 n).toNat
    rw [edge]; have := (staticKeepBounds fixed).2; have := res.stackBase; omega

private theorem clearMapped {l H s base} (res : Resources l s base) {p}
    (model : MappedModel l H s.external p) (n len : Nat) (low : n≤32712) (size : len≤n+56) :
    NumDisjoint (p,mappingLength) (base+968-BitVec.ofNat 64 n,len) := by
  obtain ⟨area,member,lo,hi⟩ := res.foreignStack
  have inside := HeapHere.within res.window (x:=(base+968-BitVec.ofNat 64 n,len)) ⟨n,low,size,rfl⟩
  exact Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
    ⟨Nat.le_trans lo inside.1,Nat.le_trans inside.2 hi⟩ (model.2.2.1 _ member)

/-- The two stack words written by an ordinary release lie below main's
    retained frame and outside the checkpoint mapping. -/
theorem spillsClear {l H s base p} (res : Resources l s base) (model : MappedModel l H s.external p)
    {r} (member : r∈(p,mappingLength)::mainKeep base) : NumDisjoint r (base-16,8) ∧ NumDisjoint r (base-24,8) := by
  rw [show base-16=(base+968)-984 by bv_omega,show base-24=(base+968)-992 by bv_omega]
  rcases List.mem_cons.mp member with rfl|keep
  · exact ⟨clearMapped res model 984 8 (by decide) (by decide),clearMapped res model 992 8 (by decide) (by decide)⟩
  · exact ⟨belowMain res 984 8 (by decide) (by decide) _ keep,belowMain res 992 8 (by decide) (by decide) _ keep⟩

theorem scratchMain {l s base} (res : Resources l s base) (tailCall : Bool) :
    ∀ r∈mainKeep base, NumDisjoint r (base+968-BitVec.ofNat 64 (offset tailCall+freeScratch),freeScratch) := by
  exact belowMain res _ _ (by cases tailCall <;> decide) (by cases tailCall <;> decide)

theorem scratchMapped {l H s base p} (res : Resources l s base) (model : MappedModel l H s.external p)
    (tailCall : Bool) :
    NumDisjoint (p,mappingLength) (base+968-BitVec.ofNat 64 (offset tailCall+freeScratch),freeScratch) :=
  clearMapped res model _ _ (by cases tailCall <;> decide) (by cases tailCall <;> decide)

theorem scratchProtected {base : BitVec 64} {m} (win : Window m (base+968) 32712 56)
    (tailCall : Bool) {keep}
    (clear : ∀ r∈keep, NumDisjoint r (base+968-BitVec.ofNat 64 (offset tailCall+freeScratch),freeScratch)) :
    ∀ r∈protectedRanges base tailCall keep,
      NumDisjoint r (base+968-BitVec.ofNat 64 (offset tailCall+freeScratch),freeScratch) := by
  intro r member
  rcases List.mem_append.mp member with bank|old
  · have floor := win.low
    have sp8 : (base-8).toNat=(base+968).toNat-976 := by
      rw [show base-8=base+968-(976 : BitVec 64) by bv_omega]
      exact win.at_ (k:=976) (by decide)
    have sp16 : (base-16).toNat=(base+968).toNat-984 := by
      rw [show base-16=base+968-(984 : BitVec 64) by bv_omega]
      exact win.at_ (k:=984) (by decide)
    have edge := win.at_ (k:=offset tailCall+freeScratch) (by cases tailCall <;> decide)
    cases tailCall <;> simp only [offset,Bool.false_eq_true,ite_false,ite_true] at edge <;> simp [saved] at bank
    · rcases bank with rfl|rfl
      · right
        change (base+968-BitVec.ofNat 64 (992+freeScratch)).toNat+freeScratch≤(base-16).toNat
        rw [edge,sp16]; change (base+968).toNat-3168+2176≤_; omega
      · right
        change (base+968-BitVec.ofNat 64 (992+freeScratch)).toNat+freeScratch≤(base-8).toNat
        rw [edge,sp8]; change (base+968).toNat-3168+2176≤_; omega
    · subst r; right
      change (base+968-BitVec.ofNat 64 (976+freeScratch)).toNat+freeScratch≤(base-8).toNat
      rw [edge,sp8]; change (base+968).toNat-3152+2176≤_; omega
  · exact clear r old

/-- Admit the actual inner invocation from its physical argument, protected
    byte ranges and enclosing frame. The R35 request at every site is none. -/
theorem innerFree {l H s base} (res : Resources l s base) {d : Call} {keep}
    (tailCall : Bool) (here : HeapHere (heapEnv l) H 0x418078 keep d.mem (base+968) 32712 56)
    (sp : d.rsp=base+968-BitVec.ofNat 64 (offset tailCall))
    (ret : d.Returnable) (fs : word d.args 53=0x418078) (df : d.args[22].get 1=0)
    (owned : word d.args 7=0 ∨ ∃ n, (word d.args 7,n)∈H.allocs)
    (clear : ∀ r∈keep, NumDisjoint r (base+968-BitVec.ofNat 64 (offset tailCall+freeScratch),freeScratch)) :
    Free.callee.pre ⟨d,heapEnv l,H,0x418078,keep⟩ d.args d.mem := by
  have main := here.window.at_ (k:=968) (by decide)
  change ((base+968)-968).toNat = _ at main
  rw [BitVec.add_sub_cancel] at main
  have pos := here.window.at_ (k:=offset tailCall) (by cases tailCall <;> decide)
  have floor := here.window.low
  have aligned := res.aligned
  refine ⟨here.pre rfl rfl sp (by cases tailCall <;> decide) (by decide) ret fs df ?_
    ⟨by decide,.inl (Nat.le_trans (by decide : (errnoAddr (0x418078 : BitVec 64)).toNat+4≤0x419000) res.stackBase)⟩
    (fun _ eq _ => nomatch eq) clear,owned,heapReplyRule _⟩
  rw [sp,pos]
  cases tailCall <;> simp only [offset,Bool.false_eq_true,ite_false,ite_true] <;> omega

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
