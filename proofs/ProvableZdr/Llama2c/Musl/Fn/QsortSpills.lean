import ProvableZdr.Llama2c.Musl.Fn.QsortSiftCall

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

/-- The caller reloads this 32-bit rank and 64-bit head after either sift
and after the untrusted trinkle calls. -/
structure Spills (t : Header) (u : Tree) (m : KernelData) : Prop where
  rankRead : Readable m (t.sp+44) 4
  rank : memLoad m (t.sp+44) 32 = BitVec.ofNat 32 u.rank
  headRead : Readable m (t.sp+32) 8
  head : memLoad m (t.sp+32) 64 = cell t.base u.root

theorem Stack.localRead {c} (s : Stack c) (off n : Nat) (inside : off+n ≤ 888) :
    Readable c.mem ((header c).sp + BitVec.ofNat 64 off) n := by
  have a := s.localNat (show off ≤ 888 by omega)
  have b := s.bot
  have lo := s.low
  apply s.read.sub <;> omega

theorem Spills.keep {t u m m' W} (spill : Spills t u m) (inj : AllInjective m)
    (frame : KeptBytes m m' W) (away : ∀ r ∈ W, r.1.toNat+r.2 ≤ Memory.userLimit ∧
      NumDisjoint (t.sp+44,4) r ∧ NumDisjoint (t.sp+32,8) r) : Spills t u m' :=
  ⟨frame.readable spill.rankRead,(frame.load_disj inj (n := 32) spill.rankRead.1
    (fun r hr => ⟨(away r hr).1,(away r hr).2.1⟩)).trans spill.rank,
   frame.readable spill.headRead,(frame.load_disj inj (n := 64) spill.headRead.1
    (fun r hr => ⟨(away r hr).1,(away r hr).2.2⟩)).trans spill.head⟩

theorem siftSpills {c m W} (s : Stack c) (frame : KeptBytes c.mem m W) (u : Tree) (pair : Bool) :
    Spills (header c) u (siftMem (header c) u m pair) := by
  let t := header c
  let rank := BitVec.ofNat 32 u.rank
  let m₁ := memStore m (t.sp+44) rank
  let m₂ := memStore m₁ (t.sp+32) (cell t.base u.root)
  have w₁ : Writable code m (t.sp+44) 4 := frame.writable (s.localWrite 44 4 (by decide))
  have w₂ : Writable code m₁ (t.sp+32) 8 :=
    (KeptBytes.store m (t.sp+44) rank).writable (frame.writable (s.localWrite 32 8 (by decide)))
  have f₁ := KeptBytes.store m (t.sp+44) rank
  have f₂ := KeptBytes.store m₁ (t.sp+32) (cell t.base u.root)
  have f₃ := KeptBytes.store m₂ (t.sp-8) (siftPC pair)
  have a : (t.sp+44).toNat = c.rsp.toNat-888+44 := s.localNat (by decide : 44 ≤ 888)
  have b : (t.sp+32).toNat = c.rsp.toNat-888+32 := s.localNat (by decide : 32 ≤ 888)
  have p : (t.sp-8).toNat = c.rsp.toNat-896 := by
    have eq : t.sp-8=slot c (112:Slot) := by change c.rsp-888-8=c.rsp-896; bv_omega
    rw [eq]; exact s.slotNat 112
  have lo := s.low
  have lim := s.read.1; have base := s.bot
  have ht : ∀ r ∈ ([(t.sp+32,8),(t.sp-8,8)] : List Range),
      r.1.toNat+r.2 ≤ Memory.userLimit ∧ NumDisjoint (t.sp+44,4) r := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> dsimp only [NumDisjoint] <;> omega
  have pt : ∀ r ∈ ([(t.sp-8,8)] : List Range),
      r.1.toNat+r.2 ≤ Memory.userLimit ∧ NumDisjoint (t.sp+32,8) r := by
    intro r hr; rw [List.mem_singleton] at hr; subst r; dsimp only [NumDisjoint]; omega
  have frame₁ := frame.trans f₁
  have final_ := frame.trans (siftFrame t u m pair)
  exact ⟨final_.readable (s.localRead 44 4 (by decide)),
    ((f₂.trans f₃).load_disj (n := 32) (a := t.sp+44) (AllInjective.of_space frame₁.space s.injective) w₁.1 ht).trans
      (memLoad_memStore_kernel code m _ (by decide) (by decide) rank w₁),
    final_.readable (s.localRead 32 8 (by decide)),
    (f₃.load_disj (n := 64) (a := t.sp+32) (AllInjective.of_space (frame₁.trans f₂).space s.injective) w₂.1 pt).trans
      (memLoad_memStore_kernel code m₁ _ (by decide) (by decide) _ w₂)⟩

/-- The callee writes its scratch or selected records. Neither can alias the two
spills above the return address. -/
theorem afterSiftSpills {c m keys L W u pair v w last path out}
    (stk : Stack c) (frame : KeptBytes c.mem m W) (d : Vocab c m keys L)
    (end_ : u.endIdx ≤ 32000) (tree : Path u last path)
    (args : SiftDispatch (header c) u keys v w (siftMem (header c) u m pair))
    (changes : KeptBytes (siftMem (header c) u m pair) out
      ((siftChild (header c) u keys w (siftMem (header c) u m pair)).writes 1328 path)) :
    Spills (header c) u out := by
  let t := header c
  let z := siftMem t u m pair
  let sc := siftChild t u keys w z
  have lo := stk.low
  have base := stk.bot
  have lim := stk.read.1
  have pc : sc.rsp.toNat = c.rsp.toNat-896 := by
    change (word w 4).toNat=_
    rw [args.sp,show t.sp-8=slot c (112:Slot) by change c.rsp-888-8=c.rsp-896; bv_omega]
    exact stk.slotNat 112
  have sb : sc.bottom.toNat=c.rsp.toNat-2224 :=
    (rsp_sub_toNat (by omega : 1328 ≤ sc.rsp.toNat)).trans (by rw [pc]; omega)
  have pos₁ : (t.sp+44).toNat=c.rsp.toNat-888+44 := stk.localNat (by decide : 44 ≤ 888)
  have pos₂ : (t.sp+32).toNat=c.rsp.toNat-888+32 := stk.localNat (by decide : 32 ≤ 888)
  have original := siftSpills stk frame u pair
  apply original.keep (AllInjective.of_space (frame.trans (siftFrame t u m pair)).space stk.injective) changes
  intro r hr
  change r ∈ sc.writes 1328 path at hr
  simp only [Sift.SiftCall.writes,List.mem_cons,List.mem_map,List.mem_range] at hr
  rcases hr with rfl|⟨i,hi,rfl⟩
  · change sc.bottom.toNat+1328 ≤ _ ∧ NumDisjoint (t.sp+44,4) _ ∧ NumDisjoint (t.sp+32,8) _
    dsimp only [NumDisjoint]; omega
  · have index := (Sift.path_inside tree hi).2
    have good := Nat.lt_of_lt_of_le index end_
    let j := Sift.pathIndex path i
    have loc : (cell t.base j).toNat=t.base.toNat+16*j := d.cellNat good
    have dis : t.base.toNat+512000 ≤ (bottom c).toNat ∨ (bottom c).toNat+2296 ≤ t.base.toNat := d.away
    change j < 32000 at good
    exact ⟨(d.cellRead good).1,show NumDisjoint (t.sp+44,4) (cell t.base j,16) by dsimp only [NumDisjoint]; omega,
      show NumDisjoint (t.sp+32,8) (cell t.base j,16) by dsimp only [NumDisjoint]; omega⟩

end ProvableZdr.Llama2c.Qsort
