import ProvableZdr.Llama2c.Musl.Fn.TrinkleTail

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

/-- The strings referenced by the TokenIndex records and the Leonardo sizes
are outside the writable record array throughout both rotations. -/
structure Immutable (c : TrinkleCall) : Prop where
  strings : ∀ i < c.root.endIdx, Apart c.mem (memLoad c.mem (cell c.base i) 64)
    ((c.words i).length+1) c.base (16*c.root.endIdx)
  sizes : ∀ k ≤ 21, Apart c.mem (c.lp+BitVec.ofNat 64 (8*k)) 8 c.base (16*c.root.endIdx)

private theorem outside {c : TrinkleCall} {p : List Nat} {x n} (s : Stack c) (d : Data c)
    (range : ∀ i ∈ p, i<c.root.endIdx)
    (stk : Apart c.mem x n c.bottom 1384) (array : Apart c.mem x n c.base (16*c.root.endIdx)) :
    ∀ r ∈ c.writes p, Apart c.mem x n r.1 r.2 := by
  intro r mem
  rcases List.mem_cons.mp mem with rfl|a
  · exact stk.sub s.read.1 (Nat.le_refl _) (by dsimp only; omega)
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
    have addr := d.cellNat (range i hi); have bound := range i hi
    exact array.sub d.low (by dsimp only; omega) (by dsimp only; omega)

/-- A backing-cell frame separated from the bytes through the terminator preserves the string. -/
theorem unchangedString {p m m' bs W} (s : CString m p bs) (frame : KeptBytes m m' W)
    (sep : ∀ r ∈ W, Apart m p (bs.length+1) r.1 r.2) : CString m' p bs := by
  obtain ⟨nz,rd,bytes⟩ := s
  refine ⟨nz,frame.readable rd,?_⟩
  intro i hi
  have lt : i<bs.length+1 := by simpa using hi
  have addr := toNat_add_ofNat rd.1 lt
  have byte : Readable m (p+BitVec.ofNat 64 i) 1 := rd.sub (by omega) (by omega)
  rw [frame.load byte.1 (fun r hr => ((sep r hr).symm.sub rd.1 (by omega) (by omega)).symm)]
  exact bytes i hi

theorem pointerAfter {c : TrinkleCall} {p z} {last : Tree} (s : Stack c) (d : Data c)
    (bound : last.endIdx ≤ c.root.endIdx) (range : ∀ i ∈ p, last.root ≤ i ∧ i<c.root.endIdx)
    (frame : KeptBytes c.mem z (c.writes p))
    (rootPtr : memLoad z (cell c.base last.root) 64=memLoad c.mem (cell c.base c.root.root) 64)
    {i} (hi : i<last.endIdx) : memLoad z (cell c.base i) 64=memLoad c.mem (cell c.base (if i=last.root then c.root.root else i)) 64 := by
  by_cases eq : i=last.root
  · subst i; rw [ite_eq_left rfl]; exact rootPtr
  · rw [ite_eq_right eq]
    have valid : i<c.root.endIdx := Nat.lt_of_lt_of_le hi bound
    have less : i<last.root := by unfold SortTree.Tree.root at eq ⊢; omega
    apply frame.load (n:=64) (d.element i valid).ptr.1
    intro r mem; rcases List.mem_cons.mp mem with rfl|other
    · exact (d.separated s valid).1.sub s.read.1 (Nat.le_refl _) (by dsimp only; omega)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp other
      obtain ⟨lower,upper⟩ := range j hj
      apply s.injective.apart (d.element i valid).ptr.1 (d.read j upper).1 (Or.inl ?_)
      change (cell c.base i).toNat+8 ≤ (cell c.base j).toNat
      rw [d.cellNat valid,d.cellNat upper]; omega

/-- Reconstruct the complete machine precondition for sift after trinkle's
rotation. Only the last tree root has acquired a different token pointer. -/
theorem tailReady (c : TrinkleCall) {u w v z p repair} (s : Stack c) (d : Data c) (imm : Immutable c)
    (args : Args c) (tail : TailArgs c u w v z) (ret : Saved c z) (low : c.ret.toNat < Memory.userLimit)
    (df : w[22].get 1=0) (bound : u.endIdx ≤ c.root.endIdx) (range : ∀ i ∈ p, u.root ≤ i ∧ i<c.root.endIdx)
    (frame : KeptBytes c.mem z (c.writes p)) (rot : Rotated c p z)
    (tr : Trace c.table c.root c.earlier c.trust [c.root.root] u p repair) :
    Sift.siftContentsSpec.pre (c.siftCall u w z) w z := by
  let sc := c.siftCall u w z
  have rsp : sc.rsp=c.rsp := tail.sp
  have top := s.low; have bot := s.bottomNat
  have b : sc.bottom.toNat=c.rsp.toNat-1328 := by
    change (sc.rsp-1328).toNat=_; rw [rsp]; exact rsp_sub_toNat (by omega : 1328 ≤ c.rsp.toNat)
  have stack : Sift.Stack sc := ⟨by rw [rsp]; omega,
    frame.readable (s.read.sub (by omega) (by omega)),frame.writable (s.write.sub (by omega) (by omega)),
    AllInjective.of_space frame.space s.injective⟩
  have rootPtr := rot.rootPointer tr
  have ixBound {i : Nat} (hi : i<u.endIdx) : (if i=u.root then c.root.root else i)<c.root.endIdx := by
    split
    · exact c.root.root_inside.2
    · omega
  have shorter {x n} (sep : Apart c.mem x n c.bottom 1384) : Apart z x n sc.bottom 1336 :=
    Apart.of_space' frame.space (sep.sub s.read.1 (by omega) (by omega))
  have range' := fun i hi => (range i hi).2
  have data : Sift.Data sc := by
    refine ⟨tr.rankBound args.forest,?_,?_,?_,?_,?_,?_,?_⟩
    · change c.base.toNat+16*u.endIdx ≤ Memory.userLimit; have := d.low; omega
    · change c.base.toNat+16*u.endIdx ≤ sc.bottom.toNat ∨ sc.bottom.toNat+1336 ≤ c.base.toNat
      have alt : c.base.toNat+16*c.root.endIdx ≤ c.bottom.toNat ∨ c.bottom.toNat+1384 ≤ c.base.toNat := d.away
      omega
    · intro i _ hi
      have valid : i<c.root.endIdx := Nat.lt_of_lt_of_le hi bound
      let j := if i=u.root then c.root.root else i
      have good : j<c.root.endIdx := ixBound hi
      refine ⟨frame.readable (d.element i valid).ptr,?_⟩
      change CString z (memLoad z (cell c.base i) 64) (c.words j)
      rw [pointerAfter s d bound range frame rootPtr hi]
      exact unchangedString (d.element j good).str frame (outside s d range' (d.strings j good) (imm.strings j good))
    · intro i _ hi; exact frame.readable (d.read i (Nat.lt_of_lt_of_le hi bound))
    · intro i _ hi; exact frame.writable (d.write i (Nat.lt_of_lt_of_le hi bound))
    · intro i _ hi
      let j := if i=u.root then c.root.root else i
      change Apart z (memLoad z (cell c.base i) 64) ((c.words j).length+1) sc.bottom 1336
      rw [pointerAfter s d bound range frame rootPtr hi]
      exact shorter (d.strings j (ixBound hi))
    · intro r limited
      have lp : sc.table.lp=c.lp := tail.lp
      dsimp only; rw [lp]
      obtain ⟨rd,val,sep⟩ := d.sizes r limited
      exact ⟨frame.readable rd,(frame.load (n:=64) rd.1 (outside s d range' sep (imm.sizes r limited))).trans val,shorter sep⟩
  have pc : sc.ret=c.ret := by change memLoad z sc.rsp 64=_; rw [rsp]; simpa [slot] using ret.ret
  exact ⟨⟨rfl,rfl⟩,tail.args,stack,data,pc ▸ low,df⟩

end ProvableZdr.Llama2c.Trinkle
