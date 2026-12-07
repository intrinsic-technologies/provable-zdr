import ProvableZdr.Llama2c.Musl.Fn.SiftCycle

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

/-- Only the visited TokenIndex records may change. The stack writes after the
entry pushes end below the six saved words. -/
def SiftCall.writes (c : SiftCall) (stackBytes : Nat) (p : List Nat) : List Range :=
  (c.bottom,stackBytes) :: (List.range p.length).map fun i => (cell c.base (pathIndex p i),16)

theorem afterEntry {c : SiftCall} (stack : Stack c) {m} (search : KeptBytes c.entryMem m c.table.writes)
    (p : List Nat) : KeptBytes c.entryMem (c.rotationMem m) (c.writes 1280 p) := by
  have size : c.bottom.toNat+1280 ≤ Memory.userLimit := by have := stack.write.1; omega
  have inside (s : Scratch) : c.bottom.toNat ≤ (c.table.scratch s).toNat ∧
      (c.table.scratch s).toNat+8 ≤ c.bottom.toNat+1280 := by
    rw [scratch_slot,stack.slotNat,stack.bottomNat]
    have := stack.low
    rcases scratch_index_bounds s with h|h <;> omega
  have first := (KeptBytes.refl c.entryMem (c.writes 1280 p)).absorb search (by
    intro w hw
    simp only [Table.writes, List.mem_cons, List.mem_ofFn] at hw
    rcases hw with rfl | ⟨j,rfl⟩
    · exact ⟨_,.head _,(inside .pc).1,(inside .pc).2,size⟩
    · exact ⟨_,.head _,(inside (.path j)).1,(inside (.path j)).2,size⟩)
  exact first.extend (KeptBytes.store ..) (.head _) (inside .pc).1 (inside .pc).2 size

theorem extendCycle {c : SiftCall} (stack : Stack c) (data : Data c) {last p v w m out start}
    (tree : Path c.root last p) (args : RotationArgs c p v w) {k : Nat} (minK : 1280 ≤ k) (maxK : k ≤ 1328)
    (before : KeptBytes start (c.rotationMem m) (c.writes k p))
    (rotation : KeptBytes (c.rotationMem m) out (cycleWrites (c.cycleCtx p w m))) :
    KeptBytes start out (c.writes k p) := by
  let cc := c.cycleCtx p w m
  have base : cc.call.rsp-304 = c.bottom := by
    change word w 4-304 = _
    rw [args.sp]; change c.rsp-1016-8-304 = c.rsp-1328; bv_omega
  have ar : cc.ar = c.table.sp+48 := args.ar
  have width : cc.width = 16 := by change (word w 7).toNat = _; rw [args.width]; rfl
  have n : cc.n = p.length := args.count
  have bound := (tree.release_capacity data.rank).1
  have low := stack.low
  have limit : c.bottom.toNat+k ≤ Memory.userLimit := by have := stack.write.1; omega
  apply before.absorb rotation
  intro r member
  change r ∈ (cc.call.rsp-304,304) :: (cc.ar,8*(cc.n+1)) ::
    (List.range cc.n).map (fun i => (cc.ptrs i,cc.width)) at member
  simp only [List.mem_cons, List.mem_map, List.mem_range] at member
  rcases member with rfl | rfl | ⟨i,hi,rfl⟩
  · rw [base]; exact ⟨_,.head _, Nat.le_refl _, by dsimp only; omega, limit⟩
  · rw [ar,n]
    refine ⟨_,.head _, ?_, ?_,limit⟩
    all_goals dsimp only; rw [stack.arrayNat,stack.bottomNat]; omega
  · rw [n] at hi
    rw [width]
    have present : (cc.ptrs i,16) ∈ c.writes k p := .tail _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    have ix := path_inside tree hi
    exact ⟨_,present,Nat.le_refl _,Nat.le_refl _,(data.read _ ix.1 ix.2).1⟩

theorem includeStack {c : SiftCall} (stack : Stack c) {m out : KernelData} {p : List Nat}
    (h : KeptBytes m out [(c.bottom,1328)]) : KeptBytes m out (c.writes 1328 p) := by
  apply (KeptBytes.refl m (c.writes 1328 p)).absorb h
  intro r hr
  rw [List.mem_singleton] at hr
  subst r
  exact ⟨_,.head _,Nat.le_refl _,Nat.le_refl _,stack.write.1⟩

/-- The chronological path is rotated towards its first entry. Index i takes
the previous contents of i+1, and the last entry takes the original root. -/
def Rotated (c : SiftCall) (path : List Nat) (out : KernelData) : Prop :=
  ∀ i < path.length, ∀ j < 16,
    memByte out (cell c.base (pathIndex path i)+BitVec.ofNat 64 j) =
    memByte c.mem (cell c.base (pathIndex path (if i+1<path.length then i+1 else 0))+BitVec.ofNat 64 j)

theorem rotated {c : SiftCall} (stack : Stack c) (data : Data c) {last path v w m out}
    (p : Path c.root last path) (a : RotationArgs c path v w)
    (entry : KeptBytes c.mem (c.rotationMem m) [(c.bottom,1328)])
    (content : Cycle.Records (c.cycleCtx path w m) out path.length) : Rotated c path out := by
  let cc := c.cycleCtx path w m
  have n : cc.n=path.length := a.count
  have width : cc.width=16 := by change (word w 7).toNat = _; rw [a.width]; rfl
  intro i hi j hj
  have src : (if i+1<path.length then i+1 else 0) < path.length := by split <;> omega
  have ix := path_inside p src
  let ptr := cell c.base (pathIndex path (if i+1<path.length then i+1 else 0))
  have lim : ptr.toNat+16 ≤ Memory.userLimit := (data.read _ ix.1 ix.2).1
  have atJ := toNat_add_ofNat lim hj
  have eq := content i (n ▸ hi) j (width ▸ hj)
  change Cycle.recordByte cc out i j =
    Cycle.recordByte cc cc.call.mem (if i<path.length then Cycle.nextIndex cc i else i) j at eq
  rw [ite_eq_left hi,Cycle.nextIndex,n] at eq
  apply eq.trans
  change memByte (c.rotationMem m) (ptr+BitVec.ofNat 64 j) = _
  apply entry.bytes _ (by omega)
  intro r hr
  rw [List.mem_singleton] at hr; subst r
  have sep : ptr.toNat+16 ≤ c.bottom.toNat ∨ c.bottom.toNat+1336 ≤ ptr.toNat := data.cellApart ix.2
  apply stack.injective.apart (by omega) stack.write.1
  change (ptr+BitVec.ofNat 64 j).toNat+1 ≤ c.bottom.toNat ∨ c.bottom.toNat+1328 ≤ (ptr+BitVec.ofNat 64 j).toNat
  omega

end ProvableZdr.Llama2c.Sift

