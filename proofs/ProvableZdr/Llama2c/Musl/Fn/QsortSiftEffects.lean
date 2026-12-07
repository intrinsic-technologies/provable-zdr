import ProvableZdr.Llama2c.Musl.Fn.QsortRecords
import ProvableZdr.Llama2c.Musl.Fn.QsortSpills
import ProvableZdr.Llama2c.Musl.Fn.TrinkleSift

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- Reconstruct the table of string operands after a reordering of whole records.
The actual pointer in each output record selects its original, immutable string. -/
theorem Vocab.afterCopies {c m out keys L src} (s : Stack c) (d : Vocab c m keys L)
    (frame : KeptBytes m out (sortWrites c)) (inside : ∀ i < 32000, src i < 32000)
    (moves : Copies c m out src) : Vocab c out (keys ∘ src) L := by
  have sep (i : Nat) (hi : i < 32000) (r : Range) (hr : r ∈ sortWrites c) :
      Apart m (memLoad m (cell (header c).base i) 64) ((keys i).length+1) r.1 r.2 := by
    simp only [sortWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact (d.strings i hi).sub s.read.1 (Nat.le_refl _) (by dsimp only; omega)
    · exact d.immutable i hi
  refine ⟨frame.readable d.read,frame.writable d.write,d.away,?_,?_,?_,fun i hi => d.short _ (inside i hi)⟩
  · intro i hi
    refine ⟨frame.readable (d.element i hi).ptr,?_⟩
    rw [moves.pointer hi]
    exact Trinkle.unchangedString (d.element _ (inside i hi)).str frame (sep _ (inside i hi))
  · intro i hi; rw [moves.pointer hi]; exact Apart.of_space' frame.space (d.strings _ (inside i hi))
  · intro i hi; rw [moves.pointer hi]; exact Apart.of_space' frame.space (d.immutable _ (inside i hi))

theorem siftStackLocation {c u keys w m} (stk : Stack c) (sp : word w 4 = (header c).sp-8) :
    (siftChild (header c) u keys w m).bottom.toNat = c.rsp.toNat-2224 := by
  let sc := siftChild (header c) u keys w m
  have lo := stk.low
  have pc : sc.rsp.toNat=c.rsp.toNat-896 := by
    change (word w 4).toNat=_
    rw [sp,show (header c).sp-8=c.rsp-896 by change c.rsp-888-8=_; bv_omega]
    exact rsp_sub_toNat (by omega : 896 ≤ c.rsp.toNat)
  exact (rsp_sub_toNat (by omega : 1328 ≤ sc.rsp.toNat)).trans (by rw [pc]; omega)

theorem siftEffects {c u keys L v w m m' pair W last p} (stk : Stack c) (frame : KeptBytes c.mem m W)
    (d : Vocab c m keys L) (end_ : u.endIdx ≤ 32000) (tree : Path u last p)
    (args : SiftDispatch (header c) u keys v w (siftMem (header c) u m pair))
    (writes : KeptBytes (siftMem (header c) u m pair) m'
      ((siftChild (header c) u keys w (siftMem (header c) u m pair)).writes 1328 p))
    (rot : Sift.Rotated (siftChild (header c) u keys w (siftMem (header c) u m pair)) p m') :
    KeptBytes m m' (sortWrites c) ∧ Copies c m m' (sourceIndex p) ∧ Vocab c m' (keys ∘ sourceIndex p) L := by
  let t := header c
  let z := siftMem t u m pair
  let sc := siftChild t u keys w z
  have push := siftFrame t u m pair
  have inj := AllInjective.of_space frame.space stk.injective
  have range : ∀ i ∈ p, i<32000 := by
    intro i hi; have bound := (tree.bounds.2.1 i hi).2; have := u.root_inside; omega
  have bottomNat := stk.bot
  have lo := stk.low
  have scratch (r : Range) (hr : r ∈ siftStores t) : scratchWrite c r := by
    have kl := siftStoreBounds stk hr; unfold scratchWrite; omega
  have both := push.trans writes
  have sites : ∀ r ∈ siftStores t ++ sc.writes 1328 p, pathWrite c p r := by
    intro r hr
    rcases List.mem_append.mp hr with init | called
    · exact Or.inl (scratch r init)
    · simp only [Sift.SiftCall.writes,List.mem_cons,List.mem_map,List.mem_range] at called
      rcases called with rfl | ⟨j,hj,rfl⟩
      · have sb := siftStackLocation (u := u) (keys := keys) (m := z) stk args.sp
        left; change (bottom c).toNat ≤ sc.bottom.toNat ∧ sc.bottom.toNat+1328 ≤ (bottom c).toNat+2288
        change sc.bottom.toNat=c.rsp.toNat-2224 at sb; omega
      · exact Or.inr ⟨_,Trinkle.pathIndex_mem hj,rfl⟩
  have whole := rotationFrame stk d range both sites
  have before : Copies c m z (sourceIndex []) := by
    apply rotationCopies stk d inj (List.nodup_nil) (by simp) push (fun r hr => Or.inl (scratch r hr))
    simp
  have moves : Copies c m m' (sourceIndex p) := by
    apply rotationCopies stk d inj tree.bounds.1 range both sites
    intro k hk b hb
    let j := Sift.pathIndex p (nextOnPath p.length k)
    have inside : j < 32000 := range j (Trinkle.pathIndex_mem (by unfold nextOnPath; split <;> omega))
    have src : sourceIndex [] j=j := sourceOutside (by simp)
    refine (rot k hk b hb).trans ?_
    change memByte z (cell t.base j+BitVec.ofNat 64 b) = memByte m (cell t.base j+BitVec.ofNat 64 b)
    simpa only [src] using before j inside b hb
  exact ⟨whole,moves,d.afterCopies stk whole (fun _ => sourceBound range) moves⟩

end ProvableZdr.Llama2c.Qsort
