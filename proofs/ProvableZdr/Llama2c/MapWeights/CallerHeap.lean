import ProvableZdr.Llama2c.MapWeights.EndpointMode

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Mallocng Llama2c.Calls Musl.Stdio Llama2c.Main.BuildTokenizerSampler

/-- Reconstruct the outer caller's heap window from the selected heap and the
    entry window's foreign placement. Owning one returned allocation rules out
    the uninitialized-allocator branch of the auxv invariant. -/
theorem Live.callerHeap {p g J m H ranges sp below above} (r : Ready p)
    (live : Live p g J m) {grant : Grant} (completed : grant ∈ g)
    (old : HeapHere p.env H p.tp ranges p.outer.mem sp below above)
    (foreign : FileHeap.Foreign p.env (sp-BitVec.ofNat 64 below) (below+above))
    (covers : ∀ k ∈ ranges, k ∈ keep p ∨ Within (keepRange k) (windowRange sp below above)) :
    HeapHere p.env J p.tp ranges m sp below above := by
  have inside {k : Range} (sub : Within k (windowRange sp below above)) : FileHeap.Foreign p.env k.1 k.2 := by
    obtain ⟨f,hf,lo,hi⟩ := foreign
    exact ⟨f,hf,Nat.le_trans lo sub.1,Nat.le_trans sub.2 hi⟩
  have away {k : Range} (f : FileHeap.Foreign p.env k.1 k.2) {region} (hr : region∈J.regions) :
      NumDisjoint region.range k := by
    obtain ⟨a,ha,lo,hi⟩ := f
    exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩ (live.heap.inv.1.regionsForeign region hr a ha)
  have win := live.perms.window r.code foreign old.window live.heap.window.injective
  refine ⟨win,live.heap.inv,live.heap.sys,live.heap.errno,old.tpOut,
    { old.stackOff with regions := fun _ hr => away foreign hr },live.heap.tpOff,live.heap.errnoOff,
    fun zero => False.elim (initOfAlloc live.heap.inv (live.owns r completed) zero),?_,?_⟩
  · intro k hk
    refine ⟨?_,(old.keepOff k hk).2⟩
    rcases covers k hk with retained | sub
    · exact (live.heap.keepOff _ (List.mem_append_left _ retained)).1
    · exact fun _ member => (away (inside sub) member).symm
  · intro k hk
    rcases covers k hk with retained | sub
    · exact live.heap.keepMapped _ (List.mem_append_left _ retained)
    · exact live.perms.readable (inside sub) (old.keepMapped _ hk)

/-- Main's combined keep list also contains its 976-byte frame and the two
    chat sentinels. These three lie inside main's original foreign window. -/
theorem Plan.samplerCoverage {p : Plan} (old : Window p.outer.mem (p.outer.rsp+120+968) 32712 56) :
    let B := p.outer.rsp+120
    ∀ k ∈ samplerKeep p.outer.mem B, k ∈ MapWeights.keep p.withEndpointRanges ∨
      Within (keepRange k) (windowRange (B+968) 32712 56) := by
  let B := p.outer.rsp+120
  have low := old.low
  change 32712 ≤ (B+968).toNat at low
  have sum : (B+968).toNat=B.toNat+968 := by bv_omega
  have start := old.base
  change (B+968-BitVec.ofNat 64 32712).toNat=(B+968).toNat-32712 at start
  dsimp only
  intro k member
  rcases List.mem_append.mp member with fixed | static
  · rcases List.mem_append.mp fixed with args | sent
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at args
      rcases args with rfl|rfl|rfl|rfl
      · right; unfold Within; dsimp only [keepRange,windowRange]; rw [start,sum]; change B.toNat+968-32712 ≤ B.toNat ∧ B.toNat+976 ≤ B.toNat+968-32712+(32712+56); rw [sum] at low; omega
      all_goals left; apply p.endpointKeep; simp [endpointRanges]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at sent
      rcases sent with rfl|rfl
      all_goals
        right; unfold Within; dsimp only [keepRange,windowRange]; rw [start,sum]
        rw [sum] at low
        dsimp only [B] at *; bv_omega
  · exact .inl (p.staticKeep static)

end ProvableZdr.Llama2c.MapWeights
