import ProvableZdr.Llama2c.MapWeights.InteriorSites
import ProvableZdr.Llama2c.CallLegs.Receipts

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img Llama2c.MapWeights

/-- Record every decision at a public wrapper in a half-open prefix. All the
    wrapper visits in this span share the final physical RET. -/
private theorem walkPaid {l finish} (a : List Decision) (turns : List Decision)
    (paid : ∀ e, a <+: e → e <+: a ++ turns → e.length < (a ++ turns).length →
      publicAt l e → ∃ n, ReturnedCall l e finish n ∧ poppedAt l e finish) :
    WalkReceipts l finish a (a ++ turns) := by
  induction turns generalizing a with
  | nil => exact .gap (by simp) (by intro e left _ lt; simp at lt; have := left.length_le; omega)
  | cons d rest ih =>
    have head : WalkReceipts l finish a (a ++ [d]) := by
      by_cases seen : publicAt l a
      · obtain ⟨n,receipt,pop⟩ := paid a (List.prefix_refl _) (List.prefix_append _ _) (by simp) seen
        exact .call d receipt (List.prefix_refl _) pop.2
      · apply WalkReceipts.gap (List.prefix_append _ _)
        intro e lower upper shorter
        have eq := lower.eq_of_length_le (by simp at shorter; omega)
        exact eq ▸ seen
    have tail : WalkReceipts l finish (a ++ [d]) ((a ++ [d]) ++ rest) := by
      apply ih
      intro e lower upper lt here
      exact paid e ((List.prefix_append a [d]).trans lower) (by simpa using upper) (by simpa using lt) here
    simpa using head.append tail

/-- A revisit to the wrapper shares the original caller, stack pointer and
    first pop. It gets its own receipt on the decision where it was observed. -/
private theorem receiptOfWrapper {l entry e finish n}
    (original : ReturnedCall l entry finish n) (popped : poppedAt l entry finish)
    (lo : entry <+: e) (hi : e <+: finish)
    (lt : e.length < finish.length) (same : WrapperEntry l entry e) (pub_ : publicAt l e) :
    ∃ req, ReturnedCall l e finish req ∧ poppedAt l e finish := by
  obtain ⟨pc,req,at_,request⟩ := pub_
  obtain ⟨caller,saved,back⟩ := original.caller
  have aliasWord := same.word _ saved
  have load {k k' : KernelData} (a : BitVec 64) (times : TimersExpired k k') :
      memLoad k' a 64 = memLoad k a 64 := by
    induction times with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  have wordEq := load (reg (atPrefix l entry) .rsp) same.timers
  have pop : poppedAt l e finish := by
    refine ⟨original.popped.trans (congrArg (· + 8) same.rsp.symm),?_⟩
    rw [same.rsp,wordEq]
    exact popped.2
  refine ⟨req,⟨?_,original.normal,?_,⟨pc,at_,request⟩,⟨caller,aliasWord,back⟩,pop.1⟩,pop⟩
  · obtain ⟨turns,h⟩ := hi
    refine ⟨turns,?_,h.symm⟩
    rintro rfl
    simp only [List.append_nil] at h
    exact (Nat.ne_of_lt lt) (congrArg List.length h)
  · obtain ⟨pre,rfl⟩ := lo
    intro mid rest path ne popped
    apply original.first (pre ++ mid) rest (by simpa only [List.append_assoc] using path) ne
    simpa only [←List.append_assoc,same.rsp,wordEq] using popped

/-- The allocator closure excludes all public sites except its own wrapper.
    Every prefix at that wrapper is paid at this particular table's return. -/
theorem tableWalkReceipts {l entry q start stack x d n}
    (reach : MallocReach.certificate.InteriorPC l entry start stack)
    (repeat_ : WrapperIdentity 0x40639d l entry start stack)
    (path : AllocatorInterior l instrs entry start stack q x)
    (receipt : ReturnedCall l entry (q ++ [d]) (some n)) (pop : poppedAt l entry (q ++ [d])) :
    WalkReceipts l (q ++ [d]) entry (q ++ [d]) := by
  obtain ⟨turns,_,finish⟩ := receipt.interval
  rw [finish] at receipt ⊢
  apply walkPaid
  intro e lo hi lt pub_
  rw [←finish] at hi lt ⊢
  have before : e <+: q := List.prefix_of_prefix_length_le hi (List.prefix_append _ _)
    (by simp only [List.length_append,List.length_singleton] at lt; omega)
  obtain ⟨z,inside⟩ := ReadCheckpoint.checkpointInteriorPrefix path lo before
  rcases MallocReach.classify reach inside with ⟨_,_,_,pc⟩ | off
  · exact receiptOfWrapper (finish.symm ▸ receipt) pop lo hi lt (repeat_ inside pc) pub_
  · exact (MallocReach.noPublic off pub_).elim

end ProvableZdr.Llama2c.BuildTokenizer.Machine
