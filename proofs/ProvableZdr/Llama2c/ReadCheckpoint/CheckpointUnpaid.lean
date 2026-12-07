import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointInterior
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSites

namespace ProvableZdr.Llama2c.ReadCheckpoint
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img

theorem checkpointInteriorPrefix {l entry start outer now x} (path : AllocatorInterior l instrs entry start outer now x)
    {p} (lower : entry <+: p) (upper : p <+: now) :
    ∃ z, AllocatorInterior l instrs entry start outer p z := by
  induction path with
  | entryState ex eqn =>
    obtain rfl := lower.eq_of_length_le upper.length_le
    exact ⟨_,.entryState ex eqn⟩
  | @step prev x y d prior before go ih =>
    by_cases len : p.length ≤ prev.length
    · exact ih (List.prefix_of_prefix_length_le upper (List.prefix_append prev [d]) len)
    · obtain rfl := upper.eq_of_length_le (by simp; omega)
      exact ⟨_,prior.step before go⟩

/-- A first FILE invocation cannot pay a receipt at an interior prefix.
    A repeated wrapper entry has the original RSP, and an interior RSP never
    reaches that value plus eight. -/
theorem checkpointUnpaid {l entry start outer now x}
    (path : AllocatorInterior l instrs entry start outer now x)
    (ordinary : OrdinaryTravel.NoEntry l [] entry)
    (bound : AllocatorStackBound l instrs entry start outer)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (same : ∀ {p z}, AllocatorInterior l instrs entry start outer p z →
      publicAt l p → reg (atPrefix l p) .rsp = reg (atPrefix l entry) .rsp) :
    ∀ a b n, b <+: now → ¬ReturnedCall l a b n := by
  have anchor : entry <+: now := by
    induction path with
    | entryState => exact List.prefix_refl _
    | step prior _ _ ih => exact ih.trans (List.prefix_append _ _)
  intro a b n sub ret
  obtain ⟨turns,ne,rfl⟩ := ret.interval
  have lo := List.prefix_append a turns
  have nested := lo.trans sub
  have site : publicAt l a := by obtain ⟨pc,at_,request⟩ := ret.entry; exact ⟨pc,n,at_,request⟩
  by_cases earlier : a.length < entry.length
  · exact ordinary a List.nil_prefix (List.prefix_of_prefix_length_le nested anchor (Nat.le_of_lt earlier)) earlier site
  · have low := List.prefix_of_prefix_length_le anchor nested (Nat.le_of_not_gt earlier)
    obtain ⟨_,atA⟩ := checkpointInteriorPrefix path low nested
    obtain ⟨_,atB⟩ := checkpointInteriorPrefix path (low.trans lo) sub
    have stack := same atA site
    have top := bound atB
    rw [ret.popped,stack,BitVec.toNat_add, Nat.mod_eq_of_lt (by simpa using room)] at top
    simp at top
    omega

private theorem invAfterTimers {k k' H E} (times : TimersExpired k k')
    (inv : HeapInv E k H) : HeapInv E k' H := by
  induction times with
  | refl => exact inv
  | expire _ _ _ _ _ ih => exact ih inv.expired

/-- Re-establish the existential heap and the universal census at a repeated
    FILE wrapper entry. Expiries preserve this very heap's memory invariant. -/
theorem checkpointWrapperSite {l entry now H} (heap : HeapAt l entry H)
    (span : entry <+: now) (wrapper : ScratchDepth.Interior.WrapperEntry l entry now)
    (unpaid : ∀ a b n, b <+: now → ¬ReturnedCall l a b n)
    (pc : (atPrefix l now).RIP = 0x40639d) (size : (reg (atPrefix l now) .rdi).toNat = 1264)
    (image : (firstHeap l).dataBase ≤ 3) (limit : CurrentDataLimit (atPrefix l now).external) :
    SiteFacts l now := by
  obtain ⟨turns,rfl⟩ := span
  obtain ⟨fixed,k,history⟩ := heap.history
  have gap : NoReturn l entry turns := by
    intro a b rest eqn _ n
    exact unpaid a b n ⟨rest,eqn.symm⟩
  have current : HeapAt l (entry ++ turns) H :=
    ⟨invAfterTimers wrapper.timers heap.inv,heap.base,_,_,history.travel turns gap⟩
  exact checkpointFileMallocSiteOfFirstHeap current (firstHeapBeforeAnyReturn unpaid) pc size image
    (fun _ _ found soft => limit.soft found soft)

end ProvableZdr.Llama2c.ReadCheckpoint
