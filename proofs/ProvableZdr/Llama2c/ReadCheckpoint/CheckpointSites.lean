import ProvableZdr.Llama2c.Game.SiteIntervals
import ProvableZdr.Llama2c.CallLegs.OrdinaryTravel

namespace ProvableZdr.Llama2c.ReadCheckpoint

open LinuxUser LinuxUserProofs Spec Composition Concrete Mallocng CallLegs.OrdinaryTravel

private theorem excludesHeapReturn {l entry stop n}
    (ordinary : NoEntry l [] stop) (ret : ReturnedCall l entry stop n) : False := by
  obtain ⟨suffix, nonempty, eq⟩ := ret.interval
  obtain ⟨pc, atPc, request⟩ := ret.entry
  have positive := List.length_pos_iff.mpr nonempty
  exact ordinary entry List.nil_prefix ⟨suffix, eq.symm⟩
    (by rw [eq, List.length_append]; omega) ⟨pc, n, atPc, request⟩

/-- Before the first public heap entry all possible receipt histories still
    describe the launch heap, including histories with empty travel steps. -/
theorem firstHeapOfNoEntry {l ds H fixed k} (history : Receipts l ds H fixed k)
    (ordinary : NoEntry l [] ds) : H = firstHeap l := by
  induction history with
  | start => rfl
  | travel prior turns gap ih =>
    apply ih
    intro p empty sub shorter
    exact ordinary p empty (sub.trans (List.prefix_append _ turns))
      (Nat.lt_of_lt_of_le shorter (List.prefix_append _ turns).length_le)
  | fixed _ ret _ _ _ _ | encode _ ret _ _ _ _ | free _ ret _ _ _ _ =>
    exact (excludesHeapReturn ordinary ret).elim

/-- A schedule can revisit the first FILE malloc entry before its first RET.
    Every recorded heap is still the launch heap on those prefixes. -/
theorem firstHeapBeforeAnyReturn {l finish}
    (unpaid : ∀ a b n, b <+: finish → ¬ ReturnedCall l a b n) :
    ∀ H, HeapAt l finish H → H = firstHeap l := by
  have before {ds H fixed k} (history : Receipts l ds H fixed k)
      (sub : ds <+: finish) : H = firstHeap l := by
    induction history with
    | start => rfl
    | travel prior turns outside ih => exact ih ((List.prefix_append _ _).trans sub)
    | fixed _ ret _ _ _ _ | encode _ ret _ _ _ _ | free _ ret _ _ _ _ =>
      exact (unpaid _ _ _ sub ret).elim
  intro H recorded
  obtain ⟨_,_,history⟩ := recorded.history
  exact before history (List.prefix_refl _)

/-- Extend the entry cut's launch history to the first FILE malloc.
    The malloc instruction itself is the right endpoint of the interval. -/
theorem beforeFileMalloc {l ds turns} (prior : NoEntry l [] ds)
    (reader : NoEntry l ds (ds ++ turns)) : NoEntry l [] (ds ++ turns) := by
  intro p initial sub lt
  by_cases earlier : p.length < ds.length
  · exact prior p initial (List.prefix_of_prefix_length_le sub (List.prefix_append ds turns) (Nat.le_of_lt earlier)) earlier
  · exact reader p (List.prefix_of_prefix_length_le (List.prefix_append ds turns) sub (Nat.le_of_not_gt earlier)) sub lt

/-- Census and allowance at the fdopen allocation before any public heap
    call has returned. The request size comes from this prefix's RDI. -/
theorem checkpointFileMallocSiteOfFirstHeap {l ds H} (heap : HeapAt l ds H)
    (first : ∀ J, HeapAt l ds J → J = firstHeap l)
    (pc : (Machine.ThreadContext.capture (atPrefix l ds)).RIP = 0x40639d)
    (bytes : (reg (atPrefix l ds) .rdi).toNat = 1264)
    (image : (firstHeap l).dataBase ≤ 3)
    (limit : ∀ proc lim, (atPrefix l ds).external.currentProcess? = some proc →
      proc.limits[RLIMIT_DATA]? = some lim → Llama2c.dataLimit ≤ lim.soft.toNat) :
    SiteFacts l ds := by
  constructor
  · intro addr atAddr _
    dsimp only
    intro _
    have eq := atAddr.rip.symm.trans pc
    subst addr
    refine ⟨⟨H, heap⟩, ?_⟩
    intro J recorded
    refine ⟨recorded.inv.2.2.budget, ?_⟩
    have same := first J recorded
    intro proc lim selected limits
    have soft := limit proc lim selected limits
    change 5368709120 ≤ lim.soft.toNat at soft
    change J.dataBase + J.dataPages + needPages (if (0x40639d : BitVec 64) = 0x406040 then _ else _) ≤ lim.soft.toNat / 4096
    rw [ite_eq_right (by decide : (0x40639d : BitVec 64) ≠ 0x406040), bytes, same]
    have zero : (firstHeap l).dataPages = 0 := rfl
    rw [zero, show needPages 1264 = 264 by decide]
    omega
  · intro atExit
    exact absurd (pc.symm.trans atExit.rip) (by decide : (0x40639d : BitVec 64) ≠ 0x401040)

/-- Census and allowance at the fdopen allocation before any public heap
    call has returned. The request size comes from this prefix's RDI. -/
theorem checkpointFileMallocSite {l ds H} (heap : HeapAt l ds H)
    (ordinary : NoEntry l [] ds)
    (pc : (Machine.ThreadContext.capture (atPrefix l ds)).RIP = 0x40639d)
    (bytes : (reg (atPrefix l ds) .rdi).toNat = 1264)
    (image : (firstHeap l).dataBase ≤ 3)
    (limit : ∀ proc lim, (atPrefix l ds).external.currentProcess? = some proc →
      proc.limits[RLIMIT_DATA]? = some lim → Llama2c.dataLimit ≤ lim.soft.toNat) :
    SiteFacts l ds := by
  apply checkpointFileMallocSiteOfFirstHeap heap _ pc bytes image limit
  intro J recorded
  obtain ⟨fixed,k,history⟩ := recorded.history
  exact firstHeapOfNoEntry history ordinary

/-- The fatal reader diagnostics branch at the exported exit entry. -/
theorem checkpointExitSite {l ds}
    (pc : (Machine.ThreadContext.capture (atPrefix l ds)).RIP = 0x401040)
    (reads : CallLegs.ExitReads (atPrefix l ds).external)
    (tid : X86Proofs.memLoad (atPrefix l ds).external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val)
    (selected : ∃ sp, (atPrefix l ds).external.currentSpace? = some sp) : SiteFacts l ds := by
  constructor
  · rintro addr atAddr (rfl | rfl) <;> exact (by decide : (0x401040 : BitVec 64) ≠ _) (pc.symm.trans atAddr.rip) |>.elim
  · exact fun _ => ⟨reads, tid, selected⟩

end ProvableZdr.Llama2c.ReadCheckpoint
