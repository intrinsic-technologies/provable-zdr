import ProvableZdr.Llama2c.Game.SiteIntervals

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete

/-- After chat these are the physical cuts, including B4's return and C's exit
entry. None enters malloc or calloc. -/
inductive CleanupCut : Cut → Prop
  | chatBack : CleanupCut .chatBack
  | freeSampler : CleanupCut .freeSampler
  | samplerFreed : CleanupCut .samplerFreed
  | freeTokenizer : CleanupCut .freeTokenizer
  | tokenizerFreed : CleanupCut .tokenizerFreed
  | freeTransformer : CleanupCut .freeTransformer
  | transformerFreed : CleanupCut .transformerFreed
  | mainBack : CleanupCut .mainBack
  | exit : CleanupCut .exit

/-- Site facts for the exact prefix at any teardown handoff. On the exit
handoff the global lock, fini array, TID and selected space come from that
same prefix's carry. -/
theorem siteAtBoundary {l c ds} (tail : CleanupCut c) (boundary : SiteBoundary l c ds) :
    SiteFacts l ds := by
  obtain ⟨here,H,cut⟩ := boundary
  have pc := here.1.1.rip
  constructor
  · rintro p atPc (rfl | rfl) <;>
      have eq := pc.symm.trans atPc.rip <;> cases tail <;> contradiction
  · intro atExit
    have eq := pc.symm.trans atExit.rip
    have isExit : c = .exit := by cases tail <;> first | rfl | contradiction
    subst c
    obtain ⟨sp,present,_⟩ := cut.kernel.space
    exact ⟨cut.shutdown,cut.tid (by decide),sp,present⟩

/-- A pending syscall cannot be a userspace observation at allocator or exit
entry, independent of how much data is still buffered. -/
theorem siteWhilePending {l : Launch} {ds : List Decision} {task : Task} {entry : SyscallEntry}
    (found : (atPrefix l ds).external.task? l.tid = some task) (phase : task.phase = .syscall entry) :
    SiteFacts l ds := by
  have away {pc} (atPc : AtPC l (atPrefix l ds) pc) : False := by
    obtain ⟨u,h,user⟩ := atPc.user
    cases Option.some.inj (found.symm.trans h)
    rw [phase] at user
    cases user
  exact ⟨fun _ h => (away h).elim, fun h => (away h).elim⟩

/-- The two straight-line caller tails contain no allocator or exit entry. The
intervals end immediately before the CALL's destination at exit entry. -/
theorem siteInCaller {l : Launch} {ds : List Decision}
    (pc : let rip := (Machine.ThreadContext.capture (atPrefix l ds)).RIP.toNat
          (0x401293 ≤ rip ∧ rip < 0x4012d0) ∨ (0x405ef3 ≤ rip ∧ rip < 0x405efa)) :
    SiteFacts l ds := by
  have away {p : BitVec 64} (atPc : AtPC l (atPrefix l ds) p)
      (observed : p = 0x40639d ∨ p = 0x406040 ∨ p = 0x401040) : False := by
    dsimp only at pc
    rw [atPc.rip] at pc
    rcases observed with rfl | rfl | rfl <;> revert pc <;> decide
  exact ⟨fun _ atPc h => (away atPc (h.imp_right Or.inl)).elim,
    fun atPc => (away atPc (.inr (.inr rfl))).elim⟩

end ProvableZdr.Llama2c.Main.Cleanup
