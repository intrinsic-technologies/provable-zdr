import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Timers
import ProvableZdr.Llama2c.BuildTokenizer.FreeCall

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Mallocng Llama2c.BuildTokenizer Llama2c.BuildTokenizer.Machine

theorem stateAfterTimers {l c I t idx i m k H}
    (data_ : Free.State (freePlan l c I t idx) i m H) (times : TimersExpired m k) :
    Free.State (freePlan l c I t idx) i k H := by
  induction times with
  | refl => exact data_
  | expire tm found target armed _ ih =>
    exact ih (retimeState data_ (.expire .start found target armed tm))

private theorem removePush {a : BitVec 64} {value : BitVec 64} {start finish : KernelData} (times : TimersExpired start finish) :
    ∀ m, start=memStore m a value → ∃ k, TimersExpired m k ∧ finish=memStore k a value := by
  induction times with
  | refl =>
    rintro m rfl; exact ⟨m,.refl _,rfl⟩
  | @expire now stop f op st dl tm found target armed rest ih =>
    rintro m rfl
    have same : (memStore m a value).openFiles=m.openFiles := by
      obtain ⟨_,eq⟩ := (KeptBytes.store m a value).eq
      rw [eq]
    obtain ⟨k,shift,eq⟩ := ih (expiredKernel m f st dl tm) (memStore_expiredKernel ..).symm
    exact ⟨k,.expire tm (same ▸ found) target armed shift,eq⟩

private theorem samePtr (a : BuildTokenizer.Free.Site) (v : Regs) {m k} (hist : TimersExpired m k) : a.ptr v k=a.ptr v m := by
  induction hist with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih.trans (by cases a <;> rfl)

/-- The allocator entry is after the CALL push. Every intervening expiry
can be transferred to the pre-push store, preserving all bytes used to
load this ordinal's pointer and the value under the guard. -/
theorem retimedCall {a : BuildTokenizer.Free.Site} {v w m finish} (passed : Free.Passed a v w m)
    (times : TimersExpired (a.child v w m).mem finish) :
    ∃ k, TimersExpired m k ∧ finish=(a.child v w k).mem ∧ Free.Passed a v w k := by
  obtain ⟨k,hist,eq⟩ := removePush times m rfl
  exact ⟨k,hist,eq,passed.pointer.trans (samePtr a v hist).symm,passed.sp,passed.index,passed.kept⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
