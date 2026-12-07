import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TimerStep
import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Calls

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete Llama2c.ChatLoop Llama2c.Main.BuildTokenizerSampler

theorem timers_fileSystem {a b : KernelData} (h : TimersExpired a b) :
    b.fileSystem = a.fileSystem := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem stepTimersAux {k₀ m : KernelData} (time : TimersExpired k₀ m) :
    ∀ {u v : Thread KernelData}, u.cursor.store = k₀ →
      ExpiryLocal Img.code u.cursor.body →
      u.step Img.image = .next v →
      ∃ m', (u.withStore m).step Img.image = .next (v.withStore m') ∧
        TimersExpired v.cursor.store m' := by
  induction time with
  | refl k =>
    intro u v hk _ step
    refine ⟨v.cursor.store, ?_, .refl _⟩
    have hu := LinuxUserProofs.VM.Thread.withStore_eq_self hk
    have hv := LinuxUserProofs.VM.Thread.withStore_eq_self (t := v) rfl
    rw [hu, hv]
    exact step
  | @expire k k' file opened state deadline tm hf ht hs rest ih =>
    intro u v hk loc step
    subst hk
    have comm := stepExpiredOfLocal loc step file state deadline tm
    have bk := thread_step_store step
    have hf' : v.cursor.store.openFiles.openFiles.get? file = some opened := by
      rw [bk]; exact hf
    obtain ⟨m', step', timers'⟩ := ih (u := u.withStore (expiredKernel u.cursor.store file state deadline tm))
      (v := v.withStore (expiredKernel v.cursor.store file state deadline tm)) rfl loc comm
    exact ⟨m', step', .expire tm hf' ht hs timers'⟩

/-- Commute a single pure instruction step past an arbitrary history of timer expiries. -/
theorem stepTimers {u v : Thread KernelData} {m : KernelData}
    (loc : ExpiryLocal Img.code u.cursor.body)
    (step : u.step Img.image = .next v)
    (time : TimersExpired u.cursor.store m) :
    ∃ m', (u.withStore m).step Img.image = .next (v.withStore m') ∧
      TimersExpired v.cursor.store m' :=
  stepTimersAux time rfl loc step

/-- Timer expiries preserve both `fileSystem` and `backing`, so `FileSystemUnchanged`
    transfers directly from the untimed instruction step to the timed physical step. -/
theorem fsUnchangedOfTimers {l : Launch} {u v : Thread KernelData} {s₁ s₂ : KernelState}
    (t1 : TimersExpired u.cursor.store s₁.external)
    (t2 : TimersExpired v.cursor.store s₂.external)
    (fs : Ladder.FileSystemUnchanged { l.initial with external := u.cursor.store }
      { l.initial with external := v.cursor.store }) :
    Ladder.FileSystemUnchanged s₁ s₂ := by
  have fs1 := timers_fileSystem t1
  have fs2 := timers_fileSystem t2
  have bk1 := t1.memory.2.1
  have bk2 := t2.memory.2.1
  refine ⟨?_, ?_⟩
  · rw [fs2, fs1]
    exact fs.1
  · intro page hpage off hoff
    rw [bk2, bk1]
    exact fs.2 page (fs1 ▸ hpage) off hoff

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
