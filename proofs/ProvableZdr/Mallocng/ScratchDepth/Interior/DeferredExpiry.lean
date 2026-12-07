import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TimerStep
import LinuxUserProofs.VM.CallSteps

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A thread reached after any number of accepted expiries keeps its cursor
    and frames. The store history starts at the thread used by the native
    call proof, so its syscall continuation still belongs to that invocation. -/
def Shifted (source actual : Thread KernelData) : Prop :=
  ∃ k, TimersExpired source.cursor.store k ∧ actual = source.withStore k

theorem Shifted.start (t : Thread KernelData) : Shifted t t :=
  ⟨_,.refl _,(Thread.withStore_eq_self rfl).symm⟩

theorem Shifted.afterTimer {source actual : Thread KernelData} (h : Shifted source actual)
    {file opened st dl} (tm : TimeState) (found : actual.cursor.store.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .timerfd st) (armed : st.timer = .armed dl) :
    Shifted source (actual.withStore (expiredKernel actual.cursor.store file st dl tm)) := by
  obtain ⟨k,hist,rfl⟩ := h
  exact ⟨_,hist.appendExpiry tm found target armed,rfl⟩

private theorem times_step {img : Image KernelData} {a b : KernelData} (times : TimersExpired a b) :
    ∀ {t u : Thread KernelData}, t.cursor.store = a → ExpiryLocal img.code t.cursor.body →
      t.step img = .next u → ∃ k', TimersExpired u.cursor.store k' ∧
        (t.withStore b).step img = .next (u.withStore k') := by
  induction times with
  | refl a =>
    intro t u store _ next
    subst a
    exact ⟨_,.refl _,by simpa only [Thread.withStore_eq_self rfl] using next⟩
  | @expire a _ file opened st dl tm found target armed rest ih =>
    intro t u store loc next
    subst a
    have shift := ProvableZdr.Llama2c.Main.BuildTokenizerSampler.stepExpiredOfLocal loc next file st dl tm
    obtain ⟨k',h,go⟩ := ih (t := t.withStore _) (u := u.withStore _) rfl loc shift
    have files := congrArg KernelData.openFiles (thread_step_store next)
    exact ⟨k',.expire tm (by rw [files]; exact found) target armed h,go⟩

/-- Only the executing cursor needs an expiry proof to replay the next
    native instruction, including a jump, direct call or nested return. -/
theorem Shifted.next {img : Image KernelData} {t actual u : Thread KernelData}
    (h : Shifted t actual) (loc : ExpiryLocal img.code t.cursor.body) (next : t.step img = .next u) :
    ∃ actual', actual.step img = .next actual' ∧ Shifted u actual' := by
  obtain ⟨k,hist,rfl⟩ := h
  obtain ⟨k',hist',go⟩ := times_step hist rfl loc next
  exact ⟨_,go,_,hist',rfl⟩

theorem Shifted.ready {t actual : Thread KernelData} (h : Shifted t actual) {P : KernelData → Prop}
    (keeps : ExpiryKeeps P) (ready : P t.cursor.store) : P actual.cursor.store := by
  obtain ⟨k,hist,rfl⟩ := h
  exact keeps.along hist ready

end ProvableZdr.Mallocng.ScratchDepth.Interior
