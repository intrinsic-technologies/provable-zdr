import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyStorage
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Quiet

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts

/-- Successful execution satisfies the postcondition. Failure cannot restart the
handler on a newly grown stack. -/
def CopyRun {α : Type} (c : Context) (a : SysM α) (post : α → Context → Prop) : Prop :=
  match a.run c with
  | .ok (v,after) => post v after
  | .error stop => ∀ id st n rem, stop ≠ .input (.grewStack id st n rem)

theorem CopyRun.ok {α} {c a post} (proved : @CopyRun α c a post) {v last}
    (actual : a.run c = .ok (v,last)) : post v last := by simpa only [CopyRun,actual] using proved

theorem CopyRun.no_growth {α} {c a post} (proved : @CopyRun α c a post) {id st n left} :
    a.run c ≠ .error (.input (.grewStack id st n left)) := by
  intro actual
  simp only [CopyRun,actual] at proved
  exact proved _ _ _ _ rfl

theorem CopyRun.of_result {α} {c m post}
    (ng : ∀ id st n left, m.run c ≠ .error (.input (.grewStack id st n left)))
    (done_ : ∀ v last, m.run c = .ok (v,last) → post v last) : @CopyRun α c m post := by
  unfold CopyRun
  cases run : m.run c with
  | error err => rintro id st n left rfl; exact ng _ _ _ _ run
  | ok p => exact done_ _ _ run

theorem CopyRun.bind {α β} {c : Context} {m : SysM α} {f : α → SysM β} {post}
    (before : CopyRun c m (fun x mid => CopyRun mid (f x) post)) : CopyRun c (m >>= f) post := by
  unfold CopyRun at before ⊢
  rw [StateT.run_bind]
  cases run : m.run c <;> simp only [run] at before
  · exact before
  · exact before

theorem CopyRun.after_ok {α β} {c mid : Context} {m : SysM α} {f : α → SysM β} {x post}
    (first : m.run c = .ok (x,mid)) (rest : CopyRun mid (f x) post) : CopyRun c (m >>= f) post := by
  apply CopyRun.bind
  simpa only [CopyRun,first] using rest

theorem CopyRun.then_do {α β} {c : Context} {m : SysM α} {f : α → SysM β} {pred post}
    (first : CopyRun c m pred) (next : ∀ v mid, pred v mid → CopyRun mid (f v) post) :
    CopyRun c (m >>= f) post := by
  apply CopyRun.bind
  unfold CopyRun at first ⊢
  cases ran : m.run c with
  | error e => simpa only [ran] using first
  | ok pair =>
    rw [ran] at first
    exact next pair.1 pair.2 first

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
