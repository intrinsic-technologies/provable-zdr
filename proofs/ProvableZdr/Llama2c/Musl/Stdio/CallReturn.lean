import ProvableZdr.Llama2c.Musl.Stdio.ReturnTimer
import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Spec.Llama2c.TtyLaunch
import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.Musl.Stdio.CallReturn
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

theorem unarmed {s tty ckpt tok} (files : Spec.Llama2c.OpenedOnly s tty ckpt tok) : NoArmedTimer s.external := by
  intro id f st dl entry timer
  obtain tty|⟨file,_⟩ := files id f entry
  · rw [tty] at timer; contradiction
  · rcases file with ckpt|tok <;> simp_all

theorem expiry_eq {k out} (quiet : NoArmedTimer k) (steps : TimersExpired k out) : out=k := by
  cases steps with
  | refl => rfl
  | expire _ found timer armed _ => exact False.elim (quiet _ _ _ _ found timer armed)

theorem noTimersAfter {img : Image KernelData} {n t u} (h : StepsN img n t u)
    (nt : NoArmedTimer t.cursor.store) : NoArmedTimer u.cursor.store := by
  unfold NoArmedTimer
  rw [stepsN_store h]; exact nt

/-- At a native return, allow any finite sequence of genuine expiries
    before the caller consumes the postcondition. -/
theorem afterExpiries {img : Image KernelData} {K : Knows} {L : Lifting img K} {α : Type}
    {tid : Tid} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc t n} (post : ∀ k, TimersExpired t.cursor.store k → Q acc (t.withStore k)) :
    CallsSegment L tid obs Q n acc t := by
  refine ⟨fun _ log u => log = acc ∧ ∃ k, TimersExpired t.cursor.store k ∧ u = t.withStore k, ?_, ?_, rfl, t.cursor.store, .refl _, (Thread.withStore_eq_self (t := t) rfl).symm⟩
  · rintro _ _ _ ⟨rfl, k, expired, rfl⟩
    exact .inl (post k expired)
  · rintro _ _ _ _ file opened state deadline time ⟨rfl, k, expired, rfl⟩ found target armed
    exact ⟨rfl, _, expired.appendExpiry time found target armed, rfl⟩

private theorem segmentAtReturn {img : Image KernelData} {K : Knows} {L : Lifting img K} {α : Type}
    {tid : Tid} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc t bound o} (path : ExecWithin img bound t o) (empty : t.stack=[])
    (frames : List (Frame KernelData))
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (post : ∀ u, u.cursor.store.openFiles = t.cursor.store.openFiles → ReturnThread img frames o u →
      (ExpiryLocalImage img → ExpiryLocal img.code u.cursor.body) → CallsSegment L tid obs Q 0 acc u) :
    CallsSegment L tid obs Q bound acc (t.withStack frames) := by
  obtain ⟨n,u,size,pure_,step⟩ := path
  obtain ⟨F,hf⟩ := Thread.step_func step (by simp)
  by_cases inside : u.index+1<(F.counts u.label).length
  · rw [Thread.step_inside hf inside] at step
    split at step <;> contradiction
  · rw [Thread.step_last hf inside] at step
    obtain ⟨stack,returned⟩ := Thread.transfer_eq_done step
    have under := pure_.append frames
    rw [empty,stack,List.nil_append] at under
    have out : ReturnThread img frames o (u.withStack frames) := ⟨F,hf,inside,rfl,returned⟩
    have files := congrArg KernelData.openFiles (stepsN_store pure_)
    have finish_ := post (u.withStack frames) files out (fun loc =>
      (stepsN_expiredKernel loc (locality loc) pure_ 0 {} ⟨.monotonic, 0⟩ default).2.1)
    exact (CallsInvariant.steps (t:=t.withStack frames) locality under finish_).mono (by omega)

/-- Lift the pure tail of a returning stdio call while retaining expiry
    histories at its native return. -/
theorem segmentAfterExpiries {img : Image KernelData} {K : Knows} {L : Lifting img K} {α : Type}
    {tid : Tid} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc t bound o} (path : ExecWithin img bound t o) (empty : t.stack=[])
    (frames : List (Frame KernelData))
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (post : ∀ u, u.cursor.store.openFiles = t.cursor.store.openFiles → ReturnThread img frames o u → ∀ k, TimersExpired u.cursor.store k → Q acc (u.withStore k)) :
    CallsSegment L tid obs Q bound acc (t.withStack frames) := by
  apply segmentAtReturn path empty frames locality
  intro u files ret _
  exact afterExpiries (post u files ret)

/-- Supply the actual native output store after all expiries over the
    call tail, including any immediately before RET. -/
theorem segmentReturning {img : Image KernelData} {K : Knows} {L : Lifting img K} {α : Type}
    {tid : Tid} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc t bound o} (path : ExecWithin img bound t o) (empty : t.stack=[])
    (frames : List (Frame KernelData))
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (post : ∀ u m, TimersExpired o.store m → ReturnThread img frames {o with store := m} u → Q acc u) :
    CallsSegment L tid obs Q bound acc (t.withStack frames) := by
  apply segmentAtReturn path empty frames locality
  intro u _ ret localAtReturn
  exact atReturned ret localAtReturn post

theorem segment {img : Image KernelData} {K : Knows} {L : Lifting img K} {α : Type}
    {tid : Tid} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc t bound o} (path : ExecWithin img bound t o) (empty : t.stack=[])
    (frames : List (Frame KernelData)) (nt : NoArmedTimer t.cursor.store)
    (locality : ExpiryLocalImage img → ExpiryLocal img.code t.cursor.body)
    (post : ∀ u, ReturnThread img frames o u → Q acc u) :
    CallsSegment L tid obs Q bound acc (t.withStack frames) := by
  apply segmentAfterExpiries path empty frames locality
  intro u store returned k history
  have quiet : NoArmedTimer u.cursor.store := by
    unfold NoArmedTimer at nt ⊢
    rw [store]
    exact nt
  have same := expiry_eq quiet history
  subst k
  rw [Thread.withStore_eq_self rfl]
  exact post u returned

end ProvableZdr.Llama2c.Musl.Stdio.CallReturn
