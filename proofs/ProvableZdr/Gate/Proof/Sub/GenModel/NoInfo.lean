import LinuxUserProofs.Generated.Delivery

/-!
# Failures that are not processor exception records

`ErrOK P x`: every failure of `x` satisfies `P`. The LinuxUser profile's event delivery never fails
with an `Exception_Info` record (`deliver_notInfo`): it fails only by assertion or external failure.
So a handler's branch for such a record is dead after a delivery.
-/

namespace LinuxUserProofs.Generated

open LinuxUser LinuxUser.Machine X86 X86.Runtime X86.Helpers

/-- Every failure of `x` satisfies `P`. -/
def ErrOK {σ ε α : Type} (P : Error ε → Prop) (x : SpecM ε (X86.State σ) α) : Prop :=
  ∀ s e, (x s).1 = .error e → P e

namespace ErrOK
variable {σ ε α β : Type} {P : Error ε → Prop}

theorem bind {x : SpecM ε (X86.State σ) α} {k : α → SpecM ε (X86.State σ) β}
    (hx : ErrOK P x) (hk : ∀ v, ErrOK P (k v)) : ErrOK P (x >>= k) := by
  intro s e h
  rw [run_bind] at h
  rcases hxs : x s with ⟨r, s'⟩
  rw [hxs] at h
  cases r with
  | error e' => cases h; exact hx s _ (by rw [hxs])
  | ok v => exact hk v s' e h

theorem pure' (v : α) : ErrOK P (pure v : SpecM ε (X86.State σ) α) := by
  intro s e h; cases h

theorem get' : ErrOK P (get : SpecM ε (X86.State σ) (X86.State σ)) := by
  intro s e h; cases h

theorem modify' (f : X86.State σ → X86.State σ) :
    ErrOK P (modify f : SpecM ε (X86.State σ) PUnit) := by
  intro s e h; cases h

theorem throw' {e : Error ε} (he : P e) : ErrOK P (throw e : SpecM ε (X86.State σ) α) := by
  intro s e' h; cases h; exact he

theorem ite' {c : Prop} [Decidable c] {x y : SpecM ε (X86.State σ) α} (hx : ErrOK P x)
    (hy : ErrOK P y) : ErrOK P (if c then x else y) := by
  split <;> assumption

end ErrOK

/-- Not a processor exception record. -/
def NotInfo (e : Error X86.Exception) : Prop := ∀ i, e ≠ .raised (.Exception_Info i)

/-- Decompose a computation built from binds, branches, reads and updates whose failures are
assertions or external failures. -/
macro "errok" : tactic => `(tactic| repeat (first
  | exact ErrOK.pure' _ | exact ErrOK.get' | exact ErrOK.modify' _
  | exact ErrOK.throw' (fun _ h => nomatch h)
  | refine ErrOK.bind ?_ fun _ => ?_
  | refine ErrOK.ite' ?_ ?_
  | split
  | (simp only [X86Proofs.assert_eq_ite])))

theorem flagsToSave_notInfo {σ : Type} (ev : Vectored_Event_Type) (v : Int) :
    ErrOK (σ := σ) NotInfo (Flags_To_Save_On_Exception ev v) := by
  unfold Flags_To_Save_On_Exception
  errok

theorem currentMode_notInfo {σ : Type} : ErrOK (σ := σ) NotInfo (Current_Mode (σ := σ)) := by
  unfold Current_Mode CR0.PE RFLAGS.VM
  errok

theorem shouldPush_notInfo {σ : Type} (ev : Vectored_Event_Type) (v : Int) :
    ErrOK (σ := σ) NotInfo (Should_Push_Error_Code ev v) := by
  unfold Should_Push_Error_Code
  repeat (first
    | exact currentMode_notInfo
    | exact ErrOK.pure' _ | exact ErrOK.get' | exact ErrOK.modify' _
    | exact ErrOK.throw' (fun _ h => nomatch h)
    | refine ErrOK.bind ?_ fun _ => ?_
    | refine ErrOK.ite' ?_ ?_
    | split
    | (simp only [X86Proofs.assert_eq_ite]))

theorem deliverBody_notInfo (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32) (ip : BitVec 64)
    (cpl : Int) (k : KernelData) (cr2 : BitVec 64) :
    ErrOK NotInfo (deliverBody ev v err ip cpl k cr2) := by
  unfold deliverBody
  repeat (first
    | exact flagsToSave_notInfo _ _ | exact shouldPush_notInfo _ _
    | exact ErrOK.pure' _ | exact ErrOK.get' | exact ErrOK.modify' _
    | exact ErrOK.throw' (fun _ h => nomatch h)
    | refine ErrOK.bind ?_ fun _ => ?_
    | refine ErrOK.ite' ?_ ?_
    | split)

/-- **The profile's event delivery never fails with an exception record.** -/
theorem deliver_notInfo (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32) (ip : BitVec 64) :
    ErrOK NotInfo (Machine.Platform.deliver ev v err ip) := by
  rw [deliver_eq]
  simp only [X86Proofs.assert_eq_ite]
  refine ErrOK.bind (ErrOK.ite' (ErrOK.pure' _) (ErrOK.throw' (fun _ h => nomatch h))) fun _ => ?_
  exact ErrOK.bind ErrOK.get' fun cpu => deliverBody_notInfo _ _ _ _ _ _ _

end LinuxUserProofs.Generated
