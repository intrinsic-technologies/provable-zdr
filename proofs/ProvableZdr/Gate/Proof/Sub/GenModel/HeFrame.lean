import ProvableZdr.Gate.Proof.Sub.GenModel.NoInfo
import ProvableZdr.Gate.Proof.Sub.GenModel.HeSplit
import LinuxUserProofs.Generated.FrameRules
import X86Proofs.Core.Run

/-!
# Exception handling never re-enters its handler from a quiet processor

From a processor without a pending concurrent exception (`Concurrent_Exception.valid = false`),
`heBody` is its tail (`heBody_of_not_valid`), whose failures are delivery failures; when delivery
never fails with an exception record, neither does `heBody` (`heBody_notInfo`), so the handler of
`Handle_Exception`'s `try` (which sets `valid`) is reached with other errors only.
`ptryCatch_rel_restrict` is the frame rule for such a `try`, and `ce_valid_of_ctl` reads `valid`
off the frame's controls.
-/

set_option autoImplicit false

namespace LinuxUserProofs.Generated
open X86 X86.Runtime X86.Helpers

/-- Every failure of the partial computation `x` satisfies `P`. -/
def PErrOK {σ ε α : Type} (P : Error ε → Prop) (x : PartialSpecM ε (X86.State σ) α) : Prop :=
  ∀ s e s', x s = some (.error e, s') → P e

namespace PErrOK
variable {σ ε α β : Type} {P : Error ε → Prop}

theorem bind {x : PartialSpecM ε (X86.State σ) α} {k : α → PartialSpecM ε (X86.State σ) β}
    (hx : PErrOK P x) (hk : ∀ v, PErrOK P (k v)) : PErrOK P (x >>= k) := by
  intro s e s' h
  rw [prun_bind] at h
  rcases hxs : x s with _ | ⟨r, s1⟩
  · rw [hxs] at h; cases h
  · rw [hxs] at h
    cases r with
    | error e' =>
      simp only [Option.bind, Option.some.injEq, Prod.mk.injEq, Except.error.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hx s e' s1 hxs
    | ok v => exact hk v s1 e s' h

theorem liftTotal' {x : SpecM ε (X86.State σ) α} (hx : ErrOK P x) :
    PErrOK P (Runtime.liftTotal x) := by
  intro s e s' h
  have : (Runtime.liftTotal x : PartialSpecM ε (X86.State σ) α) s = some (x s) := rfl
  rw [this] at h
  have h' := Option.some.inj h
  exact hx s e (by rw [h'])

theorem pure' (v : α) : PErrOK P (pure v : PartialSpecM ε (X86.State σ) α) := by
  intro s e s' h; cases h

theorem get' : PErrOK P (get : PartialSpecM ε (X86.State σ) (X86.State σ)) := by
  intro s e s' h; cases h

theorem ite' {c : Prop} [Decidable c] {x y : PartialSpecM ε (X86.State σ) α} (hx : PErrOK P x)
    (hy : PErrOK P y) : PErrOK P (if c then x else y) := by
  split <;> assumption

end PErrOK
end LinuxUserProofs.Generated

namespace LinuxUserProofs.Generated.HeSplit
open X86 X86.Runtime X86.Helpers LinuxUserProofs.Generated

variable {σ : Type} [X86.Helpers.Handle_Vectored_Event.Semantics σ]

/-- `heBody` after its concurrent-exception check. -/
def heTail (vector : Int) (error_code : Bits 32) : Runtime.PartialSpecM Exception (State σ) Unit := do
  if (vector == DF_Exception) then
    Runtime.liftTotal (Double_Fault_Contributory_Exception.assign (← get).Concurrent_Exception.vector)
  else
    if (vector == DB_Exception) then
      Runtime.liftTotal (DR7.setGD 0b0)
      Runtime.liftTotal (IA32_DEBUGCTL.setLBR 0b0)
      Runtime.liftTotal (IA32_DEBUGCTL.setBTF 0b0)
  Runtime.liftTotal (Handle_Vectored_Event.interpreted Vectored_Event_Type.Hardware_Exception vector error_code (← get).RIP)

theorem heBody_of_not_valid (vector : Int) (error_code : Bits 32) (a : State σ)
    (hv : a.Concurrent_Exception.valid = false) :
    (heBody vector error_code).run a = (heTail vector error_code).run a := by
  unfold heBody
  rw [X86Proofs.partialSpecM_get_bind_run]
  simp only [hv, Bool.false_eq_true, ite_false]
  rfl

theorem heTail_notInfo (vector : Int) (error_code : Bits 32)
    (hdel : ∀ ev v err ip,
      ErrOK NotInfo (Handle_Vectored_Event.interpreted (σ := σ) ev v err ip)) :
    PErrOK NotInfo (heTail (σ := σ) vector error_code) := by
  unfold heTail
  simp only [Double_Fault_Contributory_Exception.assign, DR7.setGD, IA32_DEBUGCTL.setLBR,
    IA32_DEBUGCTL.setBTF]
  repeat (first
    | exact PErrOK.pure' _ | exact PErrOK.get'
    | exact PErrOK.liftTotal' (hdel _ _ _ _)
    | exact PErrOK.liftTotal' (ErrOK.modify' _)
    | refine PErrOK.bind ?_ fun _ => ?_
    | refine PErrOK.ite' ?_ ?_)

theorem heBody_notInfo (vector : Int) (error_code : Bits 32)
    (hdel : ∀ ev v err ip,
      ErrOK NotInfo (Handle_Vectored_Event.interpreted (σ := σ) ev v err ip))
    (a : State σ) (hv : a.Concurrent_Exception.valid = false) (e : Runtime.Error Exception)
    (a' : State σ) (h : heBody vector error_code a = some (.error e, a')) : NotInfo e :=
  heTail_notInfo vector error_code hdel a e a' (by
    have e1 : heBody (σ := σ) vector error_code a = heTail vector error_code a :=
      heBody_of_not_valid vector error_code a hv
    rw [← e1]; exact h)

end LinuxUserProofs.Generated.HeSplit

namespace LinuxUserProofs.Generated.HeSplit
open X86 X86.Runtime X86.Helpers

variable {σ : Type}
variable
  [X86.Get_CPUID_Value.Binding σ]
  [X86.Helpers.Handle_Vectored_Event.Semantics σ]
  [X86.Accelerate (X86.Helpers.Is_64Bit_Code_Segment.source (σ := σ))]

/-- `Handle_Exception` as its three parts: `hePre`, the `try`, `heEnd`. -/
theorem he_eq3 (vector : Int) (linear_address : Bits 64) (error_code : Bits 32) :
    (Handle_Exception vector linear_address error_code : Runtime.PartialSpecM Exception (State σ) Unit) =
      (hePre vector linear_address >>= fun _ =>
        tryCatch (heBody vector error_code) (heHandler vector) >>= fun _ => heEnd) := by
  rw [he_eq]
  simp only [hePre, heEnd, bind_assoc (m := ExceptT (Error Exception) (StateT (State σ) Option))]
  refine congrArg (fun k => (assert (inRange vector 0 255) :
    Runtime.PartialSpecM Exception (State σ) Unit) >>= k) (funext fun _ => ?_)
  split
  · simp only [bind_assoc (m := ExceptT (Error Exception) (StateT (State σ) Option))]
  · simp only [pure_bind (m := ExceptT (Error Exception) (StateT (State σ) Option))]

end LinuxUserProofs.Generated.HeSplit

namespace LinuxUserProofs.Generated.Frame
open X86 X86.Runtime LinuxUserProofs.Generated LinuxUser.Machine
variable {σ ε α β : Type} {E : Param}

/-- `tryCatch` whose handler only sees errors with property `P` (from states with the frame's
controls): the handler's frame is needed for those errors only. -/
theorem ptryCatch_rel_restrict {r1 r2 t1 t2 : Flags} {x : PM ε σ α}
    {h : Error ε → PM ε σ α} (P : Error ε → Prop) (hx : PRel E r1 t1 x)
    (hP : ∀ (a : X86.State σ) e a', ctl E a = E.c → x a = some (.error e, a') → P e)
    (hh : ∀ e, P e → PRel E r2 t2 (h e)) (h1 : Flags.leb r2 r1.err = true) :
    PRel E r1 (t1.tryJoin t2) (tryCatch x h) := by
  intro F a le inv
  have out := hx F a le inv
  rw [prun_try]
  rcases ha : x a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  have lerr : Flags.le r1.err F.err :=
    ⟨fun h => le.1 h, fun h => le.2.1 h, fun h => (nomatch h)⟩
  cases ra with
  | ok v => exact Inv.mono out (Flags.union_mono (Flags.le_refl F) (Flags.tryJoin_left t1 t2))
  | error e =>
    simp only [Option.bind]
    exact (hh e (hP a e a' inv.1 ha) F.err a' (Flags.le_trans (Flags.le_of_leb h1) lerr) out).mono
      (Flags.tryJoin_right F t1 t2) ⟨id, id, id⟩

/-- Under `P1`-style parameters (`withCE`), the frame's controls fix `Concurrent_Exception.valid`. -/
theorem ce_valid_of_ctl {E : Param} (hw : E.withCE = true) {a : X86.State σ} (h : ctl E a = E.c) :
    a.Concurrent_Exception.valid = E.c.Concurrent_Exception.valid := by
  rw [← h]; unfold ctl; rw [hw]; rfl

end LinuxUserProofs.Generated.Frame
