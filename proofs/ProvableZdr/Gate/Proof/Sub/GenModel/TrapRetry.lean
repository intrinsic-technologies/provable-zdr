import ProvableZdr.Gate.Proof.Sub.GenModel.TrapStep
import LinuxUserProofs.Generated.Delivery
import ProvableZdr.Gate.Proof.Sub.GenModel.Apply
import LinuxUserProofs.Process.GeneratedStep

/-!
# `TrapRetryUser` for the LinuxUser profile

The trap frame of the generated step (`TF.X86.Helpers.Step`) holds under the profile's hooks with
the predicate "task `tid` is trapped" (`Trapped`): physical stores leave task phases alone, the
unimplemented-feature binding fails or continues, and event delivery traps the task only from user
mode. A step from a processor in user mode without a pending event, whose task `tid` is in user
execution, therefore ends without a pending event, and in user mode when it traps the task.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace LinuxUserProofs.Generated.Trap

open X86 X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType
open X86.Helpers X86Proofs X86.Runtime LinuxUser LinuxUser.Machine LinuxUserProofs
open LinuxUserProofs.Generated

/-- Task `tid` is trapped. -/
def Trapped (tid : Tid) (k : KernelData) : Prop :=
  ∃ trap, (k.task? tid).map Task.phase = some (.trapped trap)

theorem trapped_write (tid : Tid) (k : KernelData) (addr : BitVec 64) (b : UInt8) :
    Trapped tid (PhysicalMemory.write k addr b) ↔ Trapped tid k := by
  show Trapped tid (Machine.Platform.writeByte k addr.toNat b) ↔ _
  unfold Machine.Platform.writeByte
  split <;> rfl

/-- A physical byte store keeps the trap invariant: it changes no task. -/
theorem writePhysicalByte_trap (tid : Tid) {ε : Type} [MemoryType.Config] (addr : BitVec 64)
    (byte : UInt8) :
    SRel (Trapped tid) Flags.none Flags.none
      (writePhysicalByte (exception := ε) addr byte : M ε KernelData Unit) := by
  intro F a _ inv
  have thr : Inv (Trapped tid) (F.union Flags.none) a := inv.of_user union_user
  unfold writePhysicalByte
  simp only [run_bind]
  rw [show (get : M ε KernelData (X86.State KernelData)) a = (.ok a, a) from rfl]
  simp only
  rcases h1 : smrrBlocked a addr with e | blk
  · exact thr
  · cases blk
    · rcases h2 : PhysicalMemory.read a.external addr with _ | v
      · exact thr
      · exact ⟨⟨inv.1.1, fun ht => inv.1.2 ((trapped_write tid _ _ _).1 ht)⟩,
          fun u ht => inv.2 (union_user u) ((trapped_write tid _ _ _).1 ht)⟩
    · exact thr

/-- The unimplemented-feature binding fails, or continues without a change. -/
theorem unimplemented_trap (tid : Tid) (name : String) (c fuzz : Bool) :
    SRel (Trapped tid) Flags.none (unimplSet c)
      (Unimplemented_Feature.Binding.call (σ := KernelData) name c fuzz) := by
  cases c
  · exact err_rel _ _ (fun _ => rfl)
  · refine const_rel2 (fun a b => ?_)
    dsimp only [Unimplemented_Feature.Binding.call]
    split <;> rfl

set_option Elab.async false
#gmpair_features lazy reader
#gmpair_trap LinuxUserProofs.Generated.TF
#gmpair X86.Helpers.Flags_To_Save_On_Exception
#gmpair X86.Helpers.Should_Push_Error_Code
#gmpair_xframe LinuxUserProofs.Generated.XT
#gmpair X86.Helpers.Flags_To_Save_On_Exception
#gmpair X86.Helpers.Should_Push_Error_Code
#gmpair_frame_off

/-- The delivery body traps the task only from user mode, and keeps no pending event. -/
theorem deliverBody_trap (tid0 : Tid) {ev : Vectored_Event_Type} {v : Int} {err : BitVec 32}
    {ip : BitVec 64} (cpl : Int) (k : KernelData) (c : BitVec 64) (F : Flags) (a : KernelState)
    (inv : Inv (Trapped tid0) F a) (hcplA : a.CPL = cpl) :
    Inv (Trapped tid0) (F.union ⟨false, false, true⟩) (deliverBody ev v err ip cpl k c a).2 := by
  have thr : Inv (Trapped tid0) (F.union ⟨false, false, true⟩) a := inv.of_user union_user
  simp only [deliverBody]
  by_cases h1 : (cpl != 3) = true
  · simp only [h1, ↓reduceIte]; exact thr
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  have hcpl : a.CPL = 3 := by rw [hcplA]; simpa using h1
  by_cases h2 : (ev != .Hardware_Exception && ev != .Software_Exception_INT3_Or_INTO) = true
  · simp only [h2, ↓reduceIte]; exact thr
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  cases hc : k.current with
  | none => exact thr
  | some tid =>
  dsimp only
  cases hf : k.task? tid with
  | none => exact thr
  | some task =>
  dsimp only
  cases hp : task.phase
  case user =>
    dsimp only
    rw [run_bind]
    have hT1 := TF.X86.Helpers.Flags_To_Save_On_Exception (σ := KernelData) ev v (Trapped tid0) F a
      (Flags.none_le F) inv
    have hX1 := XT.X86.Helpers.Flags_To_Save_On_Exception (σ := KernelData) ev v (fun _ => True)
      ⟨false, false, true⟩ a (Flags.none_le _) ⟨trivial, fun _ => ⟨hcpl, inv.1.1⟩⟩
    rcases ea : Flags_To_Save_On_Exception ev v a with ⟨x1, a1⟩
    rw [ea] at hT1 hX1
    cases x1 with
    | error e => exact hT1.of_user (fun u => by simp [Flags.union] at u)
    | ok flags =>
    dsimp only
    rw [run_bind]
    have hT2 := TF.X86.Helpers.Should_Push_Error_Code (σ := KernelData) ev v (Trapped tid0) _ a1
      (Flags.none_le _) hT1
    have hX2 := XT.X86.Helpers.Should_Push_Error_Code (σ := KernelData) ev v (fun _ => True)
      _ a1 (Flags.none_le _) hX1
    rcases eb : Should_Push_Error_Code ev v a1 with ⟨x2, a2⟩
    rw [eb] at hT2 hX2
    cases x2 with
    | error e => exact hT2.of_user (fun u => by simp [Flags.union] at u)
    | ok hasCode =>
    dsimp only
    have c3 : a2.CPL = 3 := (hX2.2 rfl).1
    exact ⟨⟨hT2.1.1, fun _ => c3⟩, fun u => by simp [Flags.union] at u⟩
  all_goals exact thr

/-- **Event delivery keeps the trap invariant**: it traps the task only from user mode. -/
theorem deliver_trap (tid0 : Tid) (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32)
    (ip : BitVec 64) :
    SRel (Trapped tid0) (deliverReq ev v) ⟨false, false, true⟩ (Machine.Platform.deliver ev v err ip) := by
  intro F a _ inv
  rw [deliver_eq, run_bind]
  by_cases hr : (decide (0 ≤ v) && decide (v < 256)) = true
  · have pa : (X86.Runtime.assert (decide (0 ≤ v) && decide (v < 256)) :
        SpecM X86.Exception KernelState Unit) a = (.ok (), a) := by
      simp only [X86Proofs.assert_eq_ite, hr, ↓reduceIte]; rfl
    rw [pa]
    dsimp only
    rw [run_bind]
    exact deliverBody_trap tid0 a.CPL a.external a.CR2 F a inv rfl
  · have pa : ((X86.Runtime.assert (decide (0 ≤ v) && decide (v < 256)) :
        SpecM X86.Exception KernelState Unit) a).2 = a := by
      simp only [X86Proofs.assert_eq_ite, hr, ↓reduceIte, Bool.false_eq_true]; rfl
    rcases ha : (X86.Runtime.assert (decide (0 ≤ v) && decide (v < 256)) :
        SpecM X86.Exception KernelState Unit) a with ⟨r0, a0⟩
    rw [ha] at pa
    simp only at pa
    subst pa
    cases r0 with
    | error e => exact inv.of_user union_user
    | ok u => exact absurd ha (by simp only [X86Proofs.assert_eq_ite, hr, ↓reduceIte, Bool.false_eq_true]; intro h; cases h)

section Profile
open LinuxUserProofs.EngineProjection

#gmpair_trap LinuxUserProofs.Generated.TF

/-- The trap frame of the generated step under the profile's hooks. -/
theorem profile_step_trap (tid : Tid) (tsc : BitVec 64) (present : Bool) :
    PRel (Trapped tid) ⟨false, false, true⟩ ⟨false, false, true⟩
      (profileSource Machine.Profile.platform tsc present) := by
  have hwr : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64) (byte : UInt8),
      SRel (Trapped tid) Flags.none Flags.none
        (writePhysicalByte (exception := ε) addr byte : SpecM ε (X86.State KernelData) Unit) :=
    fun addr byte => writePhysicalByte_trap tid addr byte
  gmpair_apply TF.X86.Helpers.Step
  case h_X86_Helpers_Handle_Vectored_Event_Semantics_call => exact deliver_trap tid
  case h_X86_Helpers_Unimplemented_Feature_Binding_call => exact unimplemented_trap tid
  all_goals gmpair_hook

#gmpair_frame_off

/-- A step classified as a trap of `tid` left `tid` trapped. -/
theorem trapped_of_classify {tid : Tid} {s : KernelState} {trap : Trap}
    (h : Attempt.classify tid s = .trap trap s) : Trapped tid s.external := by
  unfold Attempt.classify at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i task ht
      cases hp : task.phase <;> simp only [hp] at h
      case trapped t => exact ⟨t, by rw [ht]; simp [hp]⟩
      all_goals (repeat' split at h) <;> cases h

/-- **`TrapRetryUser`** for the LinuxUser profile: a step from user mode without a pending event,
whose task `tid` is in user execution, that traps `tid` leaves the processor in user mode without a
pending event. -/
theorem trapRetryUser (tid : Tid) (tsc : BitVec 64) (present : Bool) :
    TrapRetryUser Machine.Profile.platform tid tsc present := by
  intro before after bits trap _hcur hphase hcpl hev _hrefusal hstep hclass _hrepaired
  rw [model_step_eq] at hstep
  have inv0 : Inv (Trapped tid) ⟨false, false, true⟩ (attemptState before bits) :=
    ⟨⟨hev, fun _ => hcpl⟩, fun _ ⟨t, h⟩ => by rw [hphase] at h; cases h⟩
  have hp := profile_step_trap tid tsc present ⟨false, false, true⟩ (attemptState before bits)
    (Flags.le_refl _) inv0
  change Option.map _ (profileSource Machine.Profile.platform tsc present (attemptState before bits)) = _
    at hstep
  rcases hx : profileSource Machine.Profile.platform tsc present (attemptState before bits) with
    _ | ⟨r, u⟩
  · rw [hx] at hstep; cases hstep
  · rw [hx] at hstep hp
    rcases r with e | ⟨⟩
    · cases e <;> cases hstep
    · cases hstep
      exact ⟨hp.1.2 (trapped_of_classify hclass), hp.1.1⟩

end Profile

end LinuxUserProofs.Generated.Trap
