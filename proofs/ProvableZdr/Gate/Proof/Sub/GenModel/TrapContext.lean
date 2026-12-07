import ProvableZdr.Gate.Proof.Sub.GenModel.CtxHe
import ProvableZdr.Gate.Proof.Sub.GenModel.TrapRetry
import ProvableZdr.Gate.Proof.Sub.GenModel.ControlFrame
import ProvableZdr.Gate.Proof.Sub.GenModel.TrapCore

/-!
# A step that traps its task on a page fault leaves a clean thread context

For `TrapContextReady`. From a processor ready to step, in user mode, with the profile's controls,
whose current task is in user execution, a generated step that ends with the task trapped on a page
fault leaves a clean thread context (`Ctx.Clean`: a flat 64-bit code segment, TF clear, no
interrupt shadow, no debug-trap latch).

The step is the `try` of `Fetch_And_Execute` and `stepAfter`, with `stepHandler`, then the trace
(`step_run_ready`). By the outcome of the `try` body:
* a raised page fault: the body raises it in user mode with a clean context
  (`CP1.X86.Helpers.Fetch_And_Execute`), and the handler (`Handle_Exception`, `shTail`) and the trace
  keep user mode and the context (`ctx_handleException`, `CP1` frames);
* any other outcome: no part delivers a page fault, so the task is not trapped on one (`TT` trap
  frames with `Trapped14`, and `tt_handleException_npf` for exception handling at another vector).

The profile's hooks: physical byte accesses change only the kernel data, the unimplemented-feature
binding fails or continues, and event delivery traps the task on a page fault only when it
delivers one (`deliver_trap14`) and keeps user mode with a clean context (`deliver_ctx`).
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace LinuxUserProofs.Generated.Trap

open X86 X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType
open X86.Helpers X86Proofs X86.Runtime LinuxUser LinuxUser.Machine LinuxUserProofs
open LinuxUserProofs.Generated

/-- Task `tid` is trapped on a page fault. -/
def Trapped14 (tid : Tid) (k : KernelData) : Prop :=
  ∃ trap, (k.task? tid).map Task.phase = some (.trapped trap) ∧ trap.is PF_Exception = true

theorem trapped14_write (tid : Tid) (k : KernelData) (addr : BitVec 64) (b : UInt8) :
    Trapped14 tid (PhysicalMemory.write k addr b) ↔ Trapped14 tid k := by
  show Trapped14 tid (Machine.Platform.writeByte k addr.toNat b) ↔ _
  unfold Machine.Platform.writeByte
  split <;> rfl

/-- A physical byte store keeps the trap invariant: it changes no task. -/
theorem writePhysicalByte_trap14 (tid : Tid) {ε : Type} [MemoryType.Config] (addr : BitVec 64)
    (byte : UInt8) :
    SRel (Trapped14 tid) Flags.none Flags.none
      (writePhysicalByte (exception := ε) addr byte : M ε KernelData Unit) := by
  intro F a _ inv
  have thr : Inv (Trapped14 tid) (F.union Flags.none) a := inv.of_user union_user
  unfold writePhysicalByte
  simp only [run_bind]
  rw [show (get : M ε KernelData (X86.State KernelData)) a = (.ok a, a) from rfl]
  simp only
  rcases h1 : smrrBlocked a addr with e | blk
  · exact thr
  · cases blk
    · rcases h2 : PhysicalMemory.read a.external addr with _ | v
      · exact thr
      · exact ⟨⟨inv.1.1, fun ht => inv.1.2 ((trapped14_write tid _ _ _).1 ht)⟩,
          fun u ht => inv.2 (union_user u) ((trapped14_write tid _ _ _).1 ht)⟩
    · exact thr

/-- The unimplemented-feature binding fails, or continues without a change. -/
theorem unimplemented_trap14 (tid : Tid) (name : String) (c fuzz : Bool) :
    SRel (Trapped14 tid) Flags.none (unimplSet c)
      (Unimplemented_Feature.Binding.call (σ := KernelData) name c fuzz) := by
  cases c
  · exact err_rel _ _ (fun _ => rfl)
  · refine const_rel2 (fun a b => ?_)
    dsimp only [Unimplemented_Feature.Binding.call]
    split <;> rfl

/-- The trap a delivery records is a page fault only for vector 14. -/
theorem trap_is_pf {v : Int} (hv0 : 0 ≤ v) (hv : ¬ v = PF_Exception) :
    (v.toNat == PF_Exception.toNat) = false := by
  have h14 : PF_Exception = (14 : Int) := rfl
  rw [h14] at hv ⊢
  simp only [beq_eq_false_iff_ne, ne_eq]
  omega

/-- A task update traps a task on a page fault only by trapping it, or by leaving it trapped. -/
theorem trapped14_setTask {k : KernelData} {tid tid0 : Tid} {t : Task}
    (h : Trapped14 tid0 (k.setTask tid t)) :
    (tid = tid0 ∧ ∃ trap, t.phase = .trapped trap ∧ trap.is PF_Exception = true) ∨
      Trapped14 tid0 k := by
  obtain ⟨trap, hph, his⟩ := h
  rw [task?_setTask] at hph
  by_cases ht : tid = tid0
  · simp only [ht, ↓reduceIte, Option.map_some, Option.some.injEq] at hph
    exact .inl ⟨ht, trap, hph, his⟩
  · simp only [ht, ↓reduceIte] at hph
    exact .inr ⟨trap, hph, his⟩

/-- The delivery body traps the task on a page fault only from user mode and only when it
delivers one, and keeps no pending event. -/
theorem deliverBody_trap14 (tid0 : Tid) {ev : Vectored_Event_Type} {v : Int} {err : BitVec 32}
    {ip : BitVec 64} (k : KernelData) (c : BitVec 64) (F : Flags) (a : KernelState)
    (inv : Inv (Trapped14 tid0) F a) (hv0 : 0 ≤ v) :
    Inv (Trapped14 tid0) (F.union (Ctx.trapDeliverT ev v))
      (deliverBody ev v err ip a.CPL k c a).2 := by
  have thr : Inv (Trapped14 tid0) (F.union (Ctx.trapDeliverT ev v)) a := inv.of_user union_user
  simp only [deliverBody]
  by_cases h1 : (a.CPL != 3) = true
  · simp only [h1, ↓reduceIte]; exact thr
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  have hcpl : a.CPL = 3 := by simpa using h1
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
    have hT1 := TF.X86.Helpers.Flags_To_Save_On_Exception (σ := KernelData) ev v (Trapped14 tid0) F a
      (Flags.none_le F) inv
    have hX1 := XT.X86.Helpers.Flags_To_Save_On_Exception (σ := KernelData) ev v (fun _ => True)
      ⟨false, false, true⟩ a (Flags.none_le _) ⟨trivial, fun _ => ⟨hcpl, inv.1.1⟩⟩
    rcases ea : Flags_To_Save_On_Exception ev v a with ⟨x1, a1⟩
    rw [ea] at hT1 hX1
    cases x1 with
    | error e => exact hT1.of_user (fun u => by simpa [Flags.union] using union_user u)
    | ok flags =>
    dsimp only
    rw [run_bind]
    have hT2 := TF.X86.Helpers.Should_Push_Error_Code (σ := KernelData) ev v (Trapped14 tid0) _ a1
      (Flags.none_le _) hT1
    have hX2 := XT.X86.Helpers.Should_Push_Error_Code (σ := KernelData) ev v (fun _ => True)
      _ a1 (Flags.none_le _) hX1
    rcases eb : Should_Push_Error_Code ev v a1 with ⟨x2, a2⟩
    rw [eb] at hT2 hX2
    cases x2 with
    | error e => exact hT2.of_user (fun u => by simpa [Flags.union] using union_user u)
    | ok hasCode =>
    dsimp only
    have c3 : a2.CPL = 3 := (hX2.2 rfl).1
    refine ⟨⟨hT2.1.1, fun _ => c3⟩, fun u ht => ?_⟩
    -- the trap is a page fault only when the delivery may deliver one, which the flags record
    have hev : ev = .Hardware_Exception ∨ ev = .Software_Exception_INT3_Or_INTO := by
      cases ev <;> simp_all
    have hnpf : ¬ v = PF_Exception := by
      intro hv
      have : (Ctx.trapDeliverT ev v).user = true := by
        rcases hev with rfl | rfl <;> simp [Ctx.trapDeliverT, deliverReq, hv]
      simp [Flags.union, this] at u
    rcases trapped14_setTask (k := a2.external) (tid := tid) ht with ⟨_, trap, hph, his⟩ | old
    · simp only [Task.Phase.trapped.injEq] at hph
      subst hph
      simp only [Trap.is] at his
      rw [trap_is_pf hv0 hnpf] at his
      exact Bool.noConfusion his
    · exact hT2.2 (by simpa [Flags.union] using union_user u) old
  all_goals exact thr

/-- **Event delivery keeps the trap invariant of page-fault traps**: it traps the task on a page
fault only from user mode, and only where it may deliver one. -/
theorem deliver_trap14 (tid0 : Tid) (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32)
    (ip : BitVec 64) :
    SRel (Trapped14 tid0) (deliverReq ev v) (Ctx.trapDeliverT ev v)
      (Machine.Platform.deliver ev v err ip) := by
  intro F a _ inv
  rw [deliver_eq, run_bind]
  by_cases hr : (decide (0 ≤ v) && decide (v < 256)) = true
  · have pa : (X86.Runtime.assert (decide (0 ≤ v) && decide (v < 256)) :
        SpecM X86.Exception KernelState Unit) a = (.ok (), a) := by
      simp only [X86Proofs.assert_eq_ite, hr, ↓reduceIte]; rfl
    rw [pa]
    dsimp only
    rw [run_bind]
    have hv0 : 0 ≤ v := by simp at hr; exact hr.1
    exact deliverBody_trap14 tid0 a.external a.CR2 F a inv hv0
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

end LinuxUserProofs.Generated.Trap

namespace LinuxUserProofs.Generated.Ctx

open X86 X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType
open X86.Helpers X86Proofs X86.Runtime LinuxUser LinuxUser.Machine LinuxUserProofs
open LinuxUserProofs.Generated
open LinuxUserProofs.Generated.Frame (P1 ctl)

theorem readPhysicalByte_ctx {σ ε : Type} [MemoryType.Config] [PhysicalMemory σ] (E : Frame.Param)
    (addr : BitVec 64) :
    SRel E Flags.none Flags.none (readPhysicalByte (exception := ε) addr : M ε σ UInt8) := by
  intro F a _ inv
  unfold readPhysicalByte
  simp only [run_bind]
  rw [show (get : M ε σ (X86.State σ)) a = (.ok a, a) from rfl]
  simp only
  rcases h1 : smrrBlocked a addr with e | blk
  · exact ⟨inv.mono (okE_none _ F), raised_nr (widen_nr e (isRaised_empty e)) a⟩
  · cases blk
    · rcases h2 : PhysicalMemory.read a.external addr with _ | v
      · exact ⟨inv.mono (okE_none _ F), raised_nr rfl a⟩
      · exact ⟨inv.mono (okE_none _ F), raised_ok _ _⟩
    · exact ⟨inv.mono (okE_none _ F), raised_ok _ _⟩

theorem writePhysicalByte_ctx {σ ε : Type} [MemoryType.Config] [PhysicalMemory σ] (E : Frame.Param)
    (addr : BitVec 64) (byte : UInt8) :
    SRel E Flags.none Flags.none (writePhysicalByte (exception := ε) addr byte : M ε σ Unit) := by
  intro F a _ inv
  unfold writePhysicalByte
  simp only [run_bind]
  rw [show (get : M ε σ (X86.State σ)) a = (.ok a, a) from rfl]
  simp only
  rcases h1 : smrrBlocked a addr with e | blk
  · exact ⟨inv.mono (okE_none _ F), raised_nr (widen_nr e (isRaised_empty e)) a⟩
  · cases blk
    · rcases h2 : PhysicalMemory.read a.external addr with _ | v
      · exact ⟨inv.mono (okE_none _ F), raised_nr rfl a⟩
      · have i' : Inv E F { a with external := PhysicalMemory.write a.external addr byte } :=
          ⟨(Frame.ctl_external E a _).trans inv.1, inv.2⟩
        exact ⟨i'.mono (okE_none (.ok () : Except (Error ε) Unit) F), raised_ok _ _⟩
    · exact ⟨inv.mono (okE_none _ F), raised_ok _ _⟩

/-- The unimplemented-feature binding fails without a raise, or continues without a change. -/
theorem unimplemented_ctx (name : String) (c fuzz : Bool) :
    SRel P1 Flags.none (unimplSet c)
      (Unimplemented_Feature.Binding.call (σ := KernelData) name c fuzz) := by
  cases c
  · exact err_rel_nr _ _ rfl (fun _ => rfl)
  · refine const_rel2_nr (fun a b => ?_) (fun a => ?_)
    · dsimp only [Unimplemented_Feature.Binding.call]
      split <;> rfl
    · dsimp only [Unimplemented_Feature.Binding.call]
      split <;> rfl

/-- The flags saved on an exception: the processor's, or with RF set; nothing changes. -/
theorem flagsToSave_cases {σ : Type} (ev : Vectored_Event_Type) (v : Int) (a : X86.State σ) :
    (Flags_To_Save_On_Exception ev v : M X86.Exception σ (Bits 64)) a = (.ok a.RFLAGS, a) ∨
    (Flags_To_Save_On_Exception ev v : M X86.Exception σ (Bits 64)) a = (.ok (a.RFLAGS ||| 65536), a) ∨
    ∃ e, (Flags_To_Save_On_Exception ev v : M X86.Exception σ (Bits 64)) a = (.error e, a) := by
  unfold Flags_To_Save_On_Exception
  have hg : (get : M X86.Exception σ (State σ)) a = (.ok a, a) := rfl
  by_cases hr : inRange v 0 255 = true
  · have pa : (X86.Runtime.assert (inRange v 0 255) : M X86.Exception σ Unit) a = (.ok (), a) := by
      simp only [X86Proofs.assert_eq_ite, hr, ↓reduceIte]; rfl
    rw [run_bind, pa]
    simp only
    cases ev <;> dsimp only
    all_goals (repeat (first
      | (left; rfl) | (right; left; rfl) | (right; right; exact ⟨_, rfl⟩)
      | (rw [run_bind, hg]; simp only)
      | split
      | (generalize a.Execution_Debug_Cause = dc; cases dc <;> dsimp only)))
  · have pa : (X86.Runtime.assert (inRange v 0 255) : M X86.Exception σ Unit) a =
        (.error .assertionFailed, a) := by
      simp only [X86Proofs.assert_eq_ite, hr]; rfl
    rw [run_bind, pa]
    right; right; exact ⟨_, rfl⟩

/-- Setting RF keeps TF clear. -/
theorem tf_or_rf {x : BitVec 64} (t : Prelude.RFLAGS.TrapFlagClear x) :
    Prelude.RFLAGS.TrapFlagClear (x ||| (65536 : BitVec 64)) := by
  refine ⟨?_⟩
  have e : (x ||| (65536 : BitVec 64)).extractLsb' 8 1 = x.extractLsb' 8 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain rfl : i = 0 := by omega
    simp only [BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
    change (x ||| BitVec.twoPow 64 16).getLsbD (8 + 0) = x.getLsbD (8 + 0)
    simp [BitVec.getLsbD_or, BitVec.getLsbD_twoPow]
  change (x ||| (65536 : BitVec 64)).extractLsb' 8 1 = 0
  rw [e]
  exact t.tf

/-- The delivery body keeps user mode and a clean context: a trap writes `RIP`, the saved flags
(TF as before), `Branch_Taken` and the kernel data. -/
theorem deliverBody_user {ev : Vectored_Event_Type} {v : Int} {err : BitVec 32} {ip : BitVec 64}
    (k : KernelData) (c : BitVec 64) (a : KernelState) (u : User a) (hctl : ctl P1 a = P1.c) :
    User (deliverBody ev v err ip a.CPL k c a).2 := by
  simp only [deliverBody]
  by_cases h1 : (a.CPL != 3) = true
  · simp only [h1, ↓reduceIte]; exact u
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : (ev != .Hardware_Exception && ev != .Software_Exception_INT3_Or_INTO) = true
  · simp only [h2, ↓reduceIte]; exact u
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  cases hc : k.current with
  | none => exact u
  | some tid =>
  dsimp only
  cases hf : k.task? tid with
  | none => exact u
  | some task =>
  dsimp only
  cases hp : task.phase
  case user =>
    dsimp only
    rw [run_bind]
    rcases ea : Flags_To_Save_On_Exception ev v a with ⟨x1, a1⟩
    have key : a1 = a ∧ ∀ f, x1 = .ok f → Prelude.RFLAGS.TrapFlagClear f := by
      rcases flagsToSave_cases ev v a with h | h | ⟨e, h⟩ <;> rw [ea] at h <;> cases h
      · exact ⟨rfl, fun f hf => by cases hf; exact u.2.2.tf⟩
      · exact ⟨rfl, fun f hf => by cases hf; exact tf_or_rf u.2.2.tf⟩
      · exact ⟨rfl, fun f hf => by cases hf⟩
    obtain ⟨rfl, htf⟩ := key
    cases x1 with
    | error e => exact u
    | ok flags =>
    dsimp only
    rw [run_bind]
    have hX2 := LinuxUserProofs.Generated.CP1.X86.Helpers.Should_Push_Error_Code (σ := KernelData) ev v
      ⟨false, false, true⟩ a1 (Flags.none_le _) ⟨hctl, fun _ => u⟩
    rcases eb : Should_Push_Error_Code ev v a1 with ⟨x2, a2⟩
    rw [eb] at hX2
    have u2 : User a2 := hX2.1.2 (by cases x2 <;> rfl)
    cases x2 with
    | error e => exact u2
    | ok hasCode =>
    exact User.of_parts u2 id id id (fun _ => htf flags rfl) id id id id id id
  all_goals exact u

/-- Event delivery keeps user mode and a clean context. -/
theorem deliver_user (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32) (ip : BitVec 64)
    (a : KernelState) (u : User a) (hctl : ctl P1 a = P1.c) :
    User (Machine.Platform.deliver ev v err ip a).2 := by
  rw [deliver_eq, run_bind]
  by_cases hr : (decide (0 ≤ v) && decide (v < 256)) = true
  · have pa : (X86.Runtime.assert (decide (0 ≤ v) && decide (v < 256)) :
        SpecM X86.Exception KernelState Unit) a = (.ok (), a) := by
      simp only [X86Proofs.assert_eq_ite, hr, ↓reduceIte]; rfl
    rw [pa]
    dsimp only
    rw [run_bind]
    exact deliverBody_user a.external a.CR2 a u hctl
  · have pa : (X86.Runtime.assert (decide (0 ≤ v) && decide (v < 256)) :
        SpecM X86.Exception KernelState Unit) a = (.error .assertionFailed, a) := by
      simp only [X86Proofs.assert_eq_ite, hr, ↓reduceIte, Bool.false_eq_true]; rfl
    rw [pa]
    exact u

/-- **Event delivery keeps the context frame**: from user mode it keeps the profile's controls,
user mode and a clean context. -/
theorem deliver_ctx (ev : Vectored_Event_Type) (v : Int) (err : BitVec 32) (ip : BitVec 64) :
    SRel P1 ⟨false, false, true⟩ Flags.none (Machine.Platform.deliver ev v err ip) := by
  intro F a le inv
  have u : User a := inv.2 (le.2.2 rfl)
  have hc := Frame.deliver_frame0 ev v err ip Flags.none a (Flags.le_refl _)
    ⟨inv.1, fun h => absurd h (by decide)⟩
  have u' := deliver_user ev v err ip a u inv.1
  exact ⟨⟨hc.1, fun _ => u'⟩, raised_user u'⟩

end LinuxUserProofs.Generated.Ctx

namespace LinuxUserProofs.Generated.Ctx

open X86 X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType
open X86.Helpers X86Proofs X86.Runtime LinuxUser LinuxUser.Machine LinuxUserProofs
open LinuxUserProofs.Generated LinuxUserProofs.Generated.HeSplit LinuxUserProofs.Generated.StepSplit
open LinuxUserProofs.Generated.Frame (P1 ctl)
open LinuxUserProofs.EngineProjection

/-- A `try` whose body fails only with errors that are not exception records, from states with the
frame's controls, and whose handler ends quietly or passes such an error on. -/
theorem ptryCatch_notInfo {σ : Type} {r1 t1 : Flags} {x : PM X86.Exception σ Unit}
    {h : Error X86.Exception → PM X86.Exception σ Unit} (hx : PRel P1 r1 t1 x)
    (hP : ∀ (a : X86.State σ) e a', ctl P1 a = P1.c → x a = some (.error e, a') → NotInfo e)
    (hh : ∀ e, NotInfo e → ∀ a, h e a = some (.ok (), a) ∨ h e a = some (.error e, a)) :
    PRel P1 r1 t1 (tryCatch x h) := by
  intro F a le inv
  have out := hx F a le inv
  rw [prun_try]
  rcases ha : x a with _ | ⟨ra, a'⟩
  · trivial
  rw [ha] at out
  cases ra with
  | ok v => exact out
  | error e =>
    simp only [Option.bind]
    rcases hh e (hP a e a' inv.1 ha) a' with h1 | h1 <;> rw [h1]
    · exact ⟨⟨out.1.1, fun hu => out.1.2 (by simpa [okF, Flags.union, errF] using hu)⟩, raised_ok _ _⟩
    · exact out

/-- The handler of `Handle_Exception`'s `try`, at an error that is not an exception record: it ends
quietly or passes the error on. -/
theorem heHandler_quiet {σ : Type} [X86.Get_CPUID_Value.Binding σ]
    [X86.Helpers.Handle_Vectored_Event.Semantics σ]
    [X86.Accelerate (X86.Helpers.Is_64Bit_Code_Segment.source (σ := σ))]
    (v : Int) (e : Error X86.Exception) (he : NotInfo e) (a : X86.State σ) :
    heHandler (σ := σ) v e a = some (.ok (), a) ∨ heHandler (σ := σ) v e a = some (.error e, a) := by
  unfold heHandler
  split
  · exact absurd rfl (he _)
  · exact .inl rfl
  · exact .inr rfl

section
variable {σ : Type}
variable
  [X86.Get_CPUID_Value.Binding σ]
  [X86.Helpers.Handle_Vectored_Event.Semantics σ]
  [X86.Accelerate (X86.Helpers.Is_64Bit_Code_Segment.source (σ := σ))]

/-- **Exception handling keeps user mode and a clean context**, given `CPUID` keeps the frame, and
delivery keeps it from user mode and never fails with an exception record. -/
theorem ctx_handleException (v : Int) (la : Bits 64) (ec : Bits 32)
    (hcpuid : ∀ eax ecx : Bits 32,
      SRel P1 Flags.none Flags.none (X86.Get_CPUID_Value.Binding.call (σ := σ) eax ecx))
    (hdel : ∀ (ev : Vectored_Event_Type) (v : Int) (err : Bits 32) (ip : Bits 64),
      SRel P1 ⟨false, false, true⟩ Flags.none
        (Handle_Vectored_Event.Semantics.call (σ := σ) ev v err ip))
    (hinfo : ∀ (ev : Vectored_Event_Type) (v : Int) (err : Bits 32) (ip : Bits 64),
      ErrOK NotInfo (Handle_Vectored_Event.interpreted (σ := σ) ev v err ip)) :
    PRel P1 ⟨false, false, true⟩ (Flags.none.seq (Flags.none.seq Flags.none))
      (Handle_Exception (σ := σ) v la ec) := by
  rw [he_eq3]
  have hbody : PRel P1 ⟨false, false, true⟩ Flags.none (heBody (σ := σ) v ec) := by
    intro F a le inv
    have e1 : heBody (σ := σ) v ec a = heTail v ec a :=
      heBody_of_not_valid v ec a (by rw [Frame.ce_valid_of_ctl rfl inv.1, Frame.p1_ce_valid])
    rw [e1]
    exact LinuxUserProofs.Generated.CP1.LinuxUserProofs.Generated.HeSplit.heTail v ec hdel F a le inv
  refine pbind_rel (r2 := ⟨false, false, true⟩)
    (LinuxUserProofs.Generated.CP1.LinuxUserProofs.Generated.HeSplit.hePre v la hcpuid)
    (fun _ => pbind_rel (r := ⟨false, false, true⟩) (r2 := Flags.none)
      (ptryCatch_notInfo hbody ?_ (fun e he a => heHandler_quiet v e he a))
      (fun _ => LinuxUserProofs.Generated.CP1.LinuxUserProofs.Generated.HeSplit.heEnd) rfl rfl) rfl rfl
  intro a e a' hctl h
  exact heBody_notInfo v ec hinfo a (by rw [Frame.ce_valid_of_ctl rfl hctl, Frame.p1_ce_valid]) e a' h

end

end LinuxUserProofs.Generated.Ctx

namespace LinuxUserProofs.Generated.Trap

open X86 X86.Machine X86.Helpers X86Proofs X86.Runtime LinuxUser LinuxUser.Machine LinuxUserProofs
open LinuxUserProofs.Generated LinuxUserProofs.Generated.HeSplit
open LinuxUserProofs.Generated.Frame (P1 ctl)

section
variable {σ : Type}
variable
  [X86.Get_CPUID_Value.Binding σ]
  [X86.Helpers.Handle_Vectored_Event.Semantics σ]
  [X86.Accelerate (X86.Helpers.Is_64Bit_Code_Segment.source (σ := σ))]

/-- **Exception handling at another vector delivers no page fault**: from a processor with the
profile's controls it keeps the trap invariant of `E` with its flags, given `CPUID` keeps it and the
controls, and delivery keeps it, traps on a page fault only where it delivers one, and never fails
with an exception record. -/
theorem tt_handleException_npf (E : σ → Prop) (v : Int) (hv : ¬ v = PF_Exception) (la : Bits 64)
    (ec : Bits 32)
    (hcpuid : ∀ eax ecx : Bits 32,
      SRel E Flags.none Flags.none (X86.Get_CPUID_Value.Binding.call (σ := σ) eax ecx))
    (hcpuidC : ∀ eax ecx : Bits 32,
      Ctx.SRel P1 Flags.none Flags.none (X86.Get_CPUID_Value.Binding.call (σ := σ) eax ecx))
    (hdel : ∀ (ev : Vectored_Event_Type) (v : Int) (err : Bits 32) (ip : Bits 64),
      SRel E (deliverReq ev v) (Ctx.trapDeliverT ev v)
        (Handle_Vectored_Event.Semantics.call (σ := σ) ev v err ip))
    (hinfo : ∀ (ev : Vectored_Event_Type) (v : Int) (err : Bits 32) (ip : Bits 64),
      ErrOK NotInfo (Handle_Vectored_Event.interpreted (σ := σ) ev v err ip))
    (F : Flags) (a : X86.State σ) (hctl : ctl P1 a = P1.c) (inv : Inv E F a) :
    POut E F (Handle_Exception (σ := σ) v la ec a) := by
  rw [he_eq3, prun_bind]
  have t1 := TT.LinuxUserProofs.Generated.HeSplit.hePre v la E hcpuid F a (Flags.none_le F) inv
  have c1 := LinuxUserProofs.Generated.CP1.LinuxUserProofs.Generated.HeSplit.hePre v la hcpuidC
    Flags.none a (Flags.le_refl _) ⟨hctl, fun h => absurd h (by decide)⟩
  rcases h1 : hePre (σ := σ) v la a with _ | ⟨r1, a1⟩
  · trivial
  rw [h1] at t1 c1
  rw [show F.union ⟨false, false, false⟩ = F from Flags.union_none F] at t1
  cases r1 with
  | error e => exact t1
  | ok _ =>
  simp only [Option.bind]
  have hctl1 : ctl P1 a1 = P1.c := c1.1.1
  rw [prun_bind, prun_try]
  have hb : heBody (σ := σ) v ec a1 = heTail v ec a1 :=
    heBody_of_not_valid v ec a1 (by rw [Frame.ce_valid_of_ctl rfl hctl1, Frame.p1_ce_valid])
  rw [hb]
  have t2 := TT.LinuxUserProofs.Generated.HeSplit.heTail.npf v ec E hdel hv F a1 (Flags.none_le F) t1
  rw [show F.union ⟨false, false, false⟩ = F from Flags.union_none F] at t2
  rcases h2 : heTail (σ := σ) v ec a1 with _ | ⟨r2, a2⟩
  · trivial
  rw [h2] at t2
  have tEnd := TT.LinuxUserProofs.Generated.HeSplit.heEnd (σ := σ) E F a2 (Flags.none_le F) t2
  rw [show F.union ⟨false, false, false⟩ = F from Flags.union_none F] at tEnd
  cases r2 with
  | ok _ => exact tEnd
  | error e =>
    simp only [Option.bind]
    have ni : NotInfo e := heTail_notInfo v ec hinfo a1 e a2 h2
    rcases Ctx.heHandler_quiet v e ni a2 with hh | hh <;> rw [hh]
    · exact tEnd
    · exact t2

end

end LinuxUserProofs.Generated.Trap

namespace LinuxUserProofs.Generated.StepSplit
open X86 X86.Runtime X86.Machine X86.Helpers X86.UserProcess

section
variable {σ : Type} [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ]

omit [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ] in
theorem stepHandler_info (m : Bool) (f : Exception_Info) :
    (stepHandler m (.raised (.Exception_Info f)) : PartialSpecM X86.Exception (State σ) Unit) =
      (Handle_Exception f.vector f.linear_address f.error_code >>= fun _ => shTail m) := rfl

omit [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ] in
theorem stepHandler_taken (m : Bool) (x : Exception_Taken) :
    (stepHandler m (.raised (.Exception_Taken x)) : PartialSpecM X86.Exception (State σ) Unit) =
      takenTail := rfl

omit [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ] in
theorem stepHandler_ended (m : Bool) (x : Instruction_Ended) :
    (stepHandler m (.raised (.Instruction_Ended x)) : PartialSpecM X86.Exception (State σ) Unit) =
      pure () := rfl

omit [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ] in
theorem stepHandler_other (m : Bool) (e : Error X86.Exception) (he : ∀ x, e ≠ .raised x) :
    (stepHandler m e : PartialSpecM X86.Exception (State σ) Unit) = throw e := by
  unfold stepHandler
  split
  · exact absurd rfl (he _)
  · exact absurd rfl (he _)
  · exact absurd rfl (he _)
  · rfl

end
end LinuxUserProofs.Generated.StepSplit

namespace LinuxUserProofs.Generated.TrapContext

open X86 X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType
open X86.Helpers X86Proofs X86.Runtime LinuxUser LinuxUser.Machine LinuxUserProofs
open LinuxUserProofs.Generated LinuxUserProofs.Generated.HeSplit LinuxUserProofs.Generated.StepSplit
open LinuxUserProofs.Generated.Frame (P1 ctl)
open LinuxUserProofs.EngineProjection

/-- A step classified as a trap of `tid` with `trap` left `tid` trapped with `trap`. -/
theorem trapped_of_classify {tid : Tid} {s : KernelState} {trap : LinuxUser.Trap}
    (h : Attempt.classify tid s = .trap trap s) :
    (s.external.task? tid).map Task.phase = some (.trapped trap) := by
  unfold Attempt.classify at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i task ht
      cases hp : task.phase <;> simp only [hp] at h
      case trapped t =>
        injection h with h1
        rw [ht]; simp [hp, h1]
      all_goals (repeat' split at h) <;> cases h

/-- A repaired trap is a page fault. -/
theorem repaired_pf {k : KernelData} {tid : Tid} {trap : LinuxUser.Trap}
    (h : RepairedTrap k tid trap) : trap.is PF_Exception = true := by
  cases hpf : trap.is PF_Exception
  · exfalso
    rcases h with h | ⟨_, fails, h⟩
    · simp [Attempt.repairWrite?, hpf, guard, failure] at h
    · simp [Attempt.growStack?, hpf, guard, failure] at h
  · rfl

end LinuxUserProofs.Generated.TrapContext

namespace LinuxUserProofs.Generated.TrapContext

open X86 X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType
open X86.Helpers X86Proofs X86.Runtime LinuxUser LinuxUser.Machine LinuxUserProofs
open LinuxUserProofs.Generated LinuxUserProofs.Generated.HeSplit LinuxUserProofs.Generated.StepSplit
open LinuxUserProofs.Generated.Frame (P1 ctl)
open LinuxUserProofs.EngineProjection

set_option Elab.async false
#gmctx_features lazy reader

/-! ## The trap frames under the profile's hooks -/

#gmctx_trap LinuxUserProofs.Generated.TT

section Trapped
variable (tid : Tid) (tsc : BitVec 64) (present : Bool)

theorem tt_fe :
    letI : Bindings := attemptBindings Machine.Profile.platform tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation present
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    Trap.PRel (Trap.Trapped14 tid) ⟨false, false, true⟩ ⟨true, false, false⟩
      (Fetch_And_Execute : PartialSpecM X86.Exception (X86.State KernelData) Unit) := by
  have hwr : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64) (byte : UInt8),
      Trap.SRel (Trap.Trapped14 tid) Flags.none Flags.none
        (writePhysicalByte (exception := ε) addr byte : SpecM ε (X86.State KernelData) Unit) :=
    fun addr byte => Trap.writePhysicalByte_trap14 tid addr byte
  gmctx_apply TT.X86.Helpers.Fetch_And_Execute
  case h_X86_Helpers_Handle_Vectored_Event_Semantics_call => exact Trap.deliver_trap14 tid
  case h_X86_Helpers_Unimplemented_Feature_Binding_call => exact Trap.unimplemented_trap14 tid
  all_goals gmctx_hook

theorem tt_end :
    letI : Bindings := attemptBindings Machine.Profile.platform tsc
    Trap.PRel (Trap.Trapped14 tid) Flags.none Flags.none
      (StepSplit.stepEnd : PartialSpecM X86.Exception (X86.State KernelData) Unit) := by
  gmctx_apply TT.LinuxUserProofs.Generated.StepSplit.stepEnd
  all_goals gmctx_hook

theorem tt_cpuid :
    letI : Bindings := attemptBindings Machine.Profile.platform tsc
    ∀ eax ecx : Bits 32, Trap.SRel (Trap.Trapped14 tid) Flags.none Flags.none
      (X86.Get_CPUID_Value.Binding.call (σ := KernelData) eax ecx) := by
  gmctx_hook

end Trapped

/-! ## The context frames under the profile's hooks -/

#gmctx_frame LinuxUserProofs.Generated.Frame.P1 LinuxUserProofs.Generated.CP1

section Context
variable (tsc : BitVec 64) (present : Bool)

theorem cp_fe :
    letI : Bindings := attemptBindings Machine.Profile.platform tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation present
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    Ctx.PRel P1 ⟨false, false, true⟩ ⟨true, false, true⟩
      (Fetch_And_Execute : PartialSpecM X86.Exception (X86.State KernelData) Unit) := by
  have hrd : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64),
      Ctx.SRel P1 Flags.none Flags.none
        (readPhysicalByte (exception := ε) addr : SpecM ε (X86.State KernelData) UInt8) :=
    fun addr => Ctx.readPhysicalByte_ctx P1 addr
  have hwr : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64) (byte : UInt8),
      Ctx.SRel P1 Flags.none Flags.none
        (writePhysicalByte (exception := ε) addr byte : SpecM ε (X86.State KernelData) Unit) :=
    fun addr byte => Ctx.writePhysicalByte_ctx P1 addr byte
  gmctx_apply CP1.X86.Helpers.Fetch_And_Execute
  case h_X86_Helpers_Handle_Vectored_Event_Semantics_call => exact Ctx.deliver_ctx
  case h_X86_Helpers_Unimplemented_Feature_Binding_call => exact Ctx.unimplemented_ctx
  all_goals gmctx_hook

theorem cp_end :
    letI : Bindings := attemptBindings Machine.Profile.platform tsc
    Ctx.PRel P1 Flags.none Flags.none
      (StepSplit.stepEnd : PartialSpecM X86.Exception (X86.State KernelData) Unit) := by
  gmctx_apply CP1.LinuxUserProofs.Generated.StepSplit.stepEnd
  all_goals gmctx_hook

theorem cp_cpuid :
    letI : Bindings := attemptBindings Machine.Profile.platform tsc
    ∀ eax ecx : Bits 32, Ctx.SRel P1 Flags.none Flags.none
      (X86.Get_CPUID_Value.Binding.call (σ := KernelData) eax ecx) := by
  gmctx_hook

end Context

#gmctx_frame_off

end LinuxUserProofs.Generated.TrapContext

namespace LinuxUserProofs.Generated.TrapContext

open X86 X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType
open X86.Helpers X86Proofs X86.Runtime LinuxUser LinuxUser.Machine LinuxUserProofs
open LinuxUserProofs.Generated LinuxUserProofs.Generated.HeSplit LinuxUserProofs.Generated.StepSplit
open LinuxUserProofs.Generated.Frame (P1 ctl)
open LinuxUserProofs.EngineProjection

/-! ## Runs that return normally -/

theorem bind_ok {σ ε α : Type} {x : PM ε σ α} {k : α → PM ε σ Unit} {a b : X86.State σ}
    (h : (x >>= k) a = some (.ok (), b)) :
    ∃ v a', x a = some (.ok v, a') ∧ k v a' = some (.ok (), b) := by
  rw [prun_bind] at h
  rcases hx : x a with _ | ⟨r, a'⟩ <;> rw [hx] at h
  · cases h
  · cases r with
    | error e => cases h
    | ok v => exact ⟨v, a', rfl, h⟩

theorem try_ok {σ ε α : Type} {x : PM ε σ α} {hd : Error ε → PM ε σ α} {a b : X86.State σ} {v : α}
    (h : (tryCatch x hd) a = some (.ok v, b)) :
    x a = some (.ok v, b) ∨ ∃ e a1, x a = some (.error e, a1) ∧ hd e a1 = some (.ok v, b) := by
  rw [prun_try] at h
  rcases hx : x a with _ | ⟨r, a'⟩ <;> rw [hx] at h
  · cases h
  · cases r with
    | ok w => exact .inl h
    | error e => exact .inr ⟨e, a', rfl, h⟩

/-! ## The composition -/

/-- **A step that leaves its task trapped on a page fault leaves a clean thread context**: from a
processor ready to step, in user mode with the profile's controls, whose task `tid` is not trapped
on a page fault, a generated step under the profile's hooks after which `tid` is trapped on a page
fault leaves a clean thread context. -/
theorem trapClean (tid : Tid) (tsc : BitVec 64) (present : Bool) (s after : KernelState)
    (hr : ReadyToStepCore s) (hctl : ctl P1 s = P1.c) (hcpl : s.CPL = 3)
    (hnt : ¬ Trap.Trapped14 tid s.external)
    (h : letI : Bindings := attemptBindings Machine.Profile.platform tsc
      letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation present
      letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
      (Step : PartialSpecM X86.Exception (X86.State KernelData) Unit) s = some (.ok (), after))
    (htr : Trap.Trapped14 tid after.external) : Ctx.Clean after := by
  letI : Bindings := attemptBindings Machine.Profile.platform tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation present
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  rw [StepSplit.Ready.step_run_ready s hr] at h
  generalize s.Event_Blocked.MOVSS_BLOCKING = m at h
  obtain ⟨_, a2, htry, hend⟩ := bind_ok h
  let F0 : Flags := ⟨false, false, true⟩
  let E : KernelData → Prop := Trap.Trapped14 tid
  -- the trace ends untrapped from any untrapped processor
  have endFalse : ∀ (G : Flags) (b : KernelState), G.user = true → Trap.Inv E G b →
      (stepEnd : PartialSpecM X86.Exception (X86.State KernelData) Unit) b = some (.ok (), after) →
      False := by
    intro G b hG inv he
    have o := tt_end tid G b (Flags.none_le G) inv
    rw [he] at o
    exact o.2 (by rw [Flags.union_none]; exact hG) htr
  have hend' : (stepEnd : PartialSpecM X86.Exception (X86.State KernelData) Unit) a2 =
      some (.ok (), after) := hend
  have tinv0 : Trap.Inv E F0 (beforeFetch s) :=
    ⟨⟨hr.event, fun h' => absurd h' hnt⟩, fun _ => hnt⟩
  have cinv0 : Ctx.Inv P1 F0 (beforeFetch s) :=
    ⟨Frame.ctl_beforeFetch s hctl, fun _ => ⟨hcpl, hr.event, hr.cs, hr.tf, hr.sti, hr.movss,
      hr.singleStep, hr.taskSwitch, hr.breakpoint, hr.busLock⟩⟩
  have hTB := Trap.pbind_rel (r := F0) (tt_fe tid tsc present)
    (fun _ => TT.LinuxUserProofs.Generated.StepSplit.stepAfter m E) rfl rfl
  have hCB := Ctx.pbind_rel (r := F0) (cp_fe tsc present)
    (fun _ => CP1.LinuxUserProofs.Generated.StepSplit.stepAfter m) rfl rfl
  have ot := hTB F0 (beforeFetch s) (Flags.le_refl _) tinv0
  have oc := hCB F0 (beforeFetch s) (Flags.le_refl _) cinv0
  rcases try_ok htry with hb | ⟨e, a1, hb, hh⟩
  · -- the body returned: nothing delivered a page fault
    rw [hb] at ot
    exact (endFalse _ a2 rfl ot hend').elim
  rw [hb] at ot oc
  have tinv1 : Trap.Inv E F0 a1 := ot.of_user (fun _ => rfl)
  have hctl1 : ctl P1 a1 = P1.c := oc.1.1
  by_cases hrs : ∃ x, e = .raised x
  · obtain ⟨x, rfl⟩ := hrs
    cases x with
    | Exception_Info f =>
      rw [stepHandler_info] at hh
      obtain ⟨_, a3, hhe, hsh⟩ := bind_ok hh
      by_cases hv : f.vector = 14
      · -- the raised page fault: user mode with a clean context throughout
        have u1 : Ctx.User a1 := oc.2 ⟨rfl, f, rfl, hv⟩
        have o3 := Ctx.ctx_handleException (σ := KernelData) f.vector f.linear_address f.error_code
          (cp_cpuid tsc) (fun ev v err ip => Ctx.deliver_ctx ev v err ip)
          (fun ev v err ip => Frame.interpreted_notInfo ev v err ip) F0 a1 (Flags.le_refl _)
          ⟨hctl1, fun _ => u1⟩
        rw [hhe] at o3
        have o4 := CP1.LinuxUserProofs.Generated.StepSplit.shTail (σ := KernelData) m _ a3
          (Flags.none_le _) o3.1
        rw [hsh] at o4
        have o5 := cp_end _ a2 (Flags.none_le _) o4.1
        rw [hend'] at o5
        exact (o5.1.2 rfl).clean
      · -- another vector: exception handling delivers no page fault
        have o3 := Trap.tt_handleException_npf (σ := KernelData) E f.vector hv f.linear_address
          f.error_code (tt_cpuid tid tsc) (cp_cpuid tsc)
          (fun ev v err ip => Trap.deliver_trap14 tid ev v err ip)
          (fun ev v err ip => Frame.interpreted_notInfo ev v err ip) F0 a1 hctl1 tinv1
        rw [hhe] at o3
        have o4 := TT.LinuxUserProofs.Generated.StepSplit.shTail (σ := KernelData) m E F0 a3
          (Flags.none_le _) o3
        rw [hsh] at o4
        exact (endFalse _ a2 rfl o4 hend').elim
    | Exception_Taken t =>
      rw [stepHandler_taken] at hh
      have o4 := TT.LinuxUserProofs.Generated.StepSplit.takenTail (σ := KernelData) E F0 a1
        (Flags.none_le _) tinv1
      rw [hh] at o4
      exact (endFalse _ a2 rfl o4 hend').elim
    | Instruction_Ended t =>
      rw [stepHandler_ended] at hh
      cases hh
      exact (endFalse _ _ rfl tinv1 hend').elim
  · rw [stepHandler_other m e (fun x hx => hrs ⟨x, hx⟩)] at hh
    cases hh

end LinuxUserProofs.Generated.TrapContext

namespace ProvableZdr.Gate.Proof.Sub.GenModel
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUserProofs.Generated LinuxUserProofs.Generated.Frame

/-- **`TrapContextReady`**: a step that traps its task on a repaired fault leaves the readiness
fields of the thread context (`trapClean`: a repaired trap is a page fault). -/
theorem trapContextReady : TrapContextReady := by
  intro template tid tsc present before after bits trap _current phase hcpl hcore hc _refusal
    hstep hclass hrep
  have hb : ctl P1 before = P1.c := ctl_of_hostControls (T := tmpl0) (c := P1.c) template hc
  have hr : X86Proofs.ReadyToStepCore (attemptState before bits) :=
    readyToStepCore_attemptState hcore bits
  have hrun : (letI : X86.Machine.Bindings := attemptBindings LinuxUser.Machine.Profile.platform tsc
      letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
        Attempt.translation present
      letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
      (X86.Helpers.Step : X86.Runtime.PartialSpecM X86.Exception (X86.State KernelData) Unit)
        (attemptState before bits) = some (.ok (), after)) := by
    letI : X86.Machine.Bindings := attemptBindings LinuxUser.Machine.Profile.platform tsc
    letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
      Attempt.translation present
    letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    unfold X86.Machine.step at hstep
    change Option.map _ ((X86.Helpers.Step : X86.Runtime.PartialSpecM X86.Exception
      (X86.State KernelData) Unit) (attemptState before bits)) = _ at hstep
    rcases hs : (X86.Helpers.Step : X86.Runtime.PartialSpecM X86.Exception
      (X86.State KernelData) Unit) (attemptState before bits) with _ | ⟨r, u⟩
    · rw [hs] at hstep; cases hstep
    · rw [hs] at hstep
      rcases r with e | ⟨⟩
      · cases e <;> cases hstep
      · cases hstep; rfl
  have hnt : ¬ Trap.Trapped14 tid (attemptState before bits).external := by
    rintro ⟨t, ht, _⟩
    rw [show (attemptState before bits).external = before.external from rfl, phase] at ht
    cases ht
  have htr : Trap.Trapped14 tid after.external :=
    ⟨trap, TrapContext.trapped_of_classify hclass, TrapContext.repaired_pf hrep⟩
  have cl := TrapContext.trapClean tid tsc present (attemptState before bits) after hr hb hcpl hnt
    hrun htr
  exact ⟨cl.cs, cl.tf, cl.sti, cl.movss, cl.singleStep, cl.taskSwitch, cl.breakpoint, cl.busLock⟩

/-- **`TrapRetryCore`** with no premise (`TrapRetryCore`): a repaired trap leaves
the processor in user mode and, with RF clear, ready to step. -/
theorem trapRetryCore_proved (template : Machine.ThreadContext) (tid : Tid) (tsc : BitVec 64)
    (present : Bool) (before after : KernelState) (bits : List Bool) (trap : Trap)
    (current : before.external.current = some tid)
    (phase : (before.external.task? tid).map Task.phase = some .user)
    (hcpl : before.CPL = 3) (hcore : X86Proofs.ReadyToStepCore before)
    (hc : HostControls template before (Machine.initialState P {}))
    (refusal : Machine.refusal (Attempt.fetch before.external) before.RIP = none)
    (hstep : letI : X86.Machine.Bindings := attemptBindings P tsc
      X86.Machine.step (attemptState before bits) (Attempt.translation present) Attempt.delivery =
        some (.next after))
    (hclass : Attempt.classify tid after = .trap trap after)
    (hrep : RepairedTrap after.external tid trap) :
    after.CPL = 3 ∧ X86Proofs.ReadyToStepCore (LinuxUserProofs.clearRF after) :=
  trapRetryCore trapContextReady template tid tsc present before after bits trap current phase hcpl
    hcore hc refusal hstep hclass hrep

end ProvableZdr.Gate.Proof.Sub.GenModel
