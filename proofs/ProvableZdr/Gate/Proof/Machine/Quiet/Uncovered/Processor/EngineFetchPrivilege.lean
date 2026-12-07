import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineFetchReady

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

private theorem bind_ok {α β : Type} (a : SpecM X86.Exception KernelState α)
    (f : α → SpecM X86.Exception KernelState β) {s t : KernelState} {y : β}
    (ran : (a >>= f).run s = (.ok y, t)) :
    ∃ x u, a.run s = (.ok x, u) ∧ (f x).run u = (.ok y, t) := by
  cases hx : a.run s with
  | mk res u =>
    cases res with
    | error err => rw [specM_bind_run_error _ _ hx] at ran; cases ran
    | ok x => exact ⟨x, u, rfl, (specM_bind_run _ _ hx).symm.trans ran⟩

private theorem liftedReadState {α : Type} {value : Except (Error Empty) α} {s u : KernelState} {a : α}
    (ran : (liftM value : SpecM X86.Exception KernelState α).run s = (.ok a, u)) : u = s := by
  have fixed : ((liftM value : SpecM X86.Exception KernelState α).run s).2 = s := by
    cases value <;> rfl
  exact (congrArg Prod.snd ran).symm.trans fixed

private theorem before_translation (pf : Bool) (lin : Address_Translation) {s t : KernelState}
    {ph : Address_Translation} (ran : (LinuxUser.Machine.Platform.translate lin .Memory_Execute pf).run s = (.ok ph, t)) :
    s.CPL = 3 := by
  by_cases bad : s.CPL = 3
  · exact bad
  exfalso
  have no : LinuxUser.Machine.Platform.supported s = false := by
    simp [LinuxUser.Machine.Platform.supported, beq_eq_false_iff_ne.mpr bad]
  simp only [LinuxUser.Machine.Platform.translate, LinuxUserProofs.SpecMRun.run_bind,
    LinuxUserProofs.Platform.Fetch.run_get, no, Bool.not_false, ↓reduceIte] at ran
  cases ran

set_option maxHeartbeats 1600000 in
/-- Reading an opcode byte requires a successful Linux instruction translation.
This recovers the current privilege level even if the pass followed a repair. -/
theorem fetchByte_user (tsc : BitVec 64) (pf : Bool) (ip : Bits 64) {s t : KernelState} {byte : Bits 8}
    (gd : s.DR7.GD = 0) :
    letI : Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    (Mem_Fetch ip 8).run s = (.ok byte, t) → s.CPL = 3 := by
  letI : Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  have createdState {a b : KernelState} {seg : Segment} {addr : Bits 64} {logical : Address_Translation}
      (got : (Create_Logical_Address seg addr 8).run a = (.ok logical, b)) :
      b = { a with oracle := { a.oracle with position := a.oracle.position + 464 } } := by
    have h := LinuxUserProofs.Platform.Fetch.creation_state a seg addr
    rw [got] at h
    exact h
  intro ran
  unfold Mem_Fetch at ran
  rw [accelerated_eq_self] at ran
  unfold Mem_Fetch.source at ran
  simp only [Int.cast_ofNat_Int, assert_of_true, Int.reduceLE, decide_true, ↓reduceIte, pure_bind,
    Int.reduceBEq, Bool.or_true, Bool.true_or, Nat.reduceDiv] at ran
  have read (st : KernelState) : (get : SpecM X86.Exception KernelState KernelState).run st = (.ok st, st) := rfl
  have divide (st : KernelState) : (Std.Integer.Positive_Divide 8 8 : SpecM X86.Exception KernelState Int).run st = (.ok 1, st) := rfl
  have offset : (liftM (Std.Bits.Add_int (n := 64) (ip - s.RIP) 1) : SpecM X86.Exception KernelState _).run s =
      (.ok (BitVec.add (BitVec.sub ip s.RIP) 1#64), s) := rfl
  rw [specM_bind_run _ _ (read s), specM_bind_run _ _ (divide s), specM_bind_run _ _ offset] at ran
  split at ran
  · cases ran
  · obtain ⟨mode, st, test, ran⟩ := bind_ok _ _ ran
    have frozen := in64BitMode_run_of_cs_lma_eq (s := s) (t := s) rfl rfl
    have hs : st = s := (congrArg Prod.snd test).symm.trans (congrArg Prod.snd frozen)
    subst st
    cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran
    all_goals rw [specM_bind_run _ _ (read s)] at ran
    case' true =>
      obtain ⟨seg, q, hseg, ran⟩ := bind_ok _ _ ran
      have sq : q = s := by
        have same : ((liftM (Null_Segment s.CS) : SpecM X86.Exception KernelState _).run s).2 = s := by
          cases h : Null_Segment s.CS <;> simp [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, h, Functor.map, StateT.map, StateT.pure, pure, Except.mapError] <;> rfl
        exact (congrArg Prod.snd hseg).symm.trans same
      subst q
    all_goals
      rw [specM_bind_run _ _ (divide s)] at ran
      rw [show intRange 0 (1 - 1) = [0] by decide] at ran
      obtain ⟨_, _, loopRun, _⟩ := bind_ok _ _ ran
      simp only [List.forIn_cons] at loopRun
      obtain ⟨_, _, bodyRun, _⟩ := bind_ok _ _ loopRun
      obtain ⟨addr, start, addRun, bodyRun⟩ := bind_ok _ _ bodyRun
      have initial : start = s := liftedReadState addRun
      subst start
      obtain ⟨logical, q, created, bodyRun⟩ := bind_ok _ _ bodyRun
      have qView := createdState created
      have qgd : q.DR7.GD = 0 := by rw [show q = _ from qView]; exact gd
      have qcpl : q.CPL = s.CPL := by rw [show q = _ from qView]
      rw [specM_bind_run _ _ (read q)] at bodyRun
      obtain ⟨linear, z, linRun, bodyRun⟩ := bind_ok _ _ bodyRun
      obtain ⟨ph, last, physRun, _⟩ := bind_ok _ _ bodyRun
      have keep : KeepsReady.Keeps (Translate_Logical_To_Linear (σ := KernelData) logical .Normal_Alignment q.CS true) := by
        apply KeepsReady.Thm.X86.Helpers.Translate_Logical_To_Linear <;> fetch_ready_hooks tsc pf
      have kept := keep q qgd
      rw [linRun] at kept
      exact qcpl.symm.trans ((congrArg KeepsReady.ReadyView.cpl (kept (KeepsReady.notEnded_ok linear))).symm.trans
        (before_translation pf linear physRun))

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
