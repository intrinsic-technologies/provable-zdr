import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EnginePrefixFault
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineEscapedStep

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- All maps other than legacy 0 and 1 either report an invalid opcode or call the
profile's unsupported-feature hook. The prefix scan can itself fail before dispatch. -/
theorem fetch_ctl_of_legacy (tsc : BitVec 64) (pf : Bool) (s : KernelState) (gd : s.DR7.GD = 0) :
    letI : X86.Machine.Bindings := profBindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
    letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
    (∀ ip ctx (q : KernelState), ctlView q = ctlView s → ∀ r t,
       (Decode_Legacy_0 ip ctx).run q = some (r, t) → NotEnded r → ctlView t = ctlView q) →
    (∀ ip ctx (q : KernelState), ctlView q = ctlView s → ∀ r t,
       (Decode_Legacy_1 ip ctx).run q = some (r, t) → NotEnded r → ctlView t = ctlView q) →
    ∀ r t, Fetch_And_Execute.run s = some (r, t) → NotEnded r → ctlView t = ctlView s := by
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro zero one r t run ne
  have keep : PKeeps (Decode_Prefixes (σ := KernelData) s.RIP) := by
    apply Thm.X86.Helpers.Decode_Prefixes <;> engine_hooks tsc pf
  unfold Fetch_And_Execute at run
  rw [partialSpecM_get_bind_run] at run
  cases scan : (Decode_Prefixes s.RIP).run s with
  | none =>
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind] at run
    change Option.bind ((Decode_Prefixes s.RIP).run s) _ = _ at run
    rw [scan] at run
    cases run
  | some out =>
    obtain ⟨result, q⟩ := out
    cases result with
    | error err =>
      rw [partialSpecM_bind_run_error _ _ scan] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run)
      exact keep s _ _ gd scan (fun b he => ne b (by cases he; rfl))
    | ok decoded =>
      have same := keep s _ q gd scan (notEnded_ok decoded)
      obtain ⟨ctx, map, ip, byte⟩ := decoded
      rw [partialSpecM_bind_run _ _ scan] at run
      have wrap (op : PartialSpecM X86.Exception KernelState Unit)
          (frame : ∀ r' t', op.run q = some (r', t') → NotEnded r' → ctlView t' = ctlView q)
          (preserve : Bool) (finish : (completeDecoded preserve op).run q = some (r, t)) :
          ctlView t = ctlView s :=
        ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineEscapedStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.completeDecoded_keepsCtl)
          preserve op q t r frame finish ne).trans same
      cases map <;> cases rex : ctx.rex2_prefix_present <;> cases rep : (ctx.rep_prefix != 0) <;>
        simp only [rex, rep, HAnd.hAnd, AndOp.and, strictAnd, HOr.hOr, OrOp.or, strictOr,
          Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
          Bool.false_or, Bool.true_or, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true,
          show (Instruction_Map.Map_Legacy_1 == Instruction_Map.Map_Legacy_0) = false from rfl] at run
      all_goals first
        | exact wrap _ (zero ip ctx q same) false run
        | exact wrap _ (zero ip ctx q same) true run
        | exact wrap _ (zero ip ctx q same)
            (byte == 108 || byte == 109 || byte == 110 || byte == 111 || byte == 164 ||
             byte == 165 || byte == 166 || byte == 167 || byte == 170 || byte == 171 ||
             byte == 172 || byte == 173 || byte == 174 || byte == 175) run
        | exact wrap _ (one ip ctx q same) false run
        | exact wrap _ (one ip ctx q same) true run
        | have h := congrArg Prod.snd (Option.some.inj run)
          change q = t at h
          exact h ▸ same

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
