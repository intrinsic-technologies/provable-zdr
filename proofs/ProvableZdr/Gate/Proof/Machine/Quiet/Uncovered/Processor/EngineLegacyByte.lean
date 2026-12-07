import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineFetchPrivilege

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

section
variable (tsc : BitVec 64) (pf : Bool)
/-- One of the generated legacy dispatchers. -/
abbrev legacyDecoder [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
    [Handle_Vectored_Event.Semantics KernelData] (one : Bool) (ip : Bits 64) (ctx : Instruction_Context) :
    PartialSpecM X86.Exception KernelState Unit :=
  if one then Decode_Legacy_1 ip ctx else Decode_Legacy_0 ip ctx

/-- The opcode and mode were read successfully. A selected arm sees these results
and the processor state after the byte read. -/
def LegacyByteFrame (one : Bool) (opcode : Bits 8) : Prop :=
  letI : Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  ∀ (ip : Bits 64) (ctx : Instruction_Context) (s u t : KernelState)
    (r : Except (Error X86.Exception) Unit) (mode64 : Bool),
    ctx.rex2_prefix_present = false → ctlView u = ctlView s →
    VM.ProcessorReady u → u.CPL = 3 → NotEnded r →
    (Mem_Fetch ip 8).run s = (.ok opcode, u) →
    In_64Bit_Mode.run u = (.ok mode64, u) →
    (legacyDecoder one ip ctx).run s = some (r, t) → ctlView t = ctlView s

set_option maxHeartbeats 1600000 in
/-- The two successful reads dispatch to the frame for that byte. A failed read
or an unsupported REX2 prefix has its own control frame. -/
theorem legacy_of_byteFrames (one : Bool) (arms : ∀ b, LegacyByteFrame tsc pf one b)
    (ip : Bits 64) (ctx : Instruction_Context) (s t : KernelState)
    (ready : VM.ProcessorReady s) (r : Except (Error X86.Exception) Unit)
    (ne : NotEnded r) :
  letI : Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  (legacyDecoder one ip ctx).run s = some (r, t) → ctlView t = ctlView s := by
  letI : Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro run
  have gd : s.DR7.GD = 0 := by rw [ready.debug.value]; decide
  have ctl : Keeps (Mem_Fetch (σ := KernelData) ip 8) := by
    apply Thm.X86.Helpers.Mem_Fetch <;> engine_hooks tsc pf
  have keep := ctl s gd
  cases rex : ctx.rex2_prefix_present with
  | true =>
    cases one <;>
      simp only [legacyDecoder, Bool.false_eq_true, ↓reduceIte] at run <;>
      first | unfold Decode_Legacy_0 at run | unfold Decode_Legacy_1 at run
    all_goals rw [if_pos rex] at run
    all_goals exact (congrArg (fun x => ctlView x.2) (Option.some.inj run)).symm
  | false =>
    cases got : (Mem_Fetch ip 8).run s with
    | mk res u =>
      rw [got] at keep
      cases res with
      | error err =>
        have lifted : (liftTotal (Mem_Fetch ip 8)).run s = some (.error err, u) := congrArg some got
        cases one <;>
          simp only [legacyDecoder, Bool.false_eq_true, ↓reduceIte] at run <;>
          first | unfold Decode_Legacy_0 at run | unfold Decode_Legacy_1 at run
        all_goals
          rw [if_neg (by simp [rex]), partialSpecM_bind_run_error _ _ lifted] at run
          cases run
          exact keep (fun b h => ne b (by cases h; rfl))
      | ok byte =>
        have same := keep (notEnded_ok byte)
        have cpl := fetchByte_user tsc pf ip gd got
        have kept := memFetch_ready tsc pf ip s gd
        rw [got] at kept
        have user : u.CPL = 3 := (congrArg KeepsReady.ReadyView.cpl (kept (KeepsReady.notEnded_ok byte))).trans cpl
        have frozen := in64BitMode_run_of_cs_lma_eq (s := u) (t := u) rfl rfl
        cases mode : (In_64Bit_Mode.run u).1 with
        | ok long =>
          rw [mode] at frozen
          exact arms byte ip ctx s u t r long rex same ((EngineCpu.cpuKept_of_ctlView same).ready ready) user ne got frozen run
        | error err =>
          rw [mode] at frozen
          have lifted : (liftTotal In_64Bit_Mode).run u = some (.error err, u) := congrArg some frozen
          cases one <;>
            simp only [legacyDecoder, Bool.false_eq_true, ↓reduceIte] at run <;>
            first | unfold Decode_Legacy_0 at run | unfold Decode_Legacy_1 at run
          all_goals
            rw [if_neg (by simp [rex]), partialSpecM_liftTotal_bind_run _ _ got,
              partialSpecM_bind_run_error _ _ lifted] at run
            cases run
            exact same

end
end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
