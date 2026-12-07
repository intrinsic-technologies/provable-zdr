import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCpuPrivileged

namespace ProvableZdr.Gate.Proof.EngineCpu
open LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.SpecMRun
open X86 X86.Runtime X86.Helpers X86Proofs

private def invalidDr : Exception_Info := {vector := UD_Exception, linear_address := 0, error_code := 0}

private theorem de_clear (s : KernelState) (cr4 : s.CR4 = 0x10620) :
    CR4.DE.run s = (.ok 0, s) := by
  unfold CR4.DE
  simp only [run_bind, Fetch.run_get, Fetch.run_pure, cr4]
  first | rfl | apply congrArg (fun x : BitVec 1 => (Except.ok (ε := Error X86.Exception) x, s)); decide

set_option maxHeartbeats 1600000 in
/-- Reading the selected debug register is either a pure read or an invalid opcode.
The Linux CR4 has debug extensions disabled, so DR4 and DR5 alias DR6 and DR7. -/
private theorem readDR_result (s : KernelState) (index : BitVec 5) (cr4 : s.CR4 = 0x10620) :
    (∃ value, (Read_DR index).run s = (.ok value, s)) ∨
      (Read_DR index).run s = (.error (.raised (↑invalidDr : Exception)), s) := by
  have finite : ∀ i : BitVec 5, i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide +kernel
  have casesOf := finite index
  simp only [List.mem_cons, List.not_mem_nil, or_false] at casesOf
  rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold Read_DR
  all_goals simp +decide only [run_bind, Fetch.run_get, Fetch.run_pure, de_clear s cr4,
    HAnd.hAnd, AndOp.and, strictAnd, Bool.true_and, Bool.false_and, Bool.and_true,
    Bool.false_eq_true, ite_true, ite_false]
  all_goals first | left; exact ⟨_, by with_unfolding_all rfl⟩ | right; with_unfolding_all rfl

section
variable [X86.Machine.Bindings]
variable (s : KernelState) (ip : Bits 64) (ctx : Instruction_Context) (reg rm : Bits 3)
variable (cpl : s.CPL = 3) (mode : Current_Mode.run s = (.ok .IA32e_Mode, s))
variable (cr4 : s.CR4 = 0x10620) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)

local macro "finish_dr_guards" : tactic => `(tactic| (
  simp only [run_bind, Fetch.run_get, *, HAnd.hAnd, AndOp.and, strictAnd,
    Bool.true_and, Bool.false_and, Bool.and_true, Bool.false_eq_true, ite_false, ite_true,
    show ((0 : BitVec 1) == 1) = false from rfl,
    show (Execution_Mode.IA32e_Mode == .Virtual_8086_Mode) = false from rfl,
    show (Execution_Mode.IA32e_Mode != .Real_Address_Mode) = true from rfl,
    show ((3 : Int) != 0) = true from rfl,
    show (VMX_Operation_Type.Outside_VMX_Operation == .VMX_Non_Root) = false from rfl] <;> rfl))

include cpl mode cr4 vmx

theorem mov_to_dr_fault (long : In64BitMode s) :
    FaultsAt (Instructions.MOV_DR_DR_GPR64 ip ctx reg rm) s := by
  let index := Unsigned (concatBits ctx.rex_r3 (Runtime.sliceInclusive reg 2 0))
  have de := de_clear s cr4
  refine ⟨if ctx.lock_prefix_present || decide (index > 7) then invalidDr else Hlt.gpInfo, ?_⟩
  unfold Instructions.MOV_DR_DR_GPR64
  have readReg := readGPR64_run s (concatBits (concatBits ctx.rex_b4 ctx.rex_b3) rm) long
  cases lock : ctx.lock_prefix_present <;> cases high : decide (index > 7) <;>
    dsimp only [index] at high ⊢ <;> finish_dr_guards

theorem mov_from_dr_fault : FaultsAt (Instructions.MOV_DR_GPR64_DR ip ctx reg rm) s := by
  let index := Unsigned (concatBits ctx.rex_r3 (Runtime.sliceInclusive reg 2 0))
  let source := concatBits (concatBits ctx.rex_r4 ctx.rex_r3) reg
  have de := de_clear s cr4
  rcases readDR_result s source cr4 with ⟨v, readReg⟩ | invalid
  · refine ⟨if ctx.lock_prefix_present || decide (index > 7) then invalidDr else Hlt.gpInfo, ?_⟩
    unfold Instructions.MOV_DR_GPR64_DR
    dsimp only [source] at readReg
    cases lock : ctx.lock_prefix_present <;> cases high : decide (index > 7) <;>
      dsimp only [index] at high ⊢ <;> finish_dr_guards
  · refine ⟨invalidDr, ?_⟩
    unfold Instructions.MOV_DR_GPR64_DR
    dsimp only [source] at invalid
    simp only [run_bind, invalid]

end
end ProvableZdr.Gate.Proof.EngineCpu
