import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineEscapedStep
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCpuPrivileged

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

variable (tsc : BitVec 64) (pf : Bool)

/-- A map-1 frame for an instruction that checks the current privilege level. -/
def UserEscapedFrame (tsc : BitVec 64) (pf : Bool) (op : UInt8) : Prop :=
  letI : X86.Machine.Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  ∀ (ip : BitVec 64) (ctx : Instruction_Context) (s u t : KernelState) (r : Except (Error X86.Exception) Unit),
    s.DR7.GD = 0 → ctx.rex2_prefix_present = false → ctlView u = ctlView s →
    VM.ProcessorReady u → u.CPL = 3 → In64BitMode u → NotEnded r → (Mem_Fetch ip 8).run s = (.ok op.toBitVec, u) →
    (Decode_Legacy_1 ip ctx).run s = some (r, t) → ctlView t = ctlView s

private theorem msr_frames (op : UInt8) (member : op = 0x30 ∨ op = 0x32) :
    UserEscapedFrame tsc pf op := by
  letI : Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro ip ctx s u t r _ noRex same ready cpl long _ got run
  unfold Decode_Legacy_1 at run
  rw [ite_eq_right (fun h => Bool.false_ne_true (noRex.symm.trans h)),
    partialSpecM_liftTotal_bind_run _ _ got, partialSpecM_liftTotal_bind_run _ _ long] at run
  have mode := LinuxUserProofs.Syscall.current_mode u ready.cr0Value ready.efer.lma
  rcases member with rfl | rfl
  · have selected : Select_Legacy_1_Opcode_30 ctx true 0 = .ok 1 := rfl
    have arm : (Decode_Legacy_1_Opcode_30 ip ctx).run u =
        (Instructions.WRMSR (BitVec.add ip 1#64) ctx).run u := by
      unfold Decode_Legacy_1_Opcode_30
      decoder_select u long ready.features [] selected
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := u) rfl).trans ?_
      exact specM_bind_pure_unit_run _ u
    obtain ⟨info, fault⟩ := EngineCpu.wrmsr_fault u (BitVec.add ip 1#64) ctx cpl mode
    change some ((Decode_Legacy_1_Opcode_30 ip ctx).run u) = some (r, t) at run
    rw [arm, fault] at run
    cases run
    exact same
  · have selected : Select_Legacy_1_Opcode_32 ctx true 0 = .ok 1 := rfl
    have arm : (Decode_Legacy_1_Opcode_32 ip ctx).run u =
        (Instructions.RDMSR (BitVec.add ip 1#64) ctx).run u := by
      unfold Decode_Legacy_1_Opcode_32
      decoder_select u long ready.features [] selected
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := u) rfl).trans ?_
      exact specM_bind_pure_unit_run _ u
    obtain ⟨info, fault⟩ := EngineCpu.rdmsr_fault u (BitVec.add ip 1#64) ctx cpl mode
    change some ((Decode_Legacy_1_Opcode_32 ip ctx).run u) = some (r, t) at run
    rw [arm, fault] at run
    cases run
    exact same

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
