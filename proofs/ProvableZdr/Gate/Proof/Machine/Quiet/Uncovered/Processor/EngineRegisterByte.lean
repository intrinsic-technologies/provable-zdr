import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineLegacyByte
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineDebugStep

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Helpers X86.Runtime X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- All four system-register moves either take the checked long-mode path or
reject the unsupported compatibility-mode form. A ModRM fetch can raise first. -/
theorem registerByteFrame (tsc : BitVec 64) (pf : Bool) (op : UInt8)
    (which : (op = 0x21 ∨ op = 0x23) ∨ (op = 0x30 ∨ op = 0x32)) :
    LegacyByteFrame tsc pf true op.toBitVec := by
  letI : Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro ip ctx s u t r mode noRex same ready cpl ne got readMode ran
  have gu : u.DR7.GD = 0 := by rw [ready.debug.value]; decide
  cases mode with
  | true =>
    have gd := dr7_gd_of_ctlView same.symm gu
    rcases which with dr | msr
    · exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineDebugStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.debugFrame)
        tsc pf op dr ip ctx s u t r gd noRex same ready cpl readMode ne got ran
    · exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineMsrStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.msr_frames)
        tsc pf op msr ip ctx s u t r gd noRex same ready cpl readMode ne got ran
  | false =>
    change (Decode_Legacy_1 ip ctx).run s = some (r, t) at ran
    unfold Decode_Legacy_1 at ran
    rw [if_neg (by simp [noRex]), partialSpecM_liftTotal_bind_run _ _ got,
      partialSpecM_liftTotal_bind_run _ _ readMode] at ran
    rcases which with dr | msr
    · have ctl : Keeps (Mem_Fetch (σ := KernelData) (BitVec.add ip 1#64) 8) := by
        apply Thm.X86.Helpers.Mem_Fetch <;> engine_hooks tsc pf
      have view := ctl u gu
      have fields := memFetch_ready tsc pf (BitVec.add ip 1#64) u gu
      have add : (liftM (Std.Bits.Add_int (n := 64) ip 1) : SpecM X86.Exception KernelState _).run u =
          (.ok (BitVec.add ip 1#64), u) := rfl
      cases mem : (Mem_Fetch (BitVec.add ip 1#64) 8).run u with
      | mk result v =>
        rw [mem] at view fields
        cases result with
        | error err =>
          rcases dr with rfl | rfl
          · change some ((Decode_Legacy_1_Opcode_21 ip ctx).run u) = some (r, t) at ran
            unfold Decode_Legacy_1_Opcode_21 at ran
            rw [specM_bind_run _ _ add, specM_bind_run_error _ _ mem] at ran
            cases ran
            exact (view (fun b h => ne b (by cases h; rfl))).trans same
          · change some ((Decode_Legacy_1_Opcode_23 ip ctx).run u) = some (r, t) at ran
            unfold Decode_Legacy_1_Opcode_23 at ran
            rw [specM_bind_run _ _ add, specM_bind_run_error _ _ mem] at ran
            cases ran
            exact (view (fun b h => ne b (by cases h; rfl))).trans same
        | ok byte =>
          have control := view (notEnded_ok byte)
          have input := fields (KeepsReady.notEnded_ok byte)
          have vMode := in64BitMode_run_of_cs_lma_eq (s := u) (t := v)
            (congrArg KeepsReady.ReadyView.cs input) (congrArg (fun x : KeepsReady.ReadyView => x.efer.LMA) input)
          rw [readMode] at vMode
          rcases dr with rfl | rfl
          · change some ((Decode_Legacy_1_Opcode_21 ip ctx).run u) = some (r, t) at ran
            unfold Decode_Legacy_1_Opcode_21 at ran
            rw [specM_bind_run _ _ add, specM_bind_run _ _ mem, specM_bind_run _ _ vMode] at ran
            have ht : v = t := congrArg Prod.snd (Option.some.inj ran)
            exact ht ▸ control.trans same
          · change some ((Decode_Legacy_1_Opcode_23 ip ctx).run u) = some (r, t) at ran
            unfold Decode_Legacy_1_Opcode_23 at ran
            rw [specM_bind_run _ _ add, specM_bind_run _ _ mem, specM_bind_run _ _ vMode] at ran
            have ht : v = t := congrArg Prod.snd (Option.some.inj ran)
            exact ht ▸ control.trans same
    · rcases msr with rfl | rfl
      · change some ((Decode_Legacy_1_Opcode_30 ip ctx).run u) = some (r, t) at ran
        unfold Decode_Legacy_1_Opcode_30 at ran
        rw [specM_bind_run _ _ readMode] at ran
        have ht : u = t := congrArg Prod.snd (Option.some.inj ran)
        exact ht ▸ same
      · change some ((Decode_Legacy_1_Opcode_32 ip ctx).run u) = some (r, t) at ran
        unfold Decode_Legacy_1_Opcode_32 at ran
        rw [specM_bind_run _ _ readMode] at ran
        have ht : u = t := congrArg Prod.snd (Option.some.inj ran)
        exact ht ▸ same

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
