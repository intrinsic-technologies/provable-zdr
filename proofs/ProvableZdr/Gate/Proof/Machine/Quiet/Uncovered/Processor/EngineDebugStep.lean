import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineFetchReady
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCpuDebug

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Runtime X86.Helpers X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem debugFrame (tsc : BitVec 64) (pf : Bool) (op : UInt8)
    (member : op = 0x21 ∨ op = 0x23) : UserEscapedFrame tsc pf op := by
  letI : Bindings := profBindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro ip ctx s u t r gd noRex same ready cpl long ne got run
  unfold Decode_Legacy_1 at run
  rw [ite_eq_right (fun h => Bool.false_ne_true (noRex.symm.trans h)),
    partialSpecM_liftTotal_bind_run _ _ got, partialSpecM_liftTotal_bind_run _ _ long] at run
  have ctl : Keeps (Mem_Fetch (σ := KernelData) (BitVec.add ip 1#64) 8) := by
    apply Thm.X86.Helpers.Mem_Fetch <;> engine_hooks tsc pf
  have gu := dr7_gd_of_ctlView same gd
  have keep := ctl u gu
  have fields := memFetch_ready tsc pf (BitVec.add ip 1#64) u gu
  have nextIP : (liftM (Std.Bits.Add_int (n := 64) ip 1) : SpecM X86.Exception KernelState _).run u =
      (.ok (BitVec.add ip 1#64), u) := rfl
  cases mem : (Mem_Fetch (BitVec.add ip 1#64) 8).run u with
  | mk fetched v =>
    rw [mem] at keep fields
    cases fetched with
    | error err =>
      rcases member with rfl | rfl
      · change some ((Decode_Legacy_1_Opcode_21 ip ctx).run u) = some (r, t) at run
        unfold Decode_Legacy_1_Opcode_21 at run
        rw [specM_bind_run _ _ nextIP, specM_bind_run_error _ _ mem] at run
        cases run
        exact (keep (fun b eq => ne b (by cases eq; rfl))).trans same
      · change some ((Decode_Legacy_1_Opcode_23 ip ctx).run u) = some (r, t) at run
        unfold Decode_Legacy_1_Opcode_23 at run
        rw [specM_bind_run _ _ nextIP, specM_bind_run_error _ _ mem] at run
        cases run
        exact (keep (fun b eq => ne b (by cases eq; rfl))).trans same

    | ok byte =>
      have equal := keep (notEnded_ok byte)
      have input := fields (KeepsReady.notEnded_ok byte)
      have readyV := (EngineCpu.cpuKept_of_ctlView equal).ready ready
      have cplV : v.CPL = 3 := (congrArg KeepsReady.ReadyView.cpl input).trans cpl
      have longV : In64BitMode v := long.of_cs_lma_eq (congrArg KeepsReady.ReadyView.cs input)
        (congrArg (fun x : KeepsReady.ReadyView => x.efer.LMA) input)
      have mode := LinuxUserProofs.Syscall.current_mode v readyV.cr0Value readyV.efer.lma
      have vmx : v.VMX_Operation_Mode = .Outside_VMX_Operation := by
        have valid := readyV.supported
        simp only [LinuxUser.Machine.Platform.supported, Bool.and_eq_true, beq_iff_eq] at valid
        exact valid.1.2
      rcases member with rfl | rfl
      · have selected : Select_Legacy_1_Opcode_21 ctx true byte = .ok 1 := rfl
        obtain ⟨info, fault⟩ := EngineCpu.mov_from_dr_fault v (BitVec.add ip 2#64) ctx
          (sliceInclusive byte 5 3) (sliceInclusive byte 2 0) cplV mode readyV.cr4Value vmx
        have arm : (Decode_Legacy_1_Opcode_21 ip ctx).run u = (.error (.raised (↑info : X86.Exception)), v) := by
          unfold Decode_Legacy_1_Opcode_21
          rw [specM_bind_run _ _ nextIP, specM_bind_run _ _ mem]
          decoder_select v longV readyV.features [] selected
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [specM_bind_run _ _ (show (liftM (Std.Bits.Add_int (n := 64) ip 2) : SpecM X86.Exception KernelState _).run v =
            (.ok (BitVec.add ip 2#64), v) from rfl), specM_bind_pure_unit_run]
          exact fault
        change some ((Decode_Legacy_1_Opcode_21 ip ctx).run u) = some (r, t) at run
        rw [arm] at run
        cases run
        exact equal.trans same
      · have selected : Select_Legacy_1_Opcode_23 ctx true byte = .ok 1 := rfl
        obtain ⟨info, fault⟩ := EngineCpu.mov_to_dr_fault v (BitVec.add ip 2#64) ctx
          (sliceInclusive byte 5 3) (sliceInclusive byte 2 0) cplV mode readyV.cr4Value vmx longV
        have arm : (Decode_Legacy_1_Opcode_23 ip ctx).run u = (.error (.raised (↑info : X86.Exception)), v) := by
          unfold Decode_Legacy_1_Opcode_23
          rw [specM_bind_run _ _ nextIP, specM_bind_run _ _ mem]
          decoder_select v longV readyV.features [] selected
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [specM_bind_run _ _ (show (liftM (Std.Bits.Add_int (n := 64) ip 2) : SpecM X86.Exception KernelState _).run v =
            (.ok (BitVec.add ip 2#64), v) from rfl), specM_bind_pure_unit_run]
          exact fault
        change some ((Decode_Legacy_1_Opcode_23 ip ctx).run u) = some (r, t) at run
        rw [arm] at run
        cases run
        exact equal.trans same

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
