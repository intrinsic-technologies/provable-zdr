import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadWalk
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TakeSteps

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

/-- Every saved position reads only registers, flags and PID 1's bytes. -/
theorem HPos.holds_of_view {E : Env} {p : HPos} {x y : KernelState}
    (view : SameProcessView x y) (src : p.holds E x) : p.holds E y := by
  have snap := Take.snap_of_view view
  have ip : y.RIP = x.RIP := congrArg Take.Snap.rip snap
  have regs : y.regValue = x.regValue := congrArg Take.Snap.reg snap
  have flags : fl y = fl x := congrArg Take.Snap.flags snap
  have mem : Control.gateByte y = Control.gateByte x := congrArg Take.Snap.mem snap
  obtain ⟨pc, c, facts⟩ := src
  refine ⟨ip.trans pc, ⟨by rw [regs, c.rsi], by rw [regs, c.rbp], by rw [regs, c.r12],
    by rw [regs, c.r13], ?_⟩, ?_⟩
  · unfold Mem; rw [mem]; exact c.mem
  · cases p <;> simpa only [HPos.facts, Body, Slots, PosAt, AttestWord, Entry, Er, Scan, OkPreL,
      OkPre, OkSt, Res, Long, SomeAt, After, TakeOut, flags, regs, mem] using facts

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
