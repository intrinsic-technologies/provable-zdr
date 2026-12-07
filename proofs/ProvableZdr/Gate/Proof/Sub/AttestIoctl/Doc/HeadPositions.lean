import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadAdvance

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

private def positions : List HPos :=
  [
    .e70, .e72, .e74, .e75, .e79, .e7d, .e81, .e84, .e8a, .e8d, .e92,
    .e96, .e9a, .e9d, .ea0, .ea4, .ea7, .ea9, .eac, .eb2, .eb6, .eb8,
    .ebc, .ebf, .ec3, .ec5, .ec9, .ecb, .ed1, .ed5, .ed9, .edb, .ee0,
    .ee4, .ee8, .eec, .ef2, .efa, .efd, .eff, .f04, .f08, .f0c, .f10,
    .f12, .f16, .f1c, .f1e, .f22, .l0 .k2, .l0 .k4, .l0 .k8, .l1 .k2, .l1 .k4, .l1 .k8,
    .l2 .k2, .l2 .k4, .l2 .k8, .l3 .k2, .l3 .k4, .l3 .k8, .lc .k2, .lc .k4, .lc .k8, .a0 .k2, .a0 .k4,
    .a0 .k8, .a1 .k2, .a1 .k4, .a1 .k8, .a2 .k2, .a2 .k4, .a2 .k8, .a3 .k2, .a3 .k4, .a3 .k8, .a4 .k2,
    .a4 .k4, .a4 .k8, .a5 .k2, .a5 .k4, .a5 .k8, .f56, .f58, .f5a, .f5f, .f88, .f8b,
    .f8e, .f91, .f95, .f98, .fc1, .fc4, .fc8, .fcb, .fd0, .fd3, .fd7,
    .fdd, .fe1, .fe3, .fe5, .fe9, .fea, .fec, .fee, .fef, .ff4, .ff7,
    .ffb]

private def locate (pc : BitVec 64) : Option HPos := positions.find? (fun p => p.pc == pc)

private theorem at_position (p : HPos) : locate p.pc = some p := by
  cases p <;> (try cases ‹TS›) <;> rfl

theorem HPos.pc_injective {p q : HPos} (eq : p.pc = q.pc) : p = q :=
  Option.some.inj ((at_position p).symm.trans ((congrArg locate eq).trans (at_position q)))

theorem at_return {E s} (a : Arrived E s) (pc : s.RIP.toNat = 0x405fee) : HPos.fee.holds E s := by
  obtain ⟨p, facts⟩ := a
  have eq := HPos.pc_injective (q := .fee) (facts.1.symm.trans (BitVec.eq_of_toNat_eq pc))
  exact eq ▸ facts

theorem at_take_call {E s} (a : Arrived E s) (t : TS) (pc : s.RIP = t.call) : (HPos.lc t).holds E s := by
  obtain ⟨p, facts⟩ := a
  have eq := HPos.pc_injective (q := .lc t) (facts.1.symm.trans pc)
  exact eq ▸ facts

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
