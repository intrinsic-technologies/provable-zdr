import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadControl
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadBranches
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadRestore
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadOctet
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadOutput
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadSlice
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadSliceGuards

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables condHolds_2 condHolds_3 condHolds_4 condHolds_5 condHolds_7)

def Arrived (E : Env) (s : KernelState) : Prop := ∃ p : HPos, p.holds E s

theorem reached_next {E p x y i es} (n : Next E p x y i es) : Arrived E y := ⟨p, n.2.2⟩

def widePCs : List (BitVec 64) := [0x405f56, 0x405f58, 0x405f5a, 0x405f88, 0x405f8b, 0x405f8e, 0x405f91, 0x405f95, 0x405fc1, 0x405fc4, 0x405fc8, 0x405fcb, 0x405fd0, 0x405fd3]

/-- The instruction steps converting a returned slice into its big-endian value. -/
def WideSteps : Prop :=
  ∀ {E : Env} {h g x y w i es p}, E.Ok → Invariant installed h x w → Control.selected x →
    Control.MachineControl g y → Engine.step P x (.run i) = .next y es →
    p.pc ∈ widePCs → HPos.holds E p x → Arrived E y

theorem advance (wide : WideSteps) {E : Env} {h g x y w i es p} (ok : E.Ok)
    (inv : Invariant installed h x w) (sel : Control.selected x) (my : Control.MachineControl g y)
    (step : Engine.step P x (.run i) = .next y es) (ordinary : regular x.RIP.toNat = true)
    (src : HPos.holds E p x) : Arrived E y := by
  cases p with
  | e70 => apply reached_next; apply s_e70 <;> assumption
  | e72 => apply reached_next; apply s_e72 <;> assumption
  | e74 => apply reached_next; apply s_e74 <;> assumption
  | e75 => apply reached_next; apply s_e75 <;> assumption
  | e79 => apply reached_next; apply s_e79 <;> assumption
  | e7d => apply reached_next; apply s_e7d <;> assumption
  | e81 => apply reached_next; apply s_e81 <;> assumption
  | e84 =>
    rcases s_e84 ok inv sel my step src with ⟨_, n⟩ | ⟨_, n⟩ <;> exact reached_next n
  | e8a => apply reached_next; apply s_e8a <;> assumption
  | e8d => apply reached_next; apply s_e8d <;> assumption
  | e92 => apply reached_next; apply s_e92 <;> assumption
  | e96 => apply reached_next; apply s_e96 <;> assumption
  | e9a => apply reached_next; apply s_e9a <;> assumption
  | e9d => apply reached_next; apply s_e9d <;> assumption
  | ea0 => apply reached_next; apply s_ea0 <;> assumption
  | ea4 => apply reached_next; apply s_ea4 <;> assumption
  | ea7 =>
    rcases s_ea7 inv sel step src with n | n <;> exact reached_next n
  | ea9 => apply reached_next; apply s_ea9 <;> assumption
  | eac =>
    rcases s_eac inv sel step src with n | n <;> exact reached_next n
  | eb2 => apply reached_next; apply s_eb2 <;> assumption
  | eb6 =>
    rcases s_eb6 inv sel step src with n | n <;> exact reached_next n
  | eb8 => apply reached_next; apply s_eb8 <;> assumption
  | ebc => apply reached_next; apply s_ebc <;> assumption
  | ebf => apply reached_next; apply s_ebf <;> assumption
  | ec3 => apply reached_next; apply s_ec3 <;> assumption
  | ec5 => apply reached_next; apply s_ec5 <;> assumption
  | ec9 => apply reached_next; apply s_ec9 <;> assumption
  | ecb =>
    rcases s_ecb inv sel step src with n | n <;> exact reached_next n
  | ed1 => apply reached_next; apply s_ed1 <;> assumption
  | ed5 => apply reached_next; apply s_ed5 <;> assumption
  | ed9 => apply reached_next; apply s_ed9 <;> assumption
  | edb => apply reached_next; apply s_edb <;> assumption
  | ee0 => apply reached_next; apply s_ee0 <;> assumption
  | ee4 => apply reached_next; apply s_ee4 <;> assumption
  | ee8 => apply reached_next; apply s_ee8 <;> assumption
  | eec =>
    rcases s_eec inv sel step src with n | n <;> exact reached_next n
  | ef2 =>
    rcases s_ef2 inv sel step src with n | ⟨t, n⟩ <;> exact reached_next n
  | efa => apply reached_next; apply s_efa <;> assumption
  | efd =>
    rcases s_efd inv sel step src with n | n <;> exact reached_next n
  | eff => apply reached_next; apply s_eff <;> assumption
  | f04 => apply reached_next; apply s_f04 <;> assumption
  | f08 => apply reached_next; apply s_f08 <;> assumption
  | f0c => apply reached_next; apply s_f0c <;> assumption
  | f10 =>
    rcases s_f10 inv sel step src with n | n <;> exact reached_next n
  | f12 => apply reached_next; apply s_f12 <;> assumption
  | f16 => apply reached_next; apply s_f16 <;> assumption
  | f1c => apply reached_next; apply s_f1c <;> assumption
  | f1e => apply reached_next; apply s_f1e <;> assumption
  | f22 => apply reached_next; apply s_f22 <;> assumption
  | l0 t => apply reached_next; apply s_l0 <;> assumption
  | l1 t => apply reached_next; apply s_l1 <;> assumption
  | l2 t => apply reached_next; apply s_l2 <;> assumption
  | l3 t => apply reached_next; apply s_l3 <;> assumption
  | lc t => cases t <;> simp only [src.1] at ordinary <;> contradiction
  | a0 t => apply reached_next; apply s_a0 <;> assumption
  | a1 t => apply reached_next; apply s_a1 <;> assumption
  | a2 t =>
    rcases s_a2 inv sel step t src with n | n <;> exact reached_next n
  | a3 t => apply reached_next; apply s_a3 <;> assumption
  | a4 t => apply reached_next; apply s_a4 <;> assumption
  | a5 t => apply reached_next; apply s_a5 <;> assumption
  | f56 => exact wide ok inv sel my step (by decide) src
  | f58 => exact wide ok inv sel my step (by decide) src
  | f5a => exact wide ok inv sel my step (by decide) src
  | f5f => apply reached_next; apply s_f5f <;> assumption
  | f88 => exact wide ok inv sel my step (by decide) src
  | f8b => exact wide ok inv sel my step (by decide) src
  | f8e => exact wide ok inv sel my step (by decide) src
  | f91 => exact wide ok inv sel my step (by decide) src
  | f95 => exact wide ok inv sel my step (by decide) src
  | f98 => apply reached_next; apply s_f98 <;> assumption
  | fc1 => exact wide ok inv sel my step (by decide) src
  | fc4 => exact wide ok inv sel my step (by decide) src
  | fc8 => exact wide ok inv sel my step (by decide) src
  | fcb => exact wide ok inv sel my step (by decide) src
  | fd0 => exact wide ok inv sel my step (by decide) src
  | fd3 => exact wide ok inv sel my step (by decide) src
  | fd7 => apply reached_next; apply s_fd7 <;> assumption
  | fdd => apply reached_next; apply s_fdd <;> assumption
  | fe1 => apply reached_next; apply s_fe1 <;> assumption
  | fe3 => apply reached_next; apply s_fe3 <;> assumption
  | fe5 => apply reached_next; apply s_fe5 <;> assumption
  | fe9 => apply reached_next; apply s_fe9 <;> assumption
  | fea => apply reached_next; apply s_fea <;> assumption
  | fec => apply reached_next; apply s_fec <;> assumption
  | fee => simp only [src.1] at ordinary; contradiction
  | fef => apply reached_next; apply s_fef <;> assumption
  | ff4 => apply reached_next; apply s_ff4 <;> assumption
  | ff7 => apply reached_next; apply s_ff7 <;> assumption
  | ffb => apply reached_next; apply s_ffb <;> assumption

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
