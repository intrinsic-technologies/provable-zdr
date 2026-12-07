import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupReturns
import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupTests

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open X86.UserProcess X86.Helpers Kept Kept.RegRows.R4011a0P06 Pid1Prov Pid1OpenSites.NoChild

private abbrev nonnegative (s : KernelState) := (s.regValue .rax).msb = false
private abbrev signClear (s : KernelState) := (StatusFlags.ofRFLAGS s.RFLAGS).SF = false

private theorem signAfterTest {p target : BitVec 64} (old : AtTest p nonnegative)
    (test : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = p →
      Engine.step P s (.run i) = .next u es → KernelTables s u ∧
        (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb)
    (ok : BackOK target.toNat := by decide +kernel) (one : preds target.toNat = [p.toNat] := by decide +kernel) :
    AtTest target signClear := by
  intro h s w inv sel pc
  apply clearBack inv sel pc ok signClear (flagView (·.SF = false))
  intro pre t v i u es _ before on _ mem ran
  have ip := pred1 mem one
  obtain ⟨tables,flag⟩ := test before on ip ran
  exact ⟨tables,fun _ q => old before on ip (flag.symm.trans q)⟩

private theorem firstSign : AtTest 0x402c21 signClear := by
  have ret : AtTest 0x402c1b nonnegative := fun inv sel pc good =>
    pipeCont .inputPipe (Or.inl rfl) atFirstPipe inv sel pc rfl good
  intro h0 s0 w0
  refine signAfterTest (target := 0x402c21) (p := 0x402c1e) (keepReg 0x402c1b .rax (·.msb = false)
    (keeps_fast F4011a0P06.row402c1b reg402c1b .rax (by decide)) ret) ?_
  intro h s w i u es inv on ip ran
  obtain ⟨eff,_,ext⟩ := F4011a0P06.row402c1e.step inv.endpoint.refined.machine on ip ran
  exact ⟨by unfold KernelTables; rw [ext],(Launch.testFlags_self_s_z_o (u := u) (v := s.regValue .rax) eff.flags).1⟩

theorem atSecondPipe : AtPC 0x402c2e :=
  nextPC (p := 0x402c27) (fallthrough (target := 0x402c27) 8 0xa84 firstSign)

private theorem secondSign : AtTest 0x402c36 signClear := by
  have ret : AtTest 0x402c33 nonnegative := fun inv sel pc good =>
    pipeCont .outputPipe (Or.inr (Or.inl rfl)) atSecondPipe inv sel pc rfl good
  intro h0 s0 w0
  refine signAfterTest (target := 0x402c36) ret ?_
  intro h s w i u es inv on ip ran
  obtain ⟨eff,_,ext⟩ := F4011a0P06.row402c33.step inv.endpoint.refined.machine on ip ran
  exact ⟨by unfold KernelTables; rw [ext],(Launch.testFlags_self_s_z_o (u := u) (v := s.regValue .rax) eff.flags).1⟩

theorem atThirdPipe : AtPC 0x402c3f :=
  nextPC (p := 0x402c3c) (fallthrough (target := 0x402c3c) 8 0xa6f secondSign)

private theorem thirdSign : AtTest 0x402c47 signClear := by
  have ret : AtTest 0x402c44 nonnegative := fun inv sel pc good =>
    pipeCont .statusPipe (Or.inr (Or.inr rfl)) atThirdPipe inv sel pc rfl good
  intro h0 s0 w0
  refine signAfterTest (target := 0x402c47) ret ?_
  intro h s w i u es inv on ip ran
  obtain ⟨eff,_,ext⟩ := F4011a0P06.row402c44.step inv.endpoint.refined.machine on ip ran
  exact ⟨by unfold KernelTables; rw [ext],(Launch.testFlags_self_s_z_o (u := u) (v := s.regValue .rax) eff.flags).1⟩

/-- All three allocation results have passed their signed checks. -/
theorem afterPipes : AtPC 0x402c4d :=
  fallthrough (target := 0x402c4d) 8 0xa5e thirdSign

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
