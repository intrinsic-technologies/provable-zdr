import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupBack

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open X86.UserProcess X86.Helpers Kept Pid1Prov Pid1OpenSites.NoChild

abbrev AtTest (pc : BitVec 64) (valid : KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = pc → valid s → ActiveSetupPassed h

theorem keepReg {target : BitVec 64} (p : BitVec 64) (r : Syntax.Reg) (valid : BitVec 64 → Prop)
    (keep : KeepsReg p r) (old : AtTest p (fun s => valid (s.regValue r)))
    (ok : BackOK target.toNat := by decide +kernel) (one : preds target.toNat = [p.toNat] := by decide +kernel) :
    AtTest target (fun s => valid (s.regValue r)) := by
  intro h s w inv sel pc
  apply clearBack inv sel pc ok (fun t => valid (t.regValue r)) (regView r valid)
  intro pre t v i u es _ before on _ mem ran
  have ip := pred1 mem one
  obtain ⟨tab,kept⟩ := keep before on ip ran
  exact ⟨tab,fun _ q => old before on ip (by change valid (t.regValue r); rwa [←kept])⟩

/-- A fall-through at a measured long conditional branch carries its untaken condition. -/
theorem fallthrough {target p : BitVec 64} (cc : BitVec 4) (disp : BitVec 32)
    (old : AtTest p (fun t => condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS) = false))
    (ok : BackOK target.toNat := by decide +kernel) (one : preds target.toNat = [p.toNat] := by decide +kernel)
    (low : 0x400000 ≤ p.toNat := by decide) (high : p.toNat < 0x407000 := by decide)
    (chk : (JumpForm.jcc32 cc disp).check p = true := by decide +kernel)
    (frames : gateKeepsFrames p.toNat = true := by decide +kernel)
    (distinct : target ≠ (JumpForm.jcc32 cc disp).target p := by decide) : AtPC target.toNat := by
  intro h s w inv sel pc
  apply clearBack inv sel (BitVec.eq_of_toNat_eq pc) ok (fun _ => True) (fun _ _ => trivial) _ trivial
  intro pre t v i u es _ before on _ mem ran
  have ip := pred1 mem one
  obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step cc disp before.endpoint.refined.machine on ip low high chk frames ran
  refine ⟨by unfold KernelTables; rw [ext],fun atNext _ => ?_⟩
  rcases dest with ⟨_,taken⟩ | ⟨off,_⟩
  · exact (distinct (atNext.symm.trans taken)).elim
  · exact old before on ip off

theorem nextPC {p target : Nat} (old : AtPC p)
    (one : Pid1FdSources.incomingOnly target [p] = true := by decide +kernel)
    (notRet : Coverage.syscallRows.all (fun z => z.1 + 2 != target) = true := by decide +kernel)
    (keep : gateKeepsFrames p = true := by decide +kernel) : AtPC target := by
  intro h s w inv on pc
  exact previous inv on pc one notRet keep (fun prior on ip _ => old prior on ip)

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
