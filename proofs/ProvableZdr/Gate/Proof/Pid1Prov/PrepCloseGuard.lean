import ProvableZdr.Gate.Proof.Pid1Prov.ConfigArrival
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSites

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.Prov Receive X86 X86.UserProcess X86Proofs

/-- The preparation state for each actual earlier edge. -/
def PreparationHistory (h : List Edge) : Prop :=
  ∀ {pre e tail}, h = pre ++ e :: tail → Launch.PrepInv pre e.before

/-- The only relative jump into the XOR would require a negative input-writer fd.
The physically preceding JMP skips the XOR. Neither instruction can enter it. -/
theorem noPrepXor_of_table {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) : ¬ parentAt s 0x4036a8 := by
  intro here
  obtain ⟨pre,e,idle,v,i,split,before,choice,on,run,dst,_,arrival⟩ :=
    lastBranch inv src.extra.transfers src.prefixMachine (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) here
  have actual (ext : e.after.external = e.before.external) : e.after.RIP = 0x4036a8 := by
    have on' : Control.selected e.after := by simpa only [Control.selected,ext] using on
    obtain ⟨ctx,visible,ip⟩ := dst
    cases Option.some.inj ((Control.activeContext on'.1 on'.2).symm.trans visible)
    exact ip
  rcases arrival with adjacent | direct
  · change previousStart 0x4036a8 = some e.before.RIP.toNat at adjacent
    rw [show previousStart 0x4036a8 = some 0x4036a3 by decide +kernel] at adjacent
    have ip : e.before.RIP = 0x4036a3 := BitVec.toNat_inj.mp (Option.some.inj adjacent).symm
    let form := JumpForm.jmp32 0x558
    obtain ⟨_,ext,_,jump⟩ := jumpForm_step_exact form before.endpoint.refined.machine on
      (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) run
    change e.after.RIP = form.target e.before.RIP at jump
    rw [actual ext,ip] at jump
    exact (by decide : (0x4036a8 : BitVec 64) ≠ form.target 0x4036a3) jump
  · change e.before.RIP.toNat ∈ gateDirectSources 0x4036a8 at direct
    rw [show gateDirectSources 0x4036a8 = [0x403403] by decide +kernel] at direct
    have ip : e.before.RIP = 0x403403 := BitVec.toNat_inj.mp (List.mem_singleton.mp direct)
    have flag := (prepJoinChecks_of_table (stages split) on).2 ip
    let form := JumpForm.jcc32 8 0x29f
    obtain ⟨_,ext,_,jump⟩ := jumpForm_step_exact form before.endpoint.refined.machine on
      (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) run
    have clear : condHolds 8 (StatusFlags.ofRFLAGS e.before.RFLAGS) = false := flag
    change e.after.RIP = (if condHolds 8 _ then form.target e.before.RIP else _) at jump
    rw [actual ext,clear,ip] at jump
    exact (by decide : (0x4036a8 : BitVec 64) ≠ 0x403409) jump

end ProvableZdr.Gate.Proof.Pid1Prov
