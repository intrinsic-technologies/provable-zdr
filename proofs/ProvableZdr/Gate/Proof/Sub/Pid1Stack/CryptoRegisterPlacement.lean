import ProvableZdr.Gate.Proof.Sub.Kept.InCall
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoObjects
import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoSealParts

/-! # Output placement using the crypto register rows and the two pointer anchors -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Stack.ClaimsJCopy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs CallSetup Census
open Sub.Pid1Stack
open KfSigkill

private theorem regsAt_mk {s : KernelState} {c : Nat} {p : X86.Syntax.Reg} {a : Nat}
    {l : Option X86.Syntax.Reg} {m : Nat} (pc : s.RIP.toNat = c)
    (tab : outputRegs c = some (p, a, l, m)) (hp : (s.regValue p).toNat = a)
    (hl : ∀ r, l = some r → (s.regValue r).toNat ≤ m) : RegsAt s := by
  intro p' a' l' m' h'
  rw [pc, tab] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
  exact ⟨hp, hl⟩

private theorem regsAt_two {s : KernelState} {c : Nat} {p q : X86.Syntax.Reg} {a m : Nat}
    (pc : s.RIP.toNat = c) (tab : outputRegs c = some (p, a, some q, m))
    (R : (s.regValue p).toNat = a ∧ (s.regValue q).toNat ≤ m) : RegsAt s :=
  regsAt_mk pc tab R.1 (fun r hr => by cases hr; exact R.2)

private theorem regsAt_one {s : KernelState} {c : Nat} {p : X86.Syntax.Reg} {a m : Nat}
    (pc : s.RIP.toNat = c) (tab : outputRegs c = some (p, a, none, m))
    (R : (s.regValue p).toNat = a) : RegsAt s :=
  regsAt_mk pc tab R (fun r hr => by cases hr)

/-- The measured CALL selects which register rows supply its output bounds. -/
theorem regsAt_of_call {F : List Edge → KernelState → Prop} [CryptoHistory F]
    (rbx : CryptoRegs.RbxAnchorsFor F) (r15 : CryptoSeal.SealR15For F)
    {h w im e ret} (inv : Invariant installed h e.before w) (src : F h e.before)
    (call : CryptoCall im e ret) (ne : e.before.RIP ≠ 0x401547) : RegsAt e.before := by
  obtain ⟨s, d, u, es⟩ := e
  have active : Control.selected s := Sub.Kept.cryptoCall_selected call
  have mem := call.call
  dsimp only at mem
  have sealR8 : CryptoRegs.SealR8For F := CryptoSeal.sealR8_of r15
  simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  rcases mem with ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ |
    ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ |
    ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -, -⟩
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_401256 rbx inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_401319 rbx inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_401398 rbx inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact (ne (BitVec.toNat_inj.mp (by rw [p1]; rfl))).elim
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_40191a inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_401efb inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_402288 inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_402647 inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_one p1 rfl
      (CryptoRegs.regs_4034ee inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_4035f6 inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_one p1 rfl
      (CryptoRegs.regs_403fac inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_one p1 rfl
      (CryptoRegs.regs_40413d inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_one p1 rfl
      (CryptoRegs.regs_4042d7 inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_4043d8 inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_40484b inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_404a15 inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_404d4c inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_404f19 inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_4051b9 inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))
  · exact regsAt_two p1 rfl
      (CryptoRegs.regs_40659f sealR8 inv src active (BitVec.toNat_inj.mp (by rw [p1]; rfl)))

end ProvableZdr.Gate.Proof.Sub.Pid1Stack.ClaimsJCopy
