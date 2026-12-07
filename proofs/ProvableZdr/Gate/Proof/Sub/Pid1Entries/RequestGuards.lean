import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestPrefixHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestRegisters
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestNonce

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser X86 X86Proofs Census CallSetup CryptoBridge Sub.Kept

private theorem kind_step {j a h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = prefixPath.pc j) (old : Fields j a s) (run : Engine.step P s (.run i) = .next u es)
    (at_ : 1 ≤ j+1 ∧ j+1 ≤ 3 ∨ j+1 = 10) : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = a.finish := by
  have cases_ : j = 0 ∨ j = 9 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases_ with rfl | rfl | rfl | rfl
  · have fl := (F4011a0P00.row4011c7.step inv.endpoint.refined.machine sel ip run).1.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) (6 : BitVec 32)).ZF at fl
    have reg : s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat := old.regs .tag (by decide) (by decide)
    rw [fl,Sub.Pid1OpenSites.Launch.Start.cmp_zf,reg,Input.kind]
    cases a.finish <;> decide
  · have fl := (F4011a0P00.row4011f5.step inv.endpoint.refined.machine sel ip run).1.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rdx).setWidth 32) (6 : BitVec 32)).ZF at fl
    have reg : s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat := old.regs .tag (by decide) (by decide)
    rw [fl,Sub.Pid1OpenSites.Launch.Start.cmp_zf,reg,Input.kind]
    cases a.finish <;> decide
  · have fl : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS :=
      (F4011a0P00.row4011ca.step inv.endpoint.refined.machine sel ip run).1.agrees.agree .flags (of_decide_eq_true rfl) rfl
    exact fl ▸ old.kindZF (.inl ⟨by decide, by decide⟩)
  · have fl : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS :=
      (F4011a0P00.row4011d1.step inv.endpoint.refined.machine sel ip run).1.agrees.agree .flags (of_decide_eq_true rfl) rfl
    exact fl ▸ old.kindZF (.inl ⟨by decide, by decide⟩)

private theorem advance (j : Fin prefixPath.steps) : PrefixStep Fields j := by
  intro a h s w i u es v inv sel ip mat old run invU selU
  obtain ⟨low, high⟩ := nonce_step j inv sel ip old run invU selU
  refine ⟨registers_step j inv sel ip mat old run, kind_step inv sel ip old run, ?_, ?_, low, high⟩
  · intro chk accepted
    rcases j with ⟨j,bound⟩
    change j+1 = 7 at chk
    obtain rfl : j = 6 := by omega
    change Fields 6 a s at old
    have z := (F4011a0P00.row4011e6.step inv.endpoint.refined.machine sel ip run).1.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec
      (memLoad s.external (s.regValue .rbx + (0x3080 : BitVec 32).signExtend 64) 64) (s.regValue .rsi)).ZF at z
    have rbx : s.regValue .rbx = 0x44e040 := old.regs .base (by decide) (by decide)
    have rsi : s.regValue .rsi = a.swapped := old.regs .swapped (by decide) (by decide)
    rw [z,Sub.Pid1OpenSites.Launch.Start.cmp_zf,rbx,rsi,
      show (0x44e040 : BitVec 64) + (0x3080 : BitVec 32).signExtend 64 = 0x4510c0 by decide,
      mat.prefixWord inv sel accepted]
    simp
  · intro chk
    rcases j with ⟨j,bound⟩
    change j+1 = 18 at chk
    obtain rfl : j = 17 := by omega
    change Fields 17 a s at old
    have cf := (F4011a0P00.row40121f.step inv.endpoint.refined.machine sel ip run).1.flags.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .r15).toNat < 16) at cf
    have r15 : s.regValue .r15 = a.lengthWord := old.regs .length (by decide) (by decide)
    rw [cf,r15,Input.lengthWord]
    cases a.finish <;> decide

theorem atPrefix (j : Fin (prefixPath.steps+1)) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (ip : s.RIP = prefixPath.pc j) (ch : chain <+: callSites h) :
    ∃ a, Material a h s ∧ Fields j a s :=
  prefixField Fields Fields.initial Fields.quiet advance inv sel ip (by have := j.isLt; omega) ch

/-- A taken counter mismatch rejects the frame that supplied the measured comparison. -/
theorem counterFailure {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = 0x4011ed) (ch : chain <+: callSites h) (taken : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true) :
    ∃ next, (monAt installed h).session.phase = .sending fail next := by
  obtain ⟨a, mat, fields⟩ := atPrefix ⟨7,by decide⟩ inv sel ip ch
  cases ok : a.accepted with
  | false => exact ⟨_,mat.refused ok⟩
  | true =>
    change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = true at taken
    rw [fields.counterZF rfl ok] at taken
    contradiction

/-- The two record sizes leave 19 and 1040 ciphertext bytes, respectively. -/
theorem enoughCiphertext {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP = 0x401223) (ch : chain <+: callSites h) : condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
  obtain ⟨_,_,fields⟩ := atPrefix ⟨18,by decide⟩ inv sel ip ch
  exact fields.lengthCF rfl

end ProvableZdr.Gate.Proof.Pid1Entries.Request
