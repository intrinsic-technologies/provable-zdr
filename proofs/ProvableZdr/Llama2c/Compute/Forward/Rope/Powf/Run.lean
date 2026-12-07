import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Entry
import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.LogStart
import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Products
import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.LogFinish
import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.ExpStart
import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.ExpFinish

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.powf
set_option maxRecDepth 60000
set_option maxHeartbeats 2000000

private theorem controls {v w : Regs} (k : Keep v w) (h : DefaultControl v) : DefaultControl w :=
  (congrArg Prod.snd k.2.2.2.2.2.2.2).trans h

private theorem masks {v w : Regs} (k : Keep v w) (h : MxcsrMasked v) : MxcsrMasked w :=
  h.of_saved k.2.2.2.2.2.2.2

private theorem retAt {v w : Regs} {m : KernelData} (k : Keep v w) (r : (Call.mk v m).Returnable) :
    (Call.mk w m).Returnable := by
  change Readable m (Value.get 64 w[4]) 8 ∧ (memLoad m (Value.get 64 w[4]) 64).toNat < Memory.userLimit
  rw [k.2.1]; exact r

private theorem returnsAt {v w : Regs} {m : KernelData} {o : CFG.Output Value KernelData Reg.count}
    (k : Keep v w) (r : (Call.mk w m).Returns o) : (Call.mk v m).Returns o := by
  obtain ⟨tag,sp,kept⟩ := r
  have saved : CalleeSavedKept v w := ⟨congrArg (Value.get 64) k.1,congrArg (Value.get 64) k.2.2.1,
    congrArg (Value.get 64) k.2.2.2.1,congrArg (Value.get 64) k.2.2.2.2.1,congrArg (Value.get 64) k.2.2.2.2.2.1,
    congrArg (Value.get 64) k.2.2.2.2.2.2.1,k.2.2.2.2.2.2.2⟩
  refine ⟨?_,?_,saved.trans kept⟩
  · change o.tag = some ⟨64,memLoad m (Value.get 64 v[4]) 64⟩
    rw [←k.2.1]; exact tag
  · change word o.values 4 = Value.get 64 v[4] + 8
    rw [←k.2.1]; exact sp

private theorem expIndex (s : State5) : (prepareExp s).rcx.toNat < 32 := by
  change (BitVec.setWidth 64 (_ &&& (31 : BitVec 32))).toNat < 32
  rw [BitVec.toNat_setWidth,BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le ..) Nat.and_le_right) (by decide : (31 : BitVec 32).toNat < 32)

private theorem expBounds {i : BitVec 64} (h : i.toNat < 32) :
    let a := (0x414700 : BitVec 64) + (i <<< 3)
    0x413000 ≤ a.toNat ∧ a.toNat+8 ≤ 0x415000 := by
  dsimp only
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change 0x413000 ≤ HMod.hMod (0x414700 + HMod.hMod (i.toNat*8) (2^64)) (2^64) ∧
    HMod.hMod (0x414700 + HMod.hMod (i.toNat*8) (2^64)) (2^64) + 8 ≤ 0x415000
  rw [Nat.mod_eq_of_lt (by omega : i.toNat * 8 < 2^64),Nat.mod_eq_of_lt (by omega : 0x414700+i.toNat*8 < 2^64)]
  omega

private def stage3 (j : Nat) := prepareLog (start j)
private def stage4 (j : Nat) := logProducts (stage3 j)
private def stage5 (j : Nat) := (logResult (stage4 j)).1
private def stage6 (j : Nat) := prepareExp (stage5 j)

private theorem index13 (j : Nat) : (stage3 j).rcx = 13 := by
  dsimp only [stage3,prepareLog,start]
  decide +kernel

private theorem logSmall (j : Nat) : (logResult (stage4 j)).2 = (normalPath j).2 := rfl
private theorem resultBits (j : Nat) : movdSpec 32 32 (result (stage6 j)) = (normalPath j).1 := rfl

/-- Execution of every normal polynomial block, including both indexed table reads and the
hardware return. The branch test is supplied by finite evaluation of the rotary exponents. -/
theorem normalRun (v : Regs) (m : KernelData) {j : Nat} (p : Inputs j v) (lo : 0 < j) (hi : j < 64)
    (coeff : Coefficients m) (ctrl : DefaultControl v) (mx : MxcsrMasked v) (ret : (Call.mk v m).Returnable)
    (small : (normalPath j).2 = false) :
    ∃ o, ExecWithin Img.image 117 (atBlock 0 (b0 Img.place_powf) v m) o ∧
      (Call.mk v m).Returns o ∧ o.store = m ∧ movdSpec 32 32 (Value.get 128 o.values[23]) = (normalPath j).1 := by
  obtain ⟨v2,s2,k2,r2⟩ := normalEntry v m p lo hi
  obtain ⟨v3,s3,k23,r3⟩ := logStart m coeff v2 (controls k2 ctrl) (masks k2 mx)
  rw [r2] at r3
  change state3 v3 = stage3 j at r3
  have k3 : Keep v v3 := k2.trans k23
  have idx : Value.get 64 v3[1] = 13 := (congrArg State3.rcx r3).trans (index13 j)
  have tab : Value.get 64 v3[6] = 0x413980 := congrArg State3.rsi r3
  obtain ⟨v4,s4,k34,r4⟩ := products m coeff v3 (controls k3 ctrl) (masks k3 mx)
    (by rw [idx,tab]; exact coeff _ 8 (by decide) (by decide))
    (by rw [idx,tab]; exact coeff _ 8 (by decide) (by decide))
  rw [r3] at r4
  change state4 v4 = stage4 j at r4
  have k4 : Keep v v4 := k3.trans k34
  obtain ⟨v5,s5,k45,r5⟩ := finishLog m coeff v4 (controls k4 ctrl) (masks k4 mx) (by rw [r4,logSmall]; exact small)
  rw [r4] at r5
  change state5 v5 = stage5 j at r5
  have k5 : Keep v v5 := k4.trans k45
  obtain ⟨v6,s6,k56,r6⟩ := startExp m coeff v5 (controls k5 ctrl) (masks k5 mx)
  have k6 : Keep v v6 := k5.trans k56
  have index : (Value.get 64 v6[1]).toNat < 32 := by
    change (state6 v6).rcx.toNat < 32
    rw [r6]; exact expIndex _
  have base : Value.get 64 v6[2] = 0x414700 := congrArg State6.rdx r6
  obtain ⟨o,done,abi,mem,reg⟩ := finishExp m coeff v6 (controls k6 ctrl) (masks k6 mx)
    (by rw [base]; exact coeff _ 8 (expBounds index).1 (expBounds index).2) (retAt k6 ret)
  rw [r5] at r6
  change state6 v6 = stage6 j at r6
  have run : ExecWithin Img.image (11 + (counts 2).length + (counts 3).length + (counts 4).length + (counts 5).length + (counts 6).length) (atBlock 0 (b0 Img.place_powf) v m) o := ((((s2.trans s3).trans s4).trans s5).trans s6).exec done
  refine ⟨o,run.mono (by decide),returnsAt k6 abi,mem,?_⟩
  rw [reg,r6,resultBits]

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
