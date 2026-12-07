import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Machine

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.powf
set_option maxRecDepth 18000

def argument (j : Nat) : BitVec 128 := movsLoadSpec 32 (exponentBits j)
private def twiceBits (j : Nat) : BitVec 64 :=
  let b := (movdSpec 32 32 (argument j)).setWidth 64
  ((b+b).setWidth 32).setWidth 64
private def key (j : Nat) : BitVec 64 := ((twiceBits j-1).setWidth 32).setWidth 64
private def special (j : Nat) : Bool :=
  let flags := cmpSpec ((key j).setWidth 32) 4278190078
  !(flags.CF || flags.ZF)
private theorem branches : (List.range 64).all (fun j => special j == (j == 0)) = true := by decide +kernel

structure Inputs (j : Nat) (v : Regs) : Prop where
  base : Value.get 128 v[23] = movsLoadSpec 32 (0x461c4000 : BitVec 32)
  exponent : Value.get 128 v[24] = argument j

private structure AtTest (j : Nat) (v : Regs) : Prop where
  base : Value.get 64 v[0] = 0x461c4000
  doubled : Value.get 64 v[1] = twiceBits j
  test : Value.get 64 v[6] = key j
  exponent : Value.get 128 v[26] = argument j

private theorem enter (v : Regs) (m : KernelData) {j : Nat} (p : Inputs j v) :
    ∃ w, StepsLe Img.image 8 (atBlock 0 (b0 Img.place_powf) v m) (atBlock 1 (b1 Img.place_powf) w m) ∧
      Keep v w ∧ AtTest j w := by
  obtain ⟨w,step,keep,state⟩ : ∃ w, (atBlock 0 (b0 Img.place_powf) v m).blockStep Img.image =
      .next (atBlock 1 (b1 Img.place_powf) w m) ∧ Keep v w ∧ AtTest j w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b0_eval,p.base,p.exponent]
    have br : (!( (cmpSpec (BitVec.setWidth 32 (BitVec.setWidth 64 (movdSpec 32 32
        (movsLoadSpec 32 (0x461c4000 : BitVec 32))) - 8388608)) 2130706431).CF ||
        (cmpSpec (BitVec.setWidth 32 (BitVec.setWidth 64 (movdSpec 32 32
        (movsLoadSpec 32 (0x461c4000 : BitVec 32))) - 8388608)) 2130706431).ZF)) = false := by decide
    simp only [br,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_,?_⟩
    case move => rfl
    · scalar_keep_regs v
    · exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨w,StepsLe.blockAt lookup step (by decide),keep,state⟩

def start (j : Nat) : State2 := ⟨0x461c4000,0,argument j⟩

theorem normalEntry (v : Regs) (m : KernelData) {j : Nat} (p : Inputs j v) (lo : 0 < j) (hi : j < 64) :
    ∃ w, StepsLe Img.image 11 (atBlock 0 (b0 Img.place_powf) v m) (atBlock 2 (b2 Img.place_powf) w m) ∧
      Keep v w ∧ state2 w = start j := by
  obtain ⟨u,first,kept,pre⟩ := enter v m p
  have branch : special j = false := by
    have h := beq_iff_eq.mp (List.all_eq_true.mp branches j (List.mem_range.mpr hi))
    exact h.trans (beq_eq_false_iff_ne.mpr (by omega))
  obtain ⟨w,step,keep,state⟩ : ∃ w, (atBlock 1 (b1 Img.place_powf) u m).blockStep Img.image =
      .next (atBlock 2 (b2 Img.place_powf) w m) ∧ Keep u w ∧ state2 w = start j := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b1_eval,pre.test]
    unfold special at branch
    simp only [branch,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_,?_⟩
    case move => rfl
    · scalar_keep_regs u
    · change State2.mk (Value.get 64 u[0]) 0 (Value.get 128 u[26]) = _
      rw [pre.base,pre.exponent]; rfl
  exact ⟨w,first.trans (StepsLe.blockAt lookup step (by decide : max 1 (counts 1).length ≤ 3)),kept.trans keep,state⟩

/-- The zero exponent follows the two integer tests to the load of exactly 1.0f. -/
theorem zeroRun (v : Regs) (m : KernelData) (p : Inputs 0 v) (coeff : Coefficients m) (ret : (Call.mk v m).Returnable) :
    ∃ o, ExecWithin Img.image 17 (atBlock 0 (b0 Img.place_powf) v m) o ∧
      (Call.mk v m).Returns o ∧ o.store = m ∧ movdSpec 32 32 (Value.get 128 o.values[23]) = 0x3f800000 := by
  obtain ⟨u,entry,keepU,pre⟩ := enter v m p
  obtain ⟨a,step1,keepA,base,doubled⟩ : ∃ a, (atBlock 1 (b1 Img.place_powf) u m).blockStep Img.image =
      .next (atBlock 18 (b18 Img.place_powf) a m) ∧ Keep u a ∧ Value.get 64 a[0] = 0x461c4000 ∧ Value.get 64 a[1] = 0 := by
    unfold atBlock
    have br : special 0 = true := by decide
    unfold special at br
    rw [Thread.blockStep_enter lookup,b1_eval,pre.test]
    simp only [br,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_,?_,?_⟩
    case move => rfl
    · scalar_keep_regs u
    · exact pre.base
    · exact pre.doubled
  obtain ⟨b,step18,keepB,zero⟩ : ∃ b, (atBlock 18 (b18 Img.place_powf) a m).blockStep Img.image =
      .next (atBlock 19 (b19 Img.place_powf) b m) ∧ Keep a b ∧ Value.get 64 b[1] = 0 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b18_eval,base]
    have br : (cmpSpec ((0x461c4000 : BitVec 64).setWidth 32) 1065353216).ZF = false := by decide
    simp only [br,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_,?_⟩
    case move => rfl
    · scalar_keep_regs a
    · exact doubled
  obtain ⟨c,step19,keepC⟩ : ∃ c, (atBlock 19 (b19 Img.place_powf) b m).blockStep Img.image =
      .next (atBlock 40 (b40 Img.place_powf) c m) ∧ Keep b c := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b19_eval,zero]
    have br : (testFlags (((0 : BitVec 64).setWidth 32) &&& ((0 : BitVec 64).setWidth 32))).ZF.getD false = true := by decide
    simp only [br,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    scalar_keep_regs b
  have kept := ((keepU.trans keepA).trans keepB).trans keepC
  have r : Readable m (Value.get 64 c[4]) 8 ∧ (memLoad m (Value.get 64 c[4]) 64).toNat < Memory.userLimit := by
    rw [kept.2.1]; exact ret
  have one := coeff 0x41375c 4 (by decide) (by decide)
  have value : memLoad m 0x41375c 32 = 0x3f800000 := one.2.trans (by decide +kernel : rom 0x41375c 32 = 0x3f800000)
  obtain ⟨o,done,abi,mem,bits⟩ : ∃ o, (atBlock 40 (b40 Img.place_powf) c m).blockStep Img.image = .done o ∧
      (Call.mk v m).Returns o ∧ o.store = m ∧ movdSpec 32 32 (Value.get 128 o.values[23]) = 0x3f800000 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b40_eval,link21]
    simp only [one.1,r.1,r.2,and_self,value,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?move,?_,?_,?_⟩
    case move => rfl
    · exact (leaf_returns (c := ⟨v,m⟩) (o := _) kept rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1
    · rfl
    · rfl
  have run := entry.trans (StepsLe.blockAt lookup step1 (by decide : max 1 (counts 1).length ≤ 3))
  have next := run.trans (StepsLe.blockAt lookup step18 (by decide : max 1 (counts 18).length ≤ 2))
  have last := next.trans (StepsLe.blockAt lookup step19 (by decide : max 1 (counts 19).length ≤ 2))
  exact ⟨o,last.exec (ExecWithin.doneAt lookup done (by decide : (counts 40).length ≤ 2)),abi,mem,bits⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
