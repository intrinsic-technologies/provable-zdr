import ProvableZdr.Llama2c.Main.Flags
import ProvableZdr.Llama2c.Main.ScopedParser
import ProvableZdr.Llama2c.Main.Floating
import ProvableZdr.Llama2c.Img.Evals3

namespace ProvableZdr.Llama2c.Main
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

/-- The two-byte flag length returned by strlen enters the character test. -/
private theorem lengthTwo (v : Regs) (m : KernelData) (len : Value.get 64 v[0] = 2) :
    ∃ w, StepsLe Img.image 2 (block 7 (b7 Img.place_main) v m) (block 8 (b8 Img.place_main) w m) ∧ Keep v w ∧ FPKept v w := by
  obtain ⟨w,step,keep,fp⟩ : ∃ w, (block 7 (b7 Img.place_main) v m).blockStep Img.image =
      .next (block 8 (b8 Img.place_main) w m) ∧ Keep v w ∧ FPKept v w := by
    unfold block
    rw [Thread.blockStep_enter lookup,b7_eval,len]
    simp only [show (!(cmpSpec (2 : BitVec 64) 2).ZF) = false by decide,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_,?_⟩
    case move => rfl
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 7).length ≤ 2),keep,fp⟩

private theorem letterBound (f : Flag) :
    let c := cmpSpec ((f.letter.setWidth 32 - 105).setWidth 8) 17
    (!(c.CF || c.ZF)) = false := by cases f <;> decide +kernel

private theorem indexOf (f : Flag) (v : Regs) (m : KernelData)
    (read : Readable m (Value.get 64 v[14]+1) 1) (letter : memLoad m (Value.get 64 v[14]+1) 8 = f.letter) :
    ∃ w, StepsLe Img.image 4 (block 8 (b8 Img.place_main) v m) (block 9 (b9 Img.place_main) w m) ∧
      Value.get 64 w[0] = f.index ∧ Keep v w ∧ FPKept v w := by
  obtain ⟨w,step,index,keep,fp⟩ : ∃ w, (block 8 (b8 Img.place_main) v m).blockStep Img.image =
      .next (block 9 (b9 Img.place_main) w m) ∧ Value.get 64 w[0] = f.index ∧ Keep v w ∧ FPKept v w := by
    unfold block
    rw [Thread.blockStep_enter lookup,b8_eval,ite_eq_left read,letter]
    simp only [letterBound f,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_,?_,?_⟩
    case move => rfl
    · rfl
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 8).length ≤ 4),index,keep,fp⟩

/-- Starting at strlen's return, the next two blocks compute the release
letter's index. The loaded operand then satisfies the dispatch guard and
selects the declared target for that same letter. -/
theorem takeFlagScoped (f : Flag) (v : Regs) (m : KernelData) (len : Value.get 64 v[0] = 2)
    (read : Readable m (Value.get 64 v[14]+1) 1) (letter : memLoad m (Value.get 64 v[14]+1) 8 = f.letter)
    (table : Readable m f.address 8) (target : memLoad m f.address 64 = f.target) :
    ∃ w, ScopedLe Img.image flagFns 6 (block 7 (b7 Img.place_main) v m) (block 9 (b9 Img.place_main) w m) ∧
      Keep v w ∧ FPKept v w ∧ (Readable m (tableAddress w) 8 ∧ (loaded w m).toNat < Memory.userLimit) ∧
      ∀ {n} (args : Vector (Fin n) Reg.count),
      @List.lookup Nat _ (instBEqOfDecidableEq (α := Nat)) ((dialect (σ := KernelData) Img.image.code).key ⟨64,loaded w m⟩)
        (tableEdges Img.place_main code [41,52,40,38,36,34,32,31,10] args) = some ⟨.local f.label,args⟩ := by
  obtain ⟨u,lengthStep,saved,a⟩ := lengthTwo v m len
  have same := saved.2.2.2.2.2.1
  obtain ⟨w,indexStep,index,kept,b⟩ := indexOf f u m (same ▸ read) (same ▸ letter)
  have first := ScopedLe.ofBound (names:=flagFns) lengthStep lookup (by change 2≤max 1 (counts 7).length; decide)
    (by change "main"∈flagFns; decide)
  have second := ScopedLe.ofBound (names:=flagFns) indexStep lookup (by change 4≤max 1 (counts 8).length; decide)
    (by change "main"∈flagFns; decide)
  exact ⟨w,first.trans second,saved.trans kept,a.trans b,operandSelection _ m w f index table target⟩

theorem takeFlagFP (f : Flag) (v : Regs) (m : KernelData) (len : Value.get 64 v[0] = 2)
    (read : Readable m (Value.get 64 v[14]+1) 1) (letter : memLoad m (Value.get 64 v[14]+1) 8 = f.letter)
    (table : Readable m f.address 8) (target : memLoad m f.address 64 = f.target) :
    ∃ w, StepsLe Img.image 6 (block 7 (b7 Img.place_main) v m) (block 9 (b9 Img.place_main) w m) ∧
      Keep v w ∧ FPKept v w ∧ (Readable m (tableAddress w) 8 ∧ (loaded w m).toNat < Memory.userLimit) ∧
      ∀ {n} (args : Vector (Fin n) Reg.count),
      @List.lookup Nat _ (instBEqOfDecidableEq (α := Nat)) ((dialect (σ := KernelData) Img.image.code).key ⟨64,loaded w m⟩)
        (tableEdges Img.place_main code [41,52,40,38,36,34,32,31,10] args) = some ⟨.local f.label,args⟩ := by
  obtain ⟨w,run,keep,fp,rest⟩ := takeFlagScoped f v m len read letter table target
  exact ⟨w,run.steps,keep,fp,rest⟩

theorem takeFlag (f : Flag) (v : Regs) (m : KernelData) (len : Value.get 64 v[0] = 2)
    (read : Readable m (Value.get 64 v[14]+1) 1) (letter : memLoad m (Value.get 64 v[14]+1) 8 = f.letter)
    (table : Readable m f.address 8) (target : memLoad m f.address 64 = f.target) :
    ∃ w, StepsLe Img.image 6 (block 7 (b7 Img.place_main) v m) (block 9 (b9 Img.place_main) w m) ∧
      Keep v w ∧ (Readable m (tableAddress w) 8 ∧ (loaded w m).toNat < Memory.userLimit) ∧
      ∀ {n} (args : Vector (Fin n) Reg.count),
      @List.lookup Nat _ (instBEqOfDecidableEq (α := Nat)) ((dialect (σ := KernelData) Img.image.code).key ⟨64,loaded w m⟩)
        (tableEdges Img.place_main code [41,52,40,38,36,34,32,31,10] args) = some ⟨.local f.label,args⟩ := by
  obtain ⟨w,run,kept,_,selected⟩ := takeFlagFP f v m len read letter table target
  exact ⟨w,run,kept,selected⟩

/-- With the release seed in R13, main bypasses the clock call on the zero-seed branch. -/
theorem seeded (v : Regs) (m : KernelData) (seed : Value.get 64 v[13] = 1) :
    ∃ w, StepsLe Img.image 2 (block 12 (b12 Img.place_main) v m) (block 13 (b13 Img.place_main) w m) ∧ Keep v w := by
  obtain ⟨w,step,keep⟩ : ∃ w, (block 12 (b12 Img.place_main) v m).blockStep Img.image =
      .next (block 13 (b13 Img.place_main) w m) ∧ Keep v w := by
    unfold block
    rw [Thread.blockStep_enter lookup,b12_eval,seed]
    simp only [show (testFlags ((1 : BitVec 64) &&& 1)).ZF.getD false = false by decide,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 12).length ≤ 2),keep⟩

end ProvableZdr.Llama2c.Main
