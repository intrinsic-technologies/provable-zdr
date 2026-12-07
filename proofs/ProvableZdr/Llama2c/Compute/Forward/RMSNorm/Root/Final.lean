import ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Root.Slow
import ProvableZdr.Llama2c.Compute.Forward.VectorLoops
import ProvableZdr.Llama2c.Img.Evals87
import ProvableZdr.Llama2c.Img.Evals88

namespace ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Root
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

noncomputable def epsilon := π.pc code 1295+8+(π.rel32 code 41).signExtend 64
noncomputable def fastOne := π.pc code 1185+8+(π.rel32 code 38).signExtend 64

theorem Post.trans {v a w} (first : Post v a) (next : Post a w) : Post v w :=
  ⟨next.sp.trans first.sp,first.regs.trans next.regs,next.bound⟩

private theorem selectRoot {v : Regs} {m} (read : Readable m epsilon 4) (mx : MxcsrMasked v) (bound : word v 9 = 4095) :
    ∃ a, (StepsLe Img.image 8 (atBlock 216 (b216 π) v m) (atBlock 196 (b196 π) a m) ∨
      StepsLe Img.image 8 (atBlock 216 (b216 π) v m) (atBlock 217 (b217 π) a m)) ∧ Post v a := by
  have move : ∃ a, ((atBlock 216 (b216 π) v m).blockStep Img.image = .next (atBlock 196 (b196 π) a m) ∨
      (atBlock 216 (b216 π) v m).blockStep Img.image = .next (atBlock 217 (b217 π) a m)) ∧ Post v a := by
    change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
    unfold epsilon at read
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b216_eval]
    extract_lets
    simp only [mx,read,↓reduceIte]
    split
    all_goals
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    · refine ⟨?_,Or.inl ?go,?_⟩
      case go => rfl
      exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls v⟩,bound⟩
    · refine ⟨?_,Or.inr ?go,?_⟩
      case go => rfl
      exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls v⟩,bound⟩
  obtain ⟨a,step,post⟩ := move
  have cost : max 1 (counts 216).length ≤ 8 := by decide
  exact ⟨a,step.imp (fun h => StepsLe.blockAt lookup h cost) (fun h => StepsLe.blockAt lookup h cost),post⟩

private theorem fast {v : Regs} {m} (read : Readable m fastOne 4) (mx : MxcsrMasked v) (bound : word v 9 = 4095) :
    ∃ w, StepsLe Img.image 6 (atBlock 196 (b196 π) v m) (atBlock 197 (b197 π) w m) ∧ Post v w := by
  have step : ∃ w, (atBlock 196 (b196 π) v m).blockStep Img.image = .next (atBlock 197 (b197 π) w m) ∧ Post v w := by
    change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
    unfold fastOne at read
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b196_eval]
    extract_lets
    simp only [mx,read,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls v⟩,bound⟩
  obtain ⟨w,go,post⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 196).length ≤ 6),post⟩

/-- Both outcomes of the unordered floating-point comparison reach the
    final weight-overlap test. The library branch also restores its spilled
    width word. -/
theorem reciprocal {v m} (s : Space m (word v 4)) (eps : Readable m epsilon 4)
    (one : Readable m fastOne 4) (mx : MxcsrMasked v) (bound : word v 9 = 4095) :
    ∃ w k, StepsLe Img.image 27 (atBlock 216 (b216 π) v m) (atBlock 197 (b197 π) w k) ∧
      Post v w ∧ KeptBytes m k (writes (word v 4)) := by
  obtain ⟨a,go,live⟩ := selectRoot eps mx bound
  rcases go with direct | lib
  · obtain ⟨w,end_,post⟩ := fast one (live.regs.masked mx) live.bound
    exact ⟨w,m,(direct.trans end_).mono (by decide),live.trans post,KeptBytes.refl ..⟩
  · obtain ⟨w,k,end_,post,frame⟩ := slow (live.sp.symm ▸ s) (live.regs.masked mx) live.bound
    exact ⟨w,k,(lib.trans end_).mono (by decide),live.trans post,live.sp ▸ frame⟩

/-- The frozen vectors are disjoint, so final normalization selects the
    four-float scaling loop for the 4,096-element model. -/
theorem pack {v : Regs} {m} (weights : Readable m (word v 3) 16384) (x : Readable m (word v 14) 16384)
    (apart : NumDisjoint (word v 3,16384) (word v 14,16384)) (bound : word v 9 = 4095) :
    ∃ w, StepsLe Img.image 12 (atBlock 197 (b197 π) v m) (atBlock 199 (b199 π) w m) ∧ Post v w := by
  have clear := VectorLoops.noOverlap (by decide : 16 ≤ 16384) weights.1 x.1 apart
  have first : ∃ a, (atBlock 197 (b197 π) v m).blockStep Img.image = .next (atBlock 198 (b198 π) a m) ∧ Post v a := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b197_eval]
    simp only [word] at clear
    simp only [clear,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,bound⟩
  obtain ⟨a,s1,p⟩ := first
  have next : ∃ w, (atBlock 198 (b198 π) a m).blockStep Img.image = .next (atBlock 199 (b199 π) w m) ∧ Post a w := by
    have size := p.bound
    simp only [word] at size
    have wide : ((cmpSpec ((4095 : BitVec 64).setWidth 32) 2).CF || (cmpSpec ((4095 : BitVec 64).setWidth 32) 2).ZF) = false := by decide
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b198_eval]
    simp only [size,wide,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,size⟩
  obtain ⟨w,s2,q⟩ := next
  have a1 := StepsLe.blockAt lookup s1 (by decide : max 1 (counts 197).length ≤ 8)
  have a2 := StepsLe.blockAt lookup s2 (by decide : max 1 (counts 198).length ≤ 4)
  exact ⟨w,(a1.trans a2).mono (by decide),p.trans q⟩

end ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Root
