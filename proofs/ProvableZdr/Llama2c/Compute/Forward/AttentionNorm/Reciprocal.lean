import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.Call
import ProvableZdr.Llama2c.Img.Evals51

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
private noncomputable abbrev img := Img.image
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

noncomputable def epsilon := π.pc code 139+8+(π.rel32 code 1).signExtend 64
noncomputable def one := π.pc code 145+8+(π.rel32 code 2).signExtend 64

structure Held (v w : Regs) : Prop where
  sp : word w 4=word v 4
  kept : CalleeSavedKept v w
  r8 : word w 8=word v 8
  r9 : (word w 9).setWidth 32=(word v 9).setWidth 32
  r10 : word w 10=word v 10
  r11 : (word w 11).setWidth 32=(word v 11).setWidth 32
  divisor : scalar w=scalar v

theorem Held.trans {v a b} (first : Held v a) (last : Held a b) : Held v b :=
  ⟨last.sp.trans first.sp,first.kept.trans last.kept,last.r8.trans first.r8,last.r9.trans first.r9,last.r10.trans first.r10,
    last.r11.trans first.r11,last.divisor.trans first.divisor⟩

private theorem slow {v m} (s : CallSpace m (word v 4)) (unit : Readable m one 4) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 17 (atBlock 230 (b230 π) v m) (atBlock 15 (b15 π) w n) ∧ Held v w ∧ KeptBytes m n (writes (word v 4)) := by
  obtain ⟨a,k,invoke,sp,kept,save,f⟩ := call s mx
  have read (i n : Nat) (fit : Fits i n 68) : Readable k (word a 4+BitVec.ofNat 64 i) n := by
    rw [sp]; exact f.readable (fit.read s.stack.read)
  have rd8 : Readable k (word a 4+8) 8 := read 8 8 ⟨by decide,by decide⟩
  have rd16 : Readable k (word a 4+16) 8 := read 16 8 ⟨by decide,by decide⟩
  have rd24 : Readable k (word a 4+24) 4 := read 24 4 ⟨by decide,by decide⟩
  have rd32 : Readable k (word a 4+32) 4 := read 32 4 ⟨by decide,by decide⟩
  have rd64 : Readable k (word a 4+64) 4 := read 64 4 ⟨by decide,by decide⟩
  have u : Readable k (π.pc code 1360+8+(π.rel32 code 46).signExtend 64) 4 := by
    rw [show π.pc code 1360+8+(π.rel32 code 46).signExtend 64=one by decide +kernel]; exact f.readable unit
  have mask := kept.masked mx
  change (Value.get 32 a[39]).extractLsb' 7 6=63 at mask
  have four {x : BitVec 32} : ((x.setWidth 64).setWidth 32)=x := by simp
  have low (x : BitVec 32) : (movsLoadSpec 32 x).setWidth 32=x := by simp [movsLoadSpec]
  have run : ∃ w, (atBlock 231 (b231 π) a k).blockStep img=.next (atBlock 15 (b15 π) w k) ∧ Held v w := by
    simp only [word] at rd8 rd16 rd24 rd32 rd64
    unfold atBlock; rw [Thread.blockStep_enter lookup,b231_eval]
    extract_lets
    simp only [rd8,rd16,rd24,rd32,rd64,u,mask,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    refine ⟨sp,kept.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls a⟩,?_,?_,?_,?_,?_⟩
    · change memLoad k (word a 4+16) 64=_; rw [sp]; exact save.eight
    · change ((memLoad k (word a 4+32) 32).setWidth 64).setWidth 32=_; rw [four,sp]; exact save.nine
    · change memLoad k (word a 4+8) 64=_; rw [sp]; exact save.ten
    · change ((memLoad k (word a 4+24) 32).setWidth 64).setWidth 32=_; rw [four,sp]; exact save.eleven
    · change (movsLoadSpec 32 (memLoad k (word a 4+64) 32)).setWidth 32=_; rw [low,sp]; exact save.divisor
  obtain ⟨w,back,live⟩ := run
  exact ⟨w,k,invoke.trans (StepsLe.blockAt lookup back (by decide : max 1 (counts 231).length≤8)),live,f⟩

/-- Both outcomes of the attention RMSnorm square-root test reach block 15.
    The slow branch restores the layer displacement and RMS divisor needed by
    the next QKV setup before performing the scalar division. -/
theorem reciprocal {v m} (s : CallSpace m (word v 4)) (eps : Readable m epsilon 4) (unit : Readable m one 4) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 23 (atBlock 13 (b13 π) v m) (atBlock 15 (b15 π) w n) ∧ Held v w ∧ KeptBytes m n (writes (word v 4)) := by
  have branch : ∃ a, ((atBlock 13 (b13 π) v m).blockStep img=.next (atBlock 14 (b14 π) a m) ∨
      (atBlock 13 (b13 π) v m).blockStep img=.next (atBlock 230 (b230 π) a m)) ∧ Held v a := by
    change (Value.get 32 v[39]).extractLsb' 7 6=63 at mx
    unfold epsilon at eps
    unfold atBlock; rw [Thread.blockStep_enter lookup,b13_eval]
    extract_lets
    simp only [eps,mx,↓reduceIte]
    split
    all_goals simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    · refine ⟨?_,Or.inr ?go,?_⟩
      case go => rfl
      exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls v⟩,rfl,rfl,rfl,rfl,rfl⟩
    · refine ⟨?_,Or.inl ?go,?_⟩
      case go => rfl
      exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls v⟩,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,br,r⟩ := branch
  have cost : max 1 (counts 13).length≤6 := by decide
  rcases br with normal|fallback
  · have masks := r.kept.masked mx
    have next : ∃ w, (atBlock 14 (b14 π) a m).blockStep img=.next (atBlock 15 (b15 π) w m) ∧ Held a w := by
      change (Value.get 32 a[39]).extractLsb' 7 6=63 at masks
      unfold one at unit; unfold atBlock; rw [Thread.blockStep_enter lookup,b14_eval]
      extract_lets
      simp only [unit,masks,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?go,?_⟩
      case go => rfl
      exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls a⟩,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨w,go,keep⟩ := next
    exact ⟨w,m,((StepsLe.blockAt lookup normal cost).trans (StepsLe.blockAt lookup go (by decide : max 1 (counts 14).length≤3))).mono (by decide),
      r.trans keep,KeptBytes.refl ..⟩
  · obtain ⟨w,n,run,keep,f⟩ := slow (r.sp.symm ▸ s) unit (r.kept.masked mx)
    exact ⟨w,n,(StepsLe.blockAt lookup fallback cost).trans run,r.trans keep,r.sp ▸ f⟩

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
