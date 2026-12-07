import ProvableZdr.Llama2c.Musl.Stdio.WriteNormal

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img

noncomputable abbrev sizeSite (remain raw : Ptr) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  if remain=raw then block 5 Fn.__stdio_write.b5 v m s else block 14 Fn.__stdio_write.b14 v m s
noncomputable abbrev signSite (raw : Ptr) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  if raw.toInt<0 then block 7 Fn.__stdio_write.b7 v m s else block 15 Fn.__stdio_write.b15 v m s

theorem sizeTest {c address n remain v} (m : KernelData) (s : List (Frame KernelData))
    (live : Loop c address n remain v) :
    ∃ w, StepsLe image 2 (block 13 Fn.__stdio_write.b13 v m s) (sizeSite remain (word v 0) w m s) ∧
      Loop c address n remain w ∧ word w 0=word v 0 := by
  have go : ∃ w, (block 13 Fn.__stdio_write.b13 v m s).blockStep image=.next (sizeSite remain (word v 0) w m s) ∧
      Loop c address n remain w ∧ word w 0=word v 0 := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b13_eval]
    have r : Value.get 64 v[14]=remain := live.remaining
    simp only [r,cmpSpec_ZF,beq_iff_eq]
    by_cases eq : remain=word v 0
    all_goals
      unfold word at eq
      simp only [sizeSite,word,eq,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
        Fn.__stdio_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨live.sp,live.n32,live.n64,live.nr,live.iov,by first | exact live.remaining | exact live.remaining.trans eq,live.owner,live.controls⟩,rfl⟩
  obtain ⟨w,step,reg,val⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (Fn.__stdio_write.counts 13).length≤2),reg,val⟩

theorem signTest {c address n remain v} (m : KernelData) (s : List (Frame KernelData))
    (live : Loop c address n remain v) :
    ∃ w, StepsLe image 2 (block 14 Fn.__stdio_write.b14 v m s) (signSite (word v 0) w m s) ∧
      Loop c address n remain w ∧ word w 0=word v 0 := by
  have go : ∃ w, (block 14 Fn.__stdio_write.b14 v m s).blockStep image=.next (signSite (word v 0) w m s) ∧
      Loop c address n remain w ∧ word w 0=word v 0 := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b14_eval]
    simp only [BitVec.and_self,Refine.testFlags_SF,BitVec.msb_eq_toInt,decide_eq_true_eq]
    by_cases neg : (word v 0).toInt<0
    all_goals
      unfold word at neg
      simp only [signSite,word,neg,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
        Fn.__stdio_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨live.sp,live.n32,live.n64,live.nr,live.iov,live.remaining,live.owner,live.controls⟩,rfl⟩
  obtain ⟨w,step,reg,val⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (Fn.__stdio_write.counts 14).length≤2),reg,val⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
