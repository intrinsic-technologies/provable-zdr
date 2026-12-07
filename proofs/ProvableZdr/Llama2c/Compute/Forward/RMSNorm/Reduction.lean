import ProvableZdr.Llama2c.Compute.Forward.RMSNorm
import ProvableZdr.Llama2c.Img.Evals49

namespace ProvableZdr.Llama2c.Compute.Forward.RMSNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

noncomputable def Phase.setup (p : Phase) (π : Placement) := match p with
  | .attention => atBlock 7 (b7 π) | .ffn => atBlock 113 (b113 π) | .finalNorm => atBlock 190 (b190 π)

noncomputable def Phase.reduced (p : Phase) (π : Placement) := match p with
  | .attention => atBlock 13 (b13 π) | .ffn => atBlock 173 (b173 π) | .finalNorm => atBlock 216 (b216 π)

/-- The layer FFN keeps the width in R12. The other tail tests read it at RSP+92. -/
def Phase.tailDim (p : Phase) (v : Regs) (m : KernelData) : Prop := match p with
  | .ffn => word v 12 = 4096
  | _ => Readable m (word v 4+92) 4 ∧ memLoad m (word v 4+92) 32 = 4096

structure Live (v w : Regs) : Prop where
  kept : Keep v w
  cx : w[1] = v[1]
  r8 : w[8] = v[8]
  r9 : w[9] = v[9]
  r10 : w[10] = v[10]
  r11 : w[11] = v[11]
  xmm3 : w[26] = v[26]

private theorem Live.trans {v w z} (a : Live v w) (b : Live w z) : Live v z :=
  ⟨a.kept.trans b.kept,b.cx.trans a.cx,b.r8.trans a.r8,b.r9.trans a.r9,b.r10.trans a.r10,
    b.r11.trans a.r11,b.xmm3.trans a.xmm3⟩

private theorem Live.ofStable {p v w} (s : Stable p v w) : Live v w :=
  ⟨s.kept,s.cx,s.r8,s.r9,s.r10,s.r11,s.divisor⟩

private theorem tailKept {p : Phase} {v w m} (h : p.tailDim v m) (r : Live v w) : p.tailDim w m := by
  have sp : word w 4 = word v 4 := congrArg (Value.get 64) r.kept.2.1
  have dim : word w 12 = word v 12 := congrArg (Value.get 64) r.kept.2.2.2.1
  cases p <;> simp only [Phase.tailDim,sp,dim] at * <;> exact h

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem beginScan (p : Phase) {v : Regs} {m} (dim : p.tailDim v m)
    (finalWidth : p = .finalNorm → word v 0 = 4096) :
    ∃ w, StepsLe img 16 (p.setup π v m) (p.atHeader π w m) ∧
      p.ptr w = word v 14 ∧ p.stop w = word v 14+16384 ∧ Live v w := by
  have move : ∃ w, (p.setup π v m).blockStep img = .next (p.atHeader π w m) ∧
      p.ptr w = word v 14 ∧ p.stop w = word v 14+16384 ∧ Live v w := by
    cases p
    all_goals
      simp only [Phase.setup,Phase.atHeader,Phase.header,Phase.ptr,Phase.stop,atBlock]
      simp only [Phase.tailDim,word] at dim
      try obtain ⟨rd,val⟩ := dim
      try (have width := finalWidth rfl; simp only [word] at width)
      rw [Thread.blockStep_enter lookup]
      first | rw [b7_eval] | rw [b113_eval] | rw [b190_eval]
      first
      | simp only [rd,val,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      | simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?go,?_,?_,?_⟩
      case go => rfl
      · rfl
      · first
        | (have _ := width; change (BitVec.setWidth 64 ((Value.get 64 v[0]).setWidth 32 >>> 2) <<< 4) + word v 14 = _; rw [width]; exact BitVec.add_comm ..)
        | (have _ := val; change (16384 : BitVec 64) + word v 14 = _; exact BitVec.add_comm ..)
        | (change (BitVec.setWidth 64 ((Value.get 64 v[12]).setWidth 32 >>> 2) <<< 4) + word v 14 = _; rw [dim]; exact BitVec.add_comm ..)
      · exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,go,rest⟩ := move
  cases p with
  | attention => exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 7).length ≤ 16),rest⟩
  | ffn => exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 113).length ≤ 16),rest⟩
  | finalNorm => exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 190).length ≤ 16),rest⟩

private theorem skipTail (p : Phase) {v : Regs} {m} (dim : p.tailDim v m) :
    ∃ w, StepsLe img 8 (p.after π v m) (p.reduced π w m) ∧ Live v w := by
  have move : ∃ w, (p.after π v m).blockStep img = .next (p.reduced π w m) ∧ Live v w := by
    cases p
    all_goals
      simp only [Phase.reduced,Phase.after,Phase.header,atBlock]
      simp only [Phase.tailDim,word] at dim
      try obtain ⟨rd,val⟩ := dim
      rw [Thread.blockStep_enter lookup]
      first | rw [b9_eval] | rw [b115_eval] | rw [b192_eval]
      first
      | simp only [rd,val,↓reduceIte]
      | simp only [dim]
      simp only [show (testFlags ((BitVec.setWidth 8 (4096 : BitVec 32)) &&& 3)).ZF.getD false = true by decide,
        show (testFlags ((BitVec.setWidth 8 (4096 : BitVec 64)) &&& 3)).ZF.getD false = true by decide,
        show (andFlags ((4096 : BitVec 32) &&& 3)).ZF.getD false = true by decide,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?go,?_⟩
      case go => rfl
      exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,go,rest⟩ := move
  cases p with
  | attention => exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 9).length ≤ 8),rest⟩
  | ffn => exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 115).length ≤ 8),rest⟩
  | finalNorm => exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 192).length ≤ 8),rest⟩

/-- Initialize the accumulator and end pointer, run the full reduction, and take
    the release's no-tail branch before the divisor and epsilon operations. -/
theorem reduce (p : Phase) {v : Regs} {m} (dim : p.tailDim v m)
    (finalWidth : p = .finalNorm → word v 0 = 4096) (mx : MxcsrMasked v)
    (read : Readable m (word v 14) 16384) :
    ∃ w, StepsLe img 25624 (p.setup π v m) (p.reduced π w m) ∧ Live v w := by
  obtain ⟨a,setup,ptr,stop,l⟩ := beginScan lookup p dim finalWidth
  obtain ⟨b,go,_,stable⟩ := scan lookup p (ptr.symm ▸ read)
    (MxcsrMasked.of_saved l.kept.2.2.2.2.2.2.2 mx) (by rw [ptr,stop])
  have live := l.trans (Live.ofStable stable)
  obtain ⟨w,tail,endRegs⟩ := skipTail lookup p (tailKept dim live)
  exact ⟨w,((setup.trans go).trans tail).mono (by decide),live.trans endRegs⟩

end ProvableZdr.Llama2c.Compute.Forward.RMSNorm
