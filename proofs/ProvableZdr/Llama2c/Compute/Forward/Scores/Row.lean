import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Img.Evals63

namespace ProvableZdr.Llama2c.Compute.Forward.Scores
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 24000

def query (v : Regs) (m : KernelData) := word v 15+memLoad m (word v 4+32) 64
def key (v : Regs) := word v 11+(word v 7 <<< 2)
def divisorBits (v : Regs) := (Value.get 128 v[25]).setWidth 32

structure Live (v w : Regs) : Prop where
  saved : Keep v w
  cacheIndex : w[7]=v[7]
  r8 : w[8]=v[8]
  r9 : w[9]=v[9]
  score : w[10]=v[10]
  cache : w[11]=v[11]
  divisor : w[25]=v[25]
  df : w[22]=v[22]

theorem Live.trans {v a w} (r : Live v a) (s : Live a w) : Live v w :=
  ⟨r.saved.trans s.saved,s.cacheIndex.trans r.cacheIndex,s.r8.trans r.r8,s.r9.trans r.r9,
    s.score.trans r.score,s.cache.trans r.cache,s.divisor.trans r.divisor,s.df.trans r.df⟩

private theorem sizeFlags (mx : BitVec 32) : ((ucomisFlags 32 mx 0 0x43000000).CF ||
    (ucomisFlags 32 mx 0 0x43000000).ZF) = true := by
  unfold ucomisFlags fpCompare fpCompareRun
  cases h : mxDaz mx <;> rfl'

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward"=some (ir π))
include lookup

private theorem setupRow {v : Regs} {m} (off : Readable m (word v 4+32) 8)
    (groups : Readable m (word v 4+44) 4) (size : memLoad m (word v 4+44) 32=32) :
    ∃ a, StepsLe img 12 (atBlock 51 (b51 π) v m) (atBlock 52 (b52 π) a m) ∧
      word a 0=0 ∧ word a 1=key v ∧ word a 2=512 ∧ word a 6=query v m ∧ Live v a := by
  have move : ∃ a, (atBlock 51 (b51 π) v m).blockStep img = .next (atBlock 52 (b52 π) a m) ∧
      word a 0=0 ∧ word a 1=key v ∧ word a 2=512 ∧ word a 6=query v m ∧ Live v a := by
    simp only [word] at off groups size
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b51_eval]
    simp only [off,groups,size,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_,?_,?_,?_⟩
    case go => rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,go,rest⟩ := move
  exact ⟨a,StepsLe.blockAt lookup go (by decide : max 1 (counts 51).length ≤ 12),rest⟩

private theorem root {v : Regs} {m : KernelData} (mx : MxcsrMasked v) (size : divisorBits v=0x43000000) :
    ∃ w, StepsLe img 8 (atBlock 57 (b57 π) v m) (atBlock 59 (b59 π) w m) ∧ Live v w := by
  have flag := sizeFlags (Value.get 32 v[39])
  have go : ∃ a, (atBlock 57 (b57 π) v m).blockStep img = .next (atBlock 58 (b58 π) a m) ∧ Live v a := by
    change (Value.get 32 v[39]).extractLsb' 7 6=63 at mx
    unfold divisorBits at size
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b57_eval]
    simp only [mx,size,flag,Bool.not_true,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,step,va⟩ := go
  have next : ∃ w, (atBlock 58 (b58 π) a m).blockStep img = .next (atBlock 59 (b59 π) w m) ∧ Live a w := by
    have masks := MxcsrMasked.of_saved va.saved.2.2.2.2.2.2.2 mx
    change (Value.get 32 a[39]).extractLsb' 7 6=63 at masks
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b58_eval]
    extract_lets
    simp only [masks,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨by scalar_keep_regs a,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,advance,aw⟩ := next
  have one := StepsLe.blockAt lookup step (by decide : max 1 (counts 57).length ≤ 4)
  have two := StepsLe.blockAt lookup advance (by decide : max 1 (counts 58).length ≤ 4)
  exact ⟨w,one.trans two,va.trans aw⟩

/-- Execute one row from the pointer setup to the scaled-score store block.
    The release head dimension is 128. Its binary32 encoding in XMM2 ensures
    that the square root uses the inline instruction for every MXCSR DAZ mode. -/
theorem computeRow {v : Regs} {m} (stack : Readable m (word v 4) 48) (groups : memLoad m (word v 4+44) 32=32)
    (ints : word v 3=128) (size : divisorBits v=0x43000000) (mx : MxcsrMasked v)
    (q : Readable m (query v m) 512) (k : Readable m (key v) 512) :
    ∃ w, StepsLe img 504 (atBlock 51 (b51 π) v m) (atBlock 59 (b59 π) w m) ∧ Live v w := by
  obtain ⟨a,go,first,kp,ending,qp,va⟩ := setupRow lookup
    ((⟨by decide,by decide⟩ : Fits 32 8 48).read stack) ((⟨by decide,by decide⟩ : Fits 44 4 48).read stack) groups
  have mask := MxcsrMasked.of_saved va.saved.2.2.2.2.2.2.2 mx
  obtain ⟨b,body,r⟩ := dotBuffers lookup a first ending ((congrArg (Value.get 64) va.saved.1).trans ints) mask
    (qp.symm ▸ q) (kp.symm ▸ k)
  have vb := va.trans ⟨r.saved,r.di,r.r8,r.r9,r.r10,r.r11,r.headSize,r.df⟩
  have sz : divisorBits b=0x43000000 := by unfold divisorBits; rw [vb.divisor]; exact size
  obtain ⟨w,finish,bw⟩ := root lookup (MxcsrMasked.of_saved vb.saved.2.2.2.2.2.2.2 mx) sz
  exact ⟨w,((go.trans body).trans finish).mono (by omega),vb.trans bw⟩

end ProvableZdr.Llama2c.Compute.Forward.Scores
