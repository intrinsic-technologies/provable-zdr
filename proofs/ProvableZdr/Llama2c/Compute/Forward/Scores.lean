import ProvableZdr.Llama2c.Compute.Forward.Attention
import ProvableZdr.Llama2c.Musl.Libm.Scratch
import ProvableZdr.Llama2c.Img.Evals61
import ProvableZdr.Llama2c.Img.Evals62

namespace ProvableZdr.Llama2c.Compute.Forward.Scores
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward

set_option maxRecDepth 16000

def atBlock (j : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"forward",j,0,⟨v,body,m⟩,[]⟩

/-- The score reduction advances RAX. All other GPRs and MXCSR control bits survive. -/
structure Registers (v w : Regs) : Prop where
  saved : Keep v w
  cx : w[1] = v[1]
  dx : w[2] = v[2]
  si : w[6] = v[6]
  di : w[7] = v[7]
  r8 : w[8] = v[8]
  r9 : w[9] = v[9]
  r10 : w[10] = v[10]
  r11 : w[11] = v[11]
  headSize : w[25] = v[25]
  df : w[22] = v[22]

theorem Registers.trans {a b c} (p : Registers a b) (q : Registers b c) : Registers a c :=
  ⟨p.saved.trans q.saved,q.cx.trans p.cx,q.dx.trans p.dx,q.si.trans p.si,q.di.trans p.di,
    q.r8.trans p.r8,q.r9.trans p.r9,q.r10.trans p.r10,q.r11.trans p.r11,q.headSize.trans p.headSize,q.df.trans p.df⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem four {m : KernelData} (v : Regs) (q : Readable m (word v 6 + word v 0) 16)
    (k : Readable m (word v 1 + word v 0) 16) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 15 (atBlock 52 (b52 π) v m)
      (if word v 2 ≠ word v 0 + 16 then atBlock 52 (b52 π) w m else atBlock 53 (b53 π) w m) ∧
      word w 0 = word v 0 + 16 ∧ Registers v w := by
  change Readable m (Value.get 64 v[6] + Value.get 64 v[0]) 16 at q
  change Readable m (Value.get 64 v[1] + Value.get 64 v[0]) 16 at k
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have br : ((!(cmpSpec (Value.get 64 v[2]) (Value.get 64 v[0] + 16)).ZF) = true) ↔
      word v 2 ≠ word v 0 + 16 := by rw [cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne]; rfl
  have run : ∃ w, (atBlock 52 (b52 π) v m).blockStep img =
      .next (if word v 2 ≠ word v 0 + 16 then atBlock 52 (b52 π) w m else atBlock 53 (b53 π) w m) ∧
      word w 0 = word v 0 + 16 ∧ Registers v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b52_eval]
    extract_lets
    simp only [q,k,mx,↓reduceIte,propext br]
    by_cases repeatLoop : word v 2 ≠ word v 0 + 16
    all_goals
      first | simp only [ite_eq_left repeatLoop] | simp only [ite_eq_right repeatLoop]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_, ?advance, ?_, ?_⟩
      case advance => rfl
      · rfl
      · exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 52).length ≤ 15),rest⟩

private theorem reduceHead {m : KernelData} (v : Regs) (first : word v 0 = 0) (ending : word v 2 = 512)
    (query : Readable m (word v 6) 512) (key : Readable m (word v 1) 512) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 480 (atBlock 52 (b52 π) v m) (atBlock 53 (b53 π) w m) ∧ Registers v w := by
  have loop (remaining : Nat) (positive : 0 < remaining) (i : Nat) (sum : i + remaining = 32)
      (u : Regs) (offset : word u 0 = BitVec.ofNat 64 (16*i)) (endReg : word u 2 = 512)
      (qb : word u 6 = word v 6) (kb : word u 1 = word v 1) (masks : MxcsrMasked u) :
      ∃ w, StepsLe img (15*remaining) (atBlock 52 (b52 π) u m) (atBlock 53 (b53 π) w m) ∧ Registers u w := by
    induction remaining generalizing i u with
    | zero => omega
    | succ n ih =>
      have limits : Fits (16*i) 16 512 := ⟨by decide,by omega⟩
      obtain ⟨w, move, inc, regs⟩ := four lookup u (by rw [qb,offset]; exact limits.read query)
        (by rw [kb,offset]; exact limits.read key) masks
      have nextIdx : word u 0 + 16 = BitVec.ofNat 64 (16*(i+1)) := by
        rw [offset,Nat.mul_add,BitVec.ofNat_add]; rfl
      cases n with
      | zero =>
        have last : i = 31 := by omega
        subst i
        have eq : word u 2 = word u 0 + 16 := endReg.trans nextIdx.symm
        rw [ite_eq_right (not_not_intro eq)] at move
        exact ⟨w,move,regs⟩
      | succ n =>
        have neq : word u 2 ≠ word u 0 + 16 := by
          rw [endReg,nextIdx]
          intro eq
          have hn := congrArg BitVec.toNat eq
          change 512 = HMod.hMod (16*(i+1)) (2^64 : Nat) at hn
          omega
        rw [ite_eq_left neq] at move
        obtain ⟨z,tail,frame⟩ := ih (by omega) (i+1) (by omega) w (inc.trans nextIdx)
          ((congrArg (Value.get 64) regs.dx).trans endReg) ((congrArg (Value.get 64) regs.si).trans qb)
          ((congrArg (Value.get 64) regs.cx).trans kb) (MxcsrMasked.of_saved regs.saved.2.2.2.2.2.2.2 masks)
        exact ⟨z,(move.trans tail).mono (by omega),regs.trans frame⟩
  exact loop 32 (by decide) 0 rfl v first ending rfl rfl mx

private theorem skipScalarTail {m : KernelData} (v : Regs) (head : word v 3 = 128) :
    ∃ w, StepsLe img 4 (atBlock 53 (b53 π) v m) (atBlock 57 (b57 π) w m) ∧ Registers v w := by
  change Value.get 64 v[3] = 128 at head
  have cond : (testFlags (BitVec.setWidth 8 (128 : BitVec 64) &&& 3)).ZF.getD false = true := by decide
  have run : ∃ w, (atBlock 53 (b53 π) v m).blockStep img = .next (atBlock 57 (b57 π) w m) ∧ Registers v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b53_eval]
    simp only [head,cond,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?advance,?_⟩
    case advance => rfl
    exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,move,rest⟩ := run
  exact ⟨w,StepsLe.blockAt lookup move (by decide : max 1 (counts 53).length ≤ 4),rest⟩

/-- Reduce the dot product of two readable 128-float slices.
    XMM2 carries the head size across the reduction into the square root. -/
theorem dotBuffers {m : KernelData} (v : Regs) (first : word v 0=0) (ending : word v 2=512)
    (size : word v 3=128) (mx : MxcsrMasked v) (query : Readable m (word v 6) 512) (key : Readable m (word v 1) 512) :
    ∃ w, StepsLe img 484 (atBlock 52 (b52 π) v m) (atBlock 57 (b57 π) w m) ∧ Registers v w := by
  obtain ⟨u,accum,regs⟩ := reduceHead lookup v first ending query key mx
  obtain ⟨w,finish,more⟩ := skipScalarTail lookup (m:=m) u ((congrArg (Value.get 64) regs.saved.1).trans size)
  exact ⟨w,accum.trans finish,regs.trans more⟩

/-- The forward attention score reads one 128-float query head and one key head from a previous
cache row. It bypasses the scalar tail and makes no writes or syscalls. -/
theorem dot {m : KernelData} (v : Regs) {qbase kbase : BitVec 64} {layer pos time head : Nat}
    (l : layer < Spec.Llama2c.releaseConfig.nLayers) (p : pos < Spec.Llama2c.nSteps)
    (t : time ≤ pos) (h : head < Spec.Llama2c.releaseConfig.nHeads)
    (q : Readable m qbase (4*Attention.kvDim)) (k : Readable m kbase Attention.cacheBytes)
    (qp : word v 6 = qbase + BitVec.ofNat 64 (Attention.headOffset head))
    (kp : word v 1 = kbase + BitVec.ofNat 64 (Attention.rowOffset layer time + Attention.headOffset head))
    (first : word v 0 = 0) (ending : word v 2 = 512) (size : word v 3 = 128) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 484 (atBlock 52 (b52 π) v m) (atBlock 57 (b57 π) w m) ∧ Registers v w := by
  exact dotBuffers lookup v first ending size mx (by rw [qp]; exact (Attention.headInRow h).read q)
    (by rw [kp]; exact (Attention.cachedHead l p t h).read k)

end ProvableZdr.Llama2c.Compute.Forward.Scores
