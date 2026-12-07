import ProvableZdr.Llama2c.Compute.Forward.Softmax.Exponentials

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Maximum
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Exp (scoreAt)
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

structure Live (v w : Regs) : Prop where
  kept : Keep v w
  r9 : w[9] = v[9]

private theorem Live.trans {v w z} (a : Live v w) (b : Live w z) : Live v z :=
  ⟨a.kept.trans b.kept,b.r9.trans a.r9⟩

def base (v : Regs) (m : KernelData) := memLoad m (word v 4+64) 64

structure Input (v : Regs) (m : KernelData) (pos : Nat) : Prop where
  position : pos<512
  stack : Readable m (word v 4) 160
  count : memLoad m (word v 4+88) 32 = BitVec.ofNat 32 (pos+1)
  last : memLoad m (word v 4+152) 64 = BitVec.ofNat 64 (4*pos)
  scores : Readable m (base v m) (4*(pos+1))

private def single (pos : Nat) : Bool :=
  let flags := cmpSpec (BitVec.ofNat 32 (pos+1)) 1
  flags.ZF || (flags.SF != flags.OF)

private theorem single_iff {pos} (p : pos<512) : single pos = decide (pos=0) := by
  have all : ∀ i : Fin 512, single i.val = decide (i.val=0) := by decide +kernel
  exact all ⟨pos,p⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem start {v m pos} (p : Input v m pos) :
    ∃ a, StepsLe img 12 (atBlock 64 (b64 π) v m)
      (if pos=0 then atBlock 67 (b67 π) a m else atBlock 65 (b65 π) a m) ∧
      word a 0 = base v m ∧ Live v a := by
  have load : Readable m (Value.get 64 v[4]+64) 8 := (⟨by decide,by decide⟩ : Fits 64 8 160).read p.stack
  have cnt : Readable m (Value.get 64 v[4]+88) 4 := (⟨by decide,by decide⟩ : Fits 88 4 160).read p.stack
  have first : Readable m (memLoad m (Value.get 64 v[4]+64) 64) 4 := by
    have fit : Fits 0 4 (4*(pos+1)) := ⟨by decide,by omega⟩
    simpa [base,word] using fit.read p.scores
  have dim := p.count
  simp only [word] at dim
  have test := single_iff p.position
  dsimp only [single] at test
  have move : ∃ a, (atBlock 64 (b64 π) v m).blockStep img = .next
      (if pos=0 then atBlock 67 (b67 π) a m else atBlock 65 (b65 π) a m) ∧ word a 0 = base v m ∧ Live v a := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b64_eval]
    simp only [load,cnt,first,dim,test,↓reduceIte]
    by_cases zero : pos=0 <;> simp only [zero,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals
      refine ⟨?_,?go,?_,?_⟩
      case go => rfl
      · rfl
      · exact ⟨by scalar_keep_regs v,rfl⟩
  obtain ⟨a,go,rest⟩ := move
  exact ⟨a,StepsLe.blockAt lookup go (by decide : max 1 (counts 64).length ≤ 12),rest⟩

private theorem enterLoop {a v : Regs} {m pos} (p : Input v m pos) (live : Live v a) (first : word a 0 = base v m) :
    ∃ w, StepsLe img 7 (atBlock 65 (b65 π) a m) (atBlock 66 (b66 π) w m) ∧
      word w 0 = base v m ∧ word w 2 = scoreAt (base v m) pos ∧ Live a w := by
  have sp : word a 4 = word v 4 := congrArg (Value.get 64) live.kept.2.1
  have rd : Readable m (word a 4+152) 8 := by rw [sp]; exact (⟨by decide,by decide⟩ : Fits 152 8 160).read p.stack
  have move : ∃ w, (atBlock 65 (b65 π) a m).blockStep img = .next (atBlock 66 (b66 π) w m) ∧
      word w 0 = base v m ∧ word w 2 = scoreAt (base v m) pos ∧ Live a w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b65_eval]
    simp only [word] at rd
    simp only [rd,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_,?_,?_⟩
    case go => rfl
    · exact first
    · change word a 0 + memLoad m (word a 4+152) 64 = _
      rw [sp,first,p.last]; rfl
    · exact ⟨by scalar_keep_regs a,rfl⟩
  obtain ⟨w,go,rest⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 65).length ≤ 7),rest⟩

private theorem element {a : Regs} {m} (rd : Readable m (word a 0+4) 4) (mx : MxcsrMasked a) :
    ∃ b, StepsLe img 10 (atBlock 66 (b66 π) a m)
        (if word a 0+4=word a 2 then atBlock 67 (b67 π) b m else atBlock 66 (b66 π) b m) ∧
      word b 0 = word a 0+4 ∧ word b 2 = word a 2 ∧ Live a b := by
  have move : ∃ b, (atBlock 66 (b66 π) a m).blockStep img = .next
      (if word a 0+4=word a 2 then atBlock 67 (b67 π) b m else atBlock 66 (b66 π) b m) ∧
      word b 0 = word a 0+4 ∧ word b 2 = word a 2 ∧ Live a b := by
    change (Value.get 32 a[39]).extractLsb' 7 6 = 63 at mx
    by_cases eq : word a 0+4 = word a 2
    all_goals
      first
      | (have flag := eq_true eq; have rev := eq_true (Eq.symm eq))
      | (have flag := eq_false eq; have rev := eq_false (Ne.symm eq))
      simp only [word,atBlock] at rd flag rev ⊢
      rw [Thread.blockStep_enter lookup,b66_eval]
      extract_lets
      simp only [rd,mx,cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne,↓reduceIte]
      simp only [ne_eq,flag,rev,not_true_eq_false,not_false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?go,?_,?_,?_⟩
      case go => rfl
      · rfl
      · rfl
      · exact ⟨by scalar_keep_regs a,rfl⟩
  obtain ⟨b,go,rest⟩ := move
  exact ⟨b,StepsLe.blockAt lookup go (by decide : max 1 (counts 66).length ≤ 10),rest⟩

/-- Scan all pos+1 attention scores and reach the exponential setup. Position
    zero takes the singleton branch. The remaining positions execute exactly
    pos iterations of the maximum loop with no memory changes. -/
theorem run {v m pos} (p : Input v m pos) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img (19+10*pos) (atBlock 64 (b64 π) v m) (atBlock 67 (b67 π) w m) ∧ Live v w := by
  obtain ⟨a,entry,first,la⟩ := start lookup p
  by_cases zero : pos=0
  · rw [ite_eq_left zero] at entry
    exact ⟨a,entry.mono (by omega),la⟩
  rw [ite_eq_right zero] at entry
  obtain ⟨b,init,bx,limit,ab⟩ := enterLoop lookup p la first
  have loop (rem i : Nat) (positive : 0<rem) (total : i+rem=pos) (u : Regs) (live : Live v u)
      (cursor : word u 0 = scoreAt (base v m) i) (stop : word u 2 = scoreAt (base v m) pos) :
      ∃ w, StepsLe img (10*rem) (atBlock 66 (b66 π) u m) (atBlock 67 (b67 π) w m) ∧ Live v w := by
    induction rem generalizing i u with
    | zero => omega
    | succ r ih =>
      have next : word u 0+4 = scoreAt (base v m) (i+1) := by rw [cursor]; simp [scoreAt,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
      have fit : Fits (4*(i+1)) 4 (4*(pos+1)) := ⟨by decide,by omega⟩
      obtain ⟨z,go,inc,same,uz⟩ := element lookup (by rw [next]; exact fit.read p.scores)
        (MxcsrMasked.of_saved live.kept.2.2.2.2.2.2.2 mx)
      rw [next,stop] at go
      cases r with
      | zero =>
        have last : i+1=pos := by omega
        rw [last,ite_eq_left rfl] at go
        exact ⟨z,go,live.trans uz⟩
      | succ r =>
        have ne : scoreAt (base v m) (i+1) ≠ scoreAt (base v m) pos := by
          intro eq
          have offs := (BitVec.add_right_inj (base v m)).mp eq
          have h := congrArg BitVec.toNat offs
          simp only [BitVec.toNat_ofNat] at h
          have lim := p.position; omega
        rw [ite_eq_right ne] at go
        obtain ⟨w,tail,endRegs⟩ := ih (i+1) (by omega) (by omega) z (live.trans uz) (inc.trans next) (same.trans stop)
        exact ⟨w,(go.trans tail).mono (by omega),endRegs⟩
  obtain ⟨w,body,endRegs⟩ := loop pos 0 (by omega) (Nat.zero_add _) b (la.trans ab) (by simpa [scoreAt] using bx) limit
  exact ⟨w,((entry.trans init).trans body).mono (by omega),endRegs⟩

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Maximum
