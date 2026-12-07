import ProvableZdr.Llama2c.Compute.Forward.Scores.Store
import ProvableZdr.Llama2c.Compute.Forward.WeightedSum

namespace ProvableZdr.Llama2c.Compute.Forward.Scores
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open WeightedSum (cursor)
set_option maxRecDepth 18000

structure Inputs (cm : CodeMap) (v : Regs) (m : KernelData) (pos : Nat) : Prop where
  posLt : pos<512
  stack : Readable m (word v 4) 48
  groups : memLoad m (word v 4+44) 32=32
  width : word v 3=128
  size : divisorBits v=0x43000000
  mx : MxcsrMasked v
  query : Readable m (Scores.query v m) 512
  keys : Readable m (key v) (16384*pos+512)
  bound : memLoad m (word v 4+40) 32=127
  stride : memLoad m (word v 4+16) 64=4096
  stop : word v 13=cursor (word v 10) 4 (pos+1)
  writable : Writable cm m (word v 10) (4*(pos+1))
  stackApart : Apart m (word v 10) (4*(pos+1)) (word v 4) 48

private theorem Inputs.slot {cm v m pos n} (p : Inputs cm v m pos) (f : KeptBytes m n [(word v 10,4*(pos+1))])
    {off bits : Nat} (fit : Fits off (bits/8) 48) :
    memLoad n (word v 4+BitVec.ofNat 64 off) bits=memLoad m (word v 4+BitVec.ofNat 64 off) bits := by
  have low := p.stack.1
  have positive := fit.positive
  have end_ := fit.ending
  have addr := toNat_add_ofNat low (show off<48 by omega)
  apply f.load (fit.read p.stack).1
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact (p.stackApart.sub low (by omega) (by omega)).symm

private theorem keyAt {v u : Regs} {i : Nat} (s : Stable v u) (ix : word u 7=cursor (word v 7) 4096 i) :
    key u=cursor (key v) 16384 i := by
  have base : word u 11=word v 11 := congrArg (Value.get 64) s.cache
  simp only [key,cursor,base,ix,BitVec.shiftLeft_eq_mul_twoPow,BitVec.add_mul,
    show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_mul,BitVec.add_assoc]
  rw [show 4096*i*4=16384*i by omega]

private theorem cursorNext (base : BitVec 64) (stride i : Nat) :
    cursor base stride i + BitVec.ofNat 64 stride = cursor base stride (i+1) := by
  simp [cursor,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

/-- Compute all position-dependent attention scores for one head. The first
    key row starts at the input cache index. Each later row is 16,384 bytes
    farther along the key cache and contributes one four-byte score. -/
theorem timeRows {img : Image KernelData} {π : Placement} (lookup : img.func "forward"=some (ir π))
    {v m pos} (p : Inputs img.code v m pos) :
    ∃ w n, StepsLe img (536*(pos+1)) (atBlock 51 (b51 π) v m) (atBlock 64 (b64 π) w n) ∧
      Stable v w ∧ word w 7=cursor (word v 7) 4096 (pos+1) ∧ word w 10=word v 13 ∧
      KeptBytes m n [(word v 10,4*(pos+1))] := by
  have loop (rem i : Nat) (positive : 0<rem) (total : i+rem=pos+1)
      (u : Regs) (k : KernelData) (regs : Stable v u)
      (ix : word u 7=cursor (word v 7) 4096 i) (score : word u 10=cursor (word v 10) 4 i)
      (f : KeptBytes m k [(word v 10,4*(pos+1))]) :
      ∃ w n, StepsLe img (536*rem) (atBlock 51 (b51 π) u k) (atBlock 64 (b64 π) w n) ∧
        Stable v w ∧ word w 7=cursor (word v 7) 4096 (pos+1) ∧ word w 10=word v 13 ∧
        KeptBytes m n [(word v 10,4*(pos+1))] := by
    induction rem generalizing i u k with
    | zero => omega
    | succ r ih =>
      have sp : word u 4=word v 4 := congrArg (Value.get 64) regs.saved.2.1
      have width : word u 3=128 := (congrArg (Value.get 64) regs.saved.1).trans p.width
      have qp : query u k=query v m := by
        unfold query
        rw [show word u 15=word v 15 from congrArg (Value.get 64) regs.saved.2.2.2.2.2.2.1,sp]
        exact congrArg _ (p.slot f (show Fits 32 (64/8) 48 from ⟨by decide,by decide⟩))
      have keyFit : Fits (16384*i) 512 (16384*pos+512) := ⟨by decide,by omega⟩
      have mask := MxcsrMasked.of_saved regs.saved.2.2.2.2.2.2.2 p.mx
      obtain ⟨a,scan,ua⟩ := computeRow lookup (sp.symm ▸ f.readable p.stack)
        (by rw [sp]; exact (p.slot f (show Fits 44 (32/8) 48 from ⟨by decide,by decide⟩)).trans p.groups) width
        (by unfold divisorBits; rw [regs.divisor]; exact p.size) mask (qp.symm ▸ f.readable p.query)
        ((keyAt regs ix).symm ▸ f.readable (keyFit.read p.keys))
      have va := regs.trans ua.stable
      have asp : word a 4=word v 4 := congrArg (Value.get 64) va.saved.2.1
      have dest : word a 10=cursor (word v 10) 4 i := (congrArg (Value.get 64) ua.score).trans score
      have fit : Fits (4*i) 4 (4*(pos+1)) := ⟨by decide,by omega⟩
      obtain ⟨b,t,store,inc,incK,ab,write⟩ := storeRow lookup
        (by rw [asp]; exact f.readable ((⟨by decide,by decide⟩ : Fits 16 8 48).read p.stack))
        (by rw [asp]; exact (p.slot f (show Fits 16 (64/8) 48 from ⟨by decide,by decide⟩)).trans p.stride)
        (MxcsrMasked.of_saved va.saved.2.2.2.2.2.2.2 p.mx) (by rw [dest]; exact f.writable (fit.write p.writable))
      rw [dest] at write
      have addr := toNat_add_ofNat p.writable.1 (by omega : 4*i < 4*(pos+1))
      change (cursor (word v 10) 4 i).toNat=_ at addr
      have updated := f.extend write (List.mem_singleton_self _) (by rw [addr]; omega) (by rw [addr]; omega) p.writable.1
      have nextScore : word a 10+4=cursor (word v 10) 4 (i+1) := by rw [dest]; exact cursorNext ..
      have nextKey : word b 7=cursor (word v 7) 4096 (i+1) := by
        rw [incK,show word a 7=word u 7 from congrArg (Value.get 64) ua.cacheIndex,ix]; exact cursorNext ..
      rw [nextScore,show word a 13=word v 13 from congrArg (Value.get 64) va.saved.2.2.2.2.1,p.stop] at store
      have vb := va.trans ab
      cases r with
      | zero =>
        have last : i+1=pos+1 := by omega
        rw [last,ite_eq_left rfl] at store
        exact ⟨b,t,(scan.trans store).mono (by decide),vb,last ▸ nextKey,by rw [inc,nextScore,last,p.stop],updated⟩
      | succ r =>
        have ne : cursor (word v 10) 4 (i+1) ≠ cursor (word v 10) 4 (pos+1) := by
          intro eq
          have same := congrArg BitVec.toNat ((BitVec.add_right_inj (word v 10)).mp eq)
          simp only [BitVec.toNat_ofNat] at same
          have bound := p.posLt; omega
        rw [ite_eq_right ne] at store
        have bsp : word b 4=word v 4 := congrArg (Value.get 64) vb.saved.2.1
        obtain ⟨c,restart,bc⟩ := nextRow lookup ((congrArg (Value.get 64) vb.saved.1).trans p.width)
          (by rw [bsp]; exact updated.readable ((⟨by decide,by decide⟩ : Fits 40 4 48).read p.stack))
          (by rw [bsp]; exact (p.slot updated (show Fits 40 (32/8) 48 from ⟨by decide,by decide⟩)).trans p.bound)
        obtain ⟨w,n,rest,result⟩ := ih (i+1) (by omega) (by omega) c t (vb.trans bc.stable)
          ((congrArg (Value.get 64) bc.cacheIndex).trans nextKey) ((congrArg (Value.get 64) bc.score).trans (inc.trans nextScore)) updated
        exact ⟨w,n,(((scan.trans store).trans restart).trans rest).mono (by omega),result⟩
  exact loop (pos+1) 0 (by omega) (by omega) v m ⟨Keep.refl _,rfl,rfl,rfl,rfl,rfl⟩
    (by simp [cursor]) (by simp [cursor]) (KeptBytes.refl ..)

end ProvableZdr.Llama2c.Compute.Forward.Scores
