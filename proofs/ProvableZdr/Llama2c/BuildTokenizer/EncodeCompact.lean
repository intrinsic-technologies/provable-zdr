import ProvableZdr.Llama2c.BuildTokenizer.EncodeIndex
import ProvableZdr.Llama2c.ChatLoop.Assistant.Select
import ProvableZdr.Llama2c.Img.Evals104

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.ChatLoop.Assistant Img.Fn.encode

def shiftStore (m : KernelData) (base : BitVec 64) (i : Nat) :=
  memStore m (cell base i) (memLoad m (cell base (i+1)) 32)

structure ShiftRoom (m : KernelData) (base count : BitVec 64) (size : Nat) : Prop where
  array : Readable m base 4608
  write : Writable Img.image.code m base 4608
  readCount : Readable m count 4
  separate : Apart m count 4 base 4608
  length : memLoad m count 32=BitVec.ofNat 32 size
  fits : size≤1152

theorem shiftCell (base : BitVec 64) (i : Nat) : cell base i+4=cell base (i+1) := by
  unfold cell; rw [Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,←BitVec.add_assoc]; rfl

private theorem scaleIndex (i : Nat) : BitVec.ofNat 64 i <<< 2=BitVec.ofNat 64 (4*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2=BitVec.ofNat 64 4 by rfl,←BitVec.ofNat_mul,Nat.mul_comm]

theorem ShiftRoom.next {m base count n i} (r : ShiftRoom m base count n) (hi : i<n) :
    ShiftRoom (shiftStore m base i) base count n := by
  have cap := r.fits
  have loc : (cell base i).toNat=base.toNat+4*i := toNat_add_ofNat r.array.1 (by omega : 4*i<4608)
  have write := KeptBytes.store m (cell base i) (memLoad m (cell base (i+1)) 32)
  have apart := r.separate.sub r.array.1 (by omega : base.toNat≤(cell base i).toNat)
    (by omega : (cell base i).toNat+4≤base.toNat+4608)
  exact ⟨write.readable r.array,write.writable r.write,write.readable r.readCount,Apart.of_space' write.space r.separate,
    (write.load r.readCount.1 (fun x hx => List.mem_singleton.mp hx ▸ apart)).trans r.length,cap⟩

/-- Signed JG agrees with the natural comparison throughout the token array. -/
theorem greater32 {a b : Nat} (ha : a≤1152) (hb : b≤1152) :
    let f := cmpSpec (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)
    (!(f.ZF || (f.SF != f.OF)))=decide (b<a) := by
  have pos (i : Nat) (h : i≤1152) : (BitVec.ofNat 32 i).toInt=i := by
    rw [BitVec.toInt_eq_toNat_of_msb (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by simp; omega))]
    simp; omega
  dsimp only
  rw [cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt,pos a ha,pos b hb]
  by_cases lt : b<a
  · simp [lt,Nat.not_le.mpr lt]
  · simp [lt,Nat.le_of_not_gt lt]

/-- The shift loop copies from the next cell before it increments the index.
    Its signed JG is exactly the comparison against the number of surviving tokens. -/
theorem shiftStep {n i v m base count} (r : ShiftRoom m base count (n+1)) (s : Frames)
    (inside : i<n) (ax : word v 0=BitVec.ofNat 64 i) (bp : word v 5=base) (num : word v 14=count) :
    ∃ w, (block 17 b17 v m s).blockStep Img.image=.next
      (if i+1<n then block 17 b17 w (shiftStore m base i) s else block 18 b18 w (shiftStore m base i) s) ∧
      word w 0=BitVec.ofNat 64 (i+1) ∧ word w 2=BitVec.ofNat 64 n ∧
      RegistersKeptBut [0,2,3,19,20,21] v w := by
  have cap := r.fits
  have loc (j : Nat) (hj : j<n+1) : (cell base j).toNat=base.toNat+4*j :=
    toNat_add_ofNat r.array.1 (by omega : 4*j<4608)
  have src := loc (i+1) (by omega)
  have dest := loc i (by omega)
  have rd : Readable m (cell base (i+1)) 4 := r.array.sub (by omega) (by omega)
  have wr : Writable Img.image.code m (cell base i) 4 := r.write.sub (by omega) (by omega)
  have addr : Value.get 64 v[5]+(Value.get 64 v[0] <<< 2)=cell base i := by
    change word v 5+(word v 0 <<< 2)=_; rw [bp,ax,scaleIndex]; rfl
  have ix : Value.get 64 v[0]+1=BitVec.ofNat 64 (i+1) := by change word v 0+1=_; rw [ax,BitVec.ofNat_add]; rfl
  have num' : Value.get 64 v[14]=count := num
  have stable := r.next (by omega : i<n+1)
  have size64 : (BitVec.ofNat 32 (n+1)).setWidth 64=BitVec.ofNat 64 (n+1) :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  have previous : BitVec.ofNat 64 (n+1)-1=BitVec.ofNat 64 n := by rw [BitVec.ofNat_add]; bv_omega
  have low : (BitVec.ofNat 32 n).setWidth 64=BitVec.ofNat 64 n := BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  have storeEq : memStore m (cell base i) (memLoad m (cell base (i+1)) 32)=shiftStore m base i := rfl
  rw [Thread.blockStep_enter encodeFn,b17_eval]
  simp only [addr,shiftCell,rd,wr,↓reduceIte,num',storeEq,stable.readCount,stable.length,ix,size64,
    previous,BitVec.setWidth_ofNat_of_le (by decide : 32≤64),greater32 (by omega : n≤1152) (by omega : i+1≤1152)]
  by_cases more : i+1<n <;>
    simp only [more,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func encodeFn] <;>
    exact ⟨_,rfl,rfl,low,by program_kept_but⟩

/-- Memory after copying a suffix towards the start of the token array. -/
def shiftMany (base : BitVec 64) (m : KernelData) (i : Nat) : Nat → KernelData
  | 0 => m
  | k+1 => shiftMany base (shiftStore m base i) (i+1) k

/-- Each nonempty suffix executes one copy per source word. RDX at the
    loop exit contains precisely the count that block 18 will store. -/
theorem shiftLoop {n base count} (s : Frames) (remaining : Nat) {m i v} (r : ShiftRoom m base count (n+1))
    (end_ : i+remaining=n) (ax : word v 0=BitVec.ofNat 64 i) (bp : word v 5=base) (num : word v 14=count)
    (empty : remaining=0 → word v 2=BitVec.ofNat 64 n) :
    ∃ w, let k := shiftMany base m i remaining
      StepsLe Img.image (7*remaining) (if remaining=0 then block 18 b18 v m s else block 17 b17 v m s)
        (block 18 b18 w k s) ∧ word w 2=BitVec.ofNat 64 n ∧ ShiftRoom k base count (n+1) ∧
      RegistersKeptBut [0,2,3,19,20,21] v w := by
  induction remaining generalizing i v m with
  | zero => exact ⟨v,StepsLe.refl _ _,empty rfl,r,fun _ _ => rfl⟩
  | succ j ih =>
    have inside : i<n := by omega
    obtain ⟨x,step,index,size,held⟩ := shiftStep r s inside ax bp num
    have bx := (congrArg (Value.get 64) (held.get 5 (by decide) (by decide))).trans bp
    have cx := (congrArg (Value.get 64) (held.get 14 (by decide) (by decide))).trans num
    obtain ⟨w,rest,last,room,keep⟩ := ih (r.next (i:=i) (by omega)) (by omega : i+1+j=n) index bx cx (fun _ => size)
    have first := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 17).length≤7)
    have link : (if i+1<n then block 17 b17 x (shiftStore m base i) s else block 18 b18 x (shiftStore m base i) s) = (if j=0 then block 18 b18 x (shiftStore m base i) s else block 17 b17 x (shiftStore m base i) s) := by
      by_cases z : j=0
      · simp [z,show ¬i+1<n by omega]
      · simp [z,show i+1<n by omega]
    rw [link] at first
    all_goals exact ⟨w,(first.trans rest).mono (by omega : 7+7*j≤7*(j+1)),last,room,fun l h => (keep l h).trans (held l h)⟩

private theorem shiftLoad {m base count n i j} (r : ShiftRoom m base count n) (inj : AllInjective m)
    (hi : i+1<n) (hj : j<n) : memLoad (shiftStore m base i) (cell base j) 32 =
      memLoad m (cell base (if j=i then j+1 else j)) 32 := by
  have loc (k : Nat) (hk : k<n) : (cell base k).toNat=base.toNat+4*k :=
    toNat_add_ofNat r.array.1 (by have := r.fits; omega : 4*k<4608)
  have ci := loc i (by omega)
  have cj := loc j hj
  have cap := r.fits
  have wa := r.write.1
  by_cases eq : j=i
  · subst j
    rw [ite_eq_left rfl]
    change memLoad (memStore m (cell base i) (memLoad m (cell base (i+1)) 32)) (cell base i) 32=_
    have wr : Writable Img.image.code m (cell base i) 4 := r.write.sub (by omega) (by omega)
    exact memLoad_memStore_kernel Img.image.code m (cell base i) (by decide) (by decide)
      (memLoad m (cell base (i+1)) 32) wr
  · rw [ite_eq_right eq]
    apply (KeptBytes.store m (cell base i) (memLoad m (cell base (i+1)) 32)).load_disj inj (by change (cell base j).toNat+4≤_; omega)
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    change (cell base i).toNat+4≤_ ∧ ((cell base j).toNat+4≤(cell base i).toNat ∨ (cell base i).toNat+4≤(cell base j).toNat)
    omega

/-- Exact array contents after compaction, including the cells before the
    chosen pair and the still readable final cell beyond the shortened count. -/
theorem shiftManyLoads {m base count n} (r : ShiftRoom m base count n) (inj : AllInjective m)
    (remaining : Nat) {i j : Nat} (stop : i+remaining<n) (inside : j<n) :
    memLoad (shiftMany base m i remaining) (cell base j) 32 =
      memLoad m (cell base (if i≤j ∧ j<i+remaining then j+1 else j)) 32 := by
  induction remaining generalizing m i with
  | zero => simp [shiftMany,show ¬(i≤j ∧ j<i) by omega]
  | succ k ih =>
    have next := r.next (by omega : i<n)
    have same := KeptBytes.store m (cell base i) (memLoad m (cell base (i+1)) 32)
    rw [shiftMany,ih next (inj.of_space same.space) (by omega : i+1+k<n)]
    let a := if i+1≤j ∧ j<i+1+k then j+1 else j
    have valid : a<n := by unfold a; split <;> omega
    rw [shiftLoad r inj (by omega : i+1<n) valid]
    congr 2
    by_cases later : i+1≤j ∧ j<i+1+k
    · have neq : j+1≠i := by omega
      simp [a,later,neq,show i≤j ∧ j<i+(k+1) by omega]
    · by_cases sameIx : j=i
      · have ae : a=j := ite_eq_right later
        rw [ae,ite_eq_left sameIx,ite_eq_left (show i≤j ∧ j<i+(k+1) by omega)]
      · simp [a,later,sameIx,show ¬(i≤j ∧ j<i+(k+1)) by omega]

/-- Across the full shift, only words of the token array are written. -/
theorem shiftManyFrame {m base count n} (r : ShiftRoom m base count n) (remaining : Nat) {i}
    (stop : i+remaining≤n) : KeptBytes m (shiftMany base m i remaining) [(base,4608)] := by
  induction remaining generalizing i m with
  | zero => exact .refl ..
  | succ k ih =>
    have cap := r.fits
    have loc : (cell base i).toNat=base.toNat+4*i := toNat_add_ofNat r.array.1 (by omega : 4*i<4608)
    have fr := (KeptBytes.refl m [(base,4608)]).extend (KeptBytes.store m (cell base i) (memLoad m (cell base (i+1)) 32))
      (List.mem_singleton_self _) (by change base.toNat≤(cell base i).toNat; omega)
      (by change (cell base i).toNat+4≤base.toNat+4608; omega) r.array.1
    exact fr.extend (ih (r.next (by omega : i<n)) (by omega : i+1+k≤n)) (List.mem_singleton_self _)
      (Nat.le_refl _) (Nat.le_refl _) r.array.1

end ProvableZdr.Llama2c.BuildTokenizer.Encode
