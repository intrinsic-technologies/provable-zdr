import ProvableZdr.Mallocng.Calloc.PageCall
import ProvableZdr.Mallocng.Calloc.Tail

namespace ProvableZdr.Mallocng.Calloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.StackWords

set_option maxRecDepth 8192

def pageBudget (i : Nat) := 4096*(i/4096+1)

theorem clear_pages {c m₀ m p n v i k} (a : Area c m₀ p n) (f : ClearFrame c m₀ m p n)
    (r : Fragment c p (pos p i) k v) (hi : i+k ≤ n) (small : k ≤ 4096) (align : (pos p i).toNat % 16 = 0) :
    ∃ o, ExecWithin image (pageBudget i) (blk 19 Fn.calloc.b19 v m []) o ∧ ClearPost c m₀ p n o := by
  obtain ⟨u,z,call_,frame,b,bp,ax⟩ := fill_fragment a f r hi small align
  have low := a.read.1
  obtain ⟨w,cmp,live,page,top,len⟩ := after_fragment (m:=z) b bp ax (by unfold Memory.userLimit at low; omega)
  by_cases last : i ≤ 4095
  · rw [ite_eq_left last] at cmp
    obtain ⟨o,ex,post⟩ := tail_fill a frame live len last (by omega)
    exact ⟨o,((call_.trans (StepsLe.blockAt lookup cmp (n:=4) (by decide))).exec ex).mono (by unfold pageBudget; omega),post⟩
  · rw [ite_eq_right last] at cmp
    let base := i-4096
    have sub : base+4096=i := by unfold base; omega
    have prev : pos p i=pos p base+4096 := by rw [← sub]; simp [pos,BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨x,enter,s⟩ := before_scan (m:=z) live page (top.trans prev)
    obtain ⟨y,j,scanned,frag,sz⟩ := scan_page a frame (base:=base) (by omega) 256 (by decide) s
    have al : (pos p base).toNat % 16=0 := by rw [a.loc (by omega)] at align; rw [a.loc (by omega)]; omega
    obtain ⟨o,ex,post⟩ := clear_pages a frame frag (by omega) sz al
    exact ⟨o,((((call_.trans (StepsLe.blockAt lookup cmp (n:=4) (by decide))).trans (StepsLe.blockAt lookup enter (n:=3) (by decide))).trans
      scanned).exec ex).mono (by unfold pageBudget base; omega),post⟩
termination_by i

theorem first_fragment {c m₀ m p n v} (a : Area c m₀ p n) (b : Back c p v) (len : (word v 12).toNat = n)
    (big : 4095 < n) :
    ∃ u i k, (blk 6 Fn.calloc.b6 v m []).blockStep image = .next (blk 19 Fn.calloc.b19 u m []) ∧
      Fragment c p (pos p i) k u ∧ i+k=n ∧ k ≤ 4096 ∧ (pos p i).toNat % 16=0 := by
  let e := pos p n
  let k := e.toNat % 4096
  let i := n-k
  have eNat : e.toNat=p.toNat+n := a.loc (Nat.le_refl _)
  have small : k<4096 := Nat.mod_lt _ (by decide)
  have sum : i+k=n := by unfold i; omega
  have al : (pos p i).toNat % 16=0 := by rw [a.loc (by omega)]; unfold k at sum; omega
  have bits : word v 12=BitVec.ofNat 64 n := by rw [← len]; simp
  have mask : ((e.setWidth 32 &&& 4095).setWidth 64) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    change ((e.toNat % 2^32 &&& (2^12-1)) % 2^64) = k % 2^64
    rw [Nat.and_two_pow_sub_one_eq_mod]; unfold k; omega
  have diff : e-BitVec.ofNat 64 k=pos p i := by
    change pos p n - _ = _; rw [← sum]; simp only [pos,BitVec.ofNat_add]; bv_omega
  have move : word v 3+word v 12=e := by rw [b.ptr,bits]
  have step : ∃ u, (blk 6 Fn.calloc.b6 v m []).blockStep image = .next (blk 19 Fn.calloc.b19 u m []) ∧
      Fragment c p (pos p i) k u := by
    rw [Thread.blockStep_enter lookup,Fn.calloc.b6_eval]
    refine ⟨?_,?go,?_⟩
    case go => calloc_jump
    refine ⟨⟨b.ptr,b.sp,b.ctrl,b.df⟩,rfl,?_,?_⟩
    · change (word v 3+word v 12) - (((word v 3+word v 12).setWidth 32 &&& 4095).setWidth 64)=_; rw [move,mask,diff]
    · change (((word v 3+word v 12).setWidth 32 &&& 4095).setWidth 64).toNat=k; rw [move,mask,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨u,go,r⟩ := step
  exact ⟨u,i,k,go,r,sum,Nat.le_of_lt small,al⟩

def clearBudget := 10+pageBudget (2^47)

theorem clear_run {c m₀ m p n v} (a : Area c m₀ p n) (f : ClearFrame c m₀ m p n) (b : Back c p v)
    (len : (word v 12).toNat=n) :
    ∃ o, ExecWithin image clearBudget (blk 5 Fn.calloc.b5 v m []) o ∧ ClearPost c m₀ p n o := by
  have dispatch : ∃ u, (blk 5 Fn.calloc.b5 v m []).blockStep image = .next
      (if n ≤ 4095 then blk 22 Fn.calloc.b22 u m [] else blk 6 Fn.calloc.b6 u m []) ∧ Back c p u ∧ (word u 12).toNat=n := by
    unfold word at len; rw [Thread.blockStep_enter lookup,Fn.calloc.b5_eval,Fill.cmp_le,len]
    change ∃ u, Thread.transfer image _ _ _ (if decide (n ≤ 4095)=true then _ else _) = _ ∧ _
    by_cases h : n ≤ 4095
    · simp only [h,decide_true,↓reduceIte]; refine ⟨?_,?go,?_⟩
      case go => calloc_jump
      exact ⟨⟨b.ptr,b.sp,b.ctrl,b.df⟩,len⟩
    · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]; refine ⟨?_,?go,?_⟩
      case go => calloc_jump
      exact ⟨⟨b.ptr,b.sp,b.ctrl,b.df⟩,len⟩
  obtain ⟨u,test,live,size⟩ := dispatch
  by_cases short : n ≤ 4095
  · rw [ite_eq_left short] at test
    obtain ⟨o,ex,post⟩ := tail_fill a f live size short (Nat.le_refl _)
    exact ⟨o,((StepsLe.blockAt lookup test (n:=2) (by decide)).exec ex).mono (by decide),post⟩
  · rw [ite_eq_right short] at test
    obtain ⟨w,i,k,go,r,sum,small,al⟩ := first_fragment (m:=m) a live size (Nat.lt_of_not_ge short)
    obtain ⟨o,ex,post⟩ := clear_pages a f r (Nat.le_of_eq sum) small al
    have low := a.read.1; unfold Memory.userLimit at low
    refine ⟨o,(((StepsLe.blockAt lookup test (n:=2) (by decide)).trans (StepsLe.blockAt lookup go (n:=5) (by decide))).exec ex).mono ?_,post⟩
    unfold clearBudget pageBudget; omega

end ProvableZdr.Mallocng.Calloc
