import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill.Memory
import ProvableZdr.Llama2c.Musl.Stdio.FileClear

namespace ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open Musl.Stdio.FileClear (block lookup)

structure Saved (c : Call) (v : Regs) : Prop where
  zero : word v 0=0
  base : word v 8=dst c
  sp : word v 4=c.rsp
  df : v[22]=c.args[22]
  abi : CalleeSavedKept c.args v

structure Live (c : Call) (v : Regs) (off count : Nat) : Prop extends Saved c v where
  ptr : word v 7=addr c off
  left : word v 1=BitVec.ofNat 64 count

noncomputable abbrev repeatAt := block 11 Fn.memset.b11
noncomputable abbrev retAt := block 12 Fn.memset.b12

theorem one {c v off count m} (e : Entry c) (covered : Coverage c m off) (h : Live c v off (count+1))
    (fit : off+8*(count+1)≤512) :
    ∃ w, (repeatAt v m).blockStep image=.next
      (if count=0 then retAt w (store c m off) else repeatAt w (store c m off)) ∧ Live c w (off+8) count := by
  have nz : BitVec.ofNat 64 (count+1)≠0 := by intro eq; have n := congrArg BitVec.toNat eq; change (count+1)%2^64=0 at n; omega
  have sub : BitVec.ofNat 64 (count+1)-1=BitVec.ofNat 64 count := by rw [BitVec.ofNat_add]; bv_omega
  have inc : addr c off+8=addr c (off+8) := by rw [addr,addr,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have wr := covered.frame.writable ((⟨by decide,by omega⟩ : Fits off 8 512).write e.writable)
  have left := h.left; have ptr := h.ptr; have zero := h.zero
  unfold word at left ptr zero
  rw [Thread.blockStep_enter lookup,Fn.memset.b11_eval]
  dsimp only
  rw [left,ptr,zero,h.df,image_code]
  simp only [nz,false_or,e.df,true_and,wr,↓reduceIte,sub,inc]
  by_cases last : count=0
  · subst count
    simp only [show (BitVec.ofNat 64 0 != 0)=false from rfl,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨h.zero,h.base,h.sp,rfl,h.abi⟩,rfl,rfl⟩⟩
  · have more : BitVec.ofNat 64 count≠0 := by intro eq; have n := congrArg BitVec.toNat eq; change count%2^64=0 at n; omega
    simp only [bne_iff_ne.mpr more,last,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨h.zero,h.base,h.sp,rfl,h.abi⟩,rfl,rfl⟩⟩

theorem loop {c} (e : Entry c) (count off : Nat) (v : Regs) (m : KernelData) (h : Live c v off (count+1))
    (p : Coverage c m off) (fit : off+8*(count+1)≤512) :
    ∃ w n, StepsLe image (count+1) (repeatAt v m) (retAt w n) ∧ Saved c w ∧ Coverage c n (off+8*(count+1)) := by
  induction count generalizing off v m with
  | zero =>
    obtain ⟨w,step,h'⟩ := one e p h fit
    rw [ite_eq_left rfl] at step
    exact ⟨w,_,StepsLe.blockAt lookup step (by decide),h'.toSaved,extend e p fit⟩
  | succ k ih =>
    obtain ⟨w,step,h'⟩ := one e p h fit
    rw [ite_eq_right (Nat.succ_ne_zero k)] at step
    have eq : off+8*(k+1+1)=(off+8)+8*(k+1) := by omega
    obtain ⟨z,n,tail,saved,covered⟩ := ih (off+8) w _ h' (extend e p (by omega)) (by omega)
    exact ⟨z,n,((StepsLe.blockAt lookup step (n:=1) (by decide)).trans tail).mono (by omega),saved,eq ▸ covered⟩

theorem finish {c v m count} (e : Entry c) (h : Saved c v) (p : Coverage c m count) (allBytes : 504≤count) :
    ∃ o, ExecWithin image 2 (retAt v m) o ∧ (Clear.spec code).post c o := by
  have rd := p.frame.readable e.ret.1
  have pc : memLoad m c.rsp 64=c.ret := by
    apply p.frame.load_disj e.map e.ret.1.1
    intro s hs; obtain rfl := List.mem_singleton.mp hs; exact ⟨e.writable.1,e.apart⟩
  have sp := h.sp; unfold word at sp
  have done_ : ∃ o, (retAt v m).blockStep image=.done o ∧ (Clear.spec code).post c o := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b12_eval,sp,pc,ite_eq_left (And.intro rd e.ret.2)]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,rfl,h.abi⟩,h.base,h.df,p.frame,p.complete allBytes⟩
  obtain ⟨o,step,post⟩ := done_
  exact ⟨o,ExecWithin.doneAt lookup step (by decide),post⟩

end ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill
