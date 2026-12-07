import ProvableZdr.Llama2c.Musl.Fmt.Print.VsnprintfEntry
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFileZero

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

/-- REP STOSQ advances RDI by eight with DF clear. The fixed count
decreases by one at each lifted block, including the last store. -/
private theorem zeroOne {d B i v m} (file : Region m (stringFile B) 232) (df : d.args[22].get 1=0)
    (lt : i<29) (h : SnZeroRegs d B i v) (s : List (Frame KernelData)) :
    ∃ w, (vsnprintfAt 3 Fn.vsnprintf.b3 v (stringFileZero m (stringFile B) i) s).blockStep image=.next
        (if i+1<29 then vsnprintfAt 3 Fn.vsnprintf.b3 w (stringFileZero m (stringFile B) (i+1)) s
         else vsnprintfAt 4 Fn.vsnprintf.b4 w (stringFileZero m (stringFile B) (i+1)) s) ∧ SnZeroRegs d B (i+1) w := by
  let f := stringFile B
  have nz : BitVec.ofNat 64 (29-i) ≠ 0 := by
    intro z; have nat := congrArg BitVec.toNat z; change (29-i)%2^64=0 at nat; omega
  have sub : BitVec.ofNat 64 (29-i)-1=BitVec.ofNat 64 (29-(i+1)) := by
    rw [show 29-(i+1)=29-i-1 by omega]; exact BitVec.ofNat_sub_ofNat_of_le _ 1 (by omega) (by omega)
  have inc : f+BitVec.ofNat 64 (8*i)+8=f+BitVec.ofNat 64 (8*(i+1)) := by
    simp [Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  have wr := (zeroFrame file (show i≤29 by omega)).writable (file.writeAt (8*i) 8 (by omega) (by decide))
  change Writable code (stringFileZero m (stringFile B) i) (f+BitVec.ofNat 64 (8*i)) 8 at wr
  have reg := h.count
  have dest : v[7].get 64=f+BitVec.ofNat 64 (8*i) := h.ptr
  have zero := h.zero
  unfold word at reg zero
  rw [Thread.blockStep_enter lookupVsnprintf,Fn.vsnprintf.b3_eval]
  dsimp only
  rw [reg,dest,zero,h.df,image_code]
  simp only [nz,false_or,df,true_and,wr,↓reduceIte,sub,inc]
  by_cases more : i+1<29
  · have nonzero : BitVec.ofNat 64 (29-(i+1)) ≠ 0 := by
      intro z; have nat := congrArg BitVec.toNat z; change (29-(i+1))%2^64=0 at nat; omega
    simp only [bne_iff_ne.mpr nonzero,more,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookupVsnprintf,
      Fn.vsnprintf.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨h.sp,h.remaining,h.dest,h.fmt,h.va,h.saved,rfl⟩,rfl,rfl,h.zero⟩⟩
  · have last : 29-(i+1)=0 := by omega
    simp only [last,show (BitVec.ofNat 64 0 != 0)=false from rfl,Bool.false_eq_true,more,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookupVsnprintf,Fn.vsnprintf.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨h.sp,h.remaining,h.dest,h.fmt,h.va,h.saved,rfl⟩,rfl,by change BitVec.ofNat 64 0=BitVec.ofNat 64 (29-(i+1)); rw [last],h.zero⟩⟩

theorem vsnprintfZero {d B m} (file : Region m (stringFile B) 232) (df : d.args[22].get 1=0)
    (s : List (Frame KernelData)) {i v} (h : SnZeroRegs d B i v) (lt : i<29) :
    ∃ w, StepsLe image (29-i) (vsnprintfAt 3 Fn.vsnprintf.b3 v (stringFileZero m (stringFile B) i) s)
      (vsnprintfAt 4 Fn.vsnprintf.b4 w (stringFileZero m (stringFile B) 29) s) ∧ SnZeroRegs d B 29 w := by
  suffices all_ : ∀ count i v, 29-i=count+1 → i<29 → SnZeroRegs d B i v →
      ∃ w, StepsLe image (count+1) (vsnprintfAt 3 Fn.vsnprintf.b3 v (stringFileZero m (stringFile B) i) s)
        (vsnprintfAt 4 Fn.vsnprintf.b4 w (stringFileZero m (stringFile B) 29) s) ∧ SnZeroRegs d B 29 w from
    (by have run := all_ (29-i-1) i v (by omega) lt h; rwa [show 29-i-1+1=29-i by omega] at run)
  intro count
  induction count with
  | zero =>
    intro i v hi lt live
    obtain ⟨w,step,r⟩ := zeroOne file df lt live s
    have eq : i+1=29 := by omega
    rw [eq,ite_eq_right (by decide)] at step
    exact ⟨w,StepsLe.blockAt lookupVsnprintf step (by decide),eq ▸ r⟩
  | succ count ih =>
    intro i v hi lt live
    obtain ⟨w,step,r⟩ := zeroOne file df lt live s
    have more : i+1<29 := by omega
    rw [ite_eq_left more] at step
    obtain ⟨z,path,final⟩ := ih (i+1) w (by omega) more r
    exact ⟨z,((StepsLe.blockAt lookupVsnprintf step (n:=1) (by decide)).trans path).mono (by omega),final⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
