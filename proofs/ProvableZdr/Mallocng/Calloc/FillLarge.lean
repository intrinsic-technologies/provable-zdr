import ProvableZdr.Mallocng.Calloc.Fill

/-! The aligned, page-bounded REP STOSQ path of the release memset. -/

namespace ProvableZdr.Mallocng.Calloc.Fill
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe ExecWithin CalleeSavedKept image_code)
open ProvableZdr.Llama2c.Musl.Stdio.FileClear (block lookup)

abbrev addr (c : Call) (i : Nat) := dst c + BitVec.ofNat 64 (8*i)
abbrev quads (c : Call) := len c / 8

structure Repeat (c : Call) (i : Nat) (v : Regs) : Prop where
  count : word v 1 = BitVec.ofNat 64 (quads c-i)
  ptr : word v 7 = addr c i
  zero : word v 0 = 0
  base : word v 8 = dst c
  sp : word v 4 = c.rsp
  df : v[22] = c.args[22]
  saved : CalleeSavedKept c.args v

theorem large_start {c m v} (e : Entry c) (frame : Frame c m) (live : Live c v) (big : 126 < len c) :
    ∃ u z, StepsLe image 6 (block 9 Fn.memset.b9 v m) (block 11 Fn.memset.b11 u z) ∧ Frame c z ∧ Repeat c 0 u := by
  have p := live.dst; have sz := live.len; have ax := live.ax
  have fit := e.tail (a := 8) (by decide : 8 ≤ 8) (by omega)
  have wr : Writable image.code m (dst c+size c-8) 8 := placed e frame fit
  have fr := stored e frame (0 : BitVec 64) fit
  have mask : (dst c).setWidth 32 &&& 15 = 0 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
    change ((dst c).setWidth 32).toNat &&& (2^4-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_setWidth]; have := e.aligned; omega
  have aligned : (testFlags ((dst c).setWidth 32 &&& 15)).ZF.getD false = true := by rw [mask]; rfl
  have go : ∃ w, (block 9 Fn.memset.b9 v m).blockStep image = .next
      (block 10 Fn.memset.b10 w (memStore m (dst c+size c-8) (0 : BitVec 64))) ∧
      word w 1 = size c ∧ word w 8 = dst c ∧ word w 7 = dst c ∧ word w 0 = 0 ∧
      word w 4 = c.rsp ∧ w[22] = c.args[22] ∧ CalleeSavedKept c.args w := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b9_eval]; dsimp only
    unfold word at p sz ax; rw [p,sz,ax,ite_eq_left wr,aligned]
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?jump,?_⟩
    case jump => fill_jump
    exact ⟨rfl,rfl,p,ax,live.sp,live.df,live.saved⟩
  obtain ⟨w,jump,n,base,ptr,zero,sp,df,saved⟩ := go
  have shr : size c >>> 3 = BitVec.ofNat 64 (quads c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
    have bound := e.small; change len c / 8 = (len c / 8) % 2^64; omega
  have second : ∃ u, (block 10 Fn.memset.b10 w (memStore m (dst c+size c-8) (0 : BitVec 64))).blockStep image = .next
      (block 11 Fn.memset.b11 u (memStore m (dst c+size c-8) (0 : BitVec 64))) ∧ Repeat c 0 u := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b10_eval]
    refine ⟨?_,?go,?_⟩
    case go => fill_jump
    exact ⟨by change word w 1 >>> 3 = _; rw [n,shr]; rfl,by change word w 7 = addr c 0; simpa [addr] using ptr,zero,base,sp,df,saved⟩
  obtain ⟨u,step,rep⟩ := second
  exact ⟨u,_,(StepsLe.blockAt lookup jump (n:=5) (by decide)).trans (StepsLe.blockAt lookup step (n:=1) (by decide)),fr,rep⟩

theorem rep_one {c m v i} (e : Entry c) (frame : Frame c m) (live : Repeat c i v) (rem : i < quads c) :
    ∃ w z, (block 11 Fn.memset.b11 v m).blockStep image = .next
      (if i+1 < quads c then block 11 Fn.memset.b11 w z else block 12 Fn.memset.b12 w z) ∧ Frame c z ∧ Repeat c (i+1) w := by
  have small := e.small
  have fit := e.head (a:=8*i) (k:=8) (by change i < len c/8 at rem; omega)
  have wr := placed e frame fit
  have fr := stored e frame (0 : BitVec 64) fit
  have lt : quads c < 2^64 := by unfold quads; omega
  have nz : BitVec.ofNat 64 (quads c-i) ≠ 0 := by
    intro eq; have n := congrArg BitVec.toNat eq; change (quads c-i)%2^64=0 at n; omega
  have sub : BitVec.ofNat 64 (quads c-i)-1 = BitVec.ofNat 64 (quads c-(i+1)) := by
    rw [show quads c-(i+1)=quads c-i-1 by omega]; exact BitVec.ofNat_sub_ofNat_of_le _ 1 (by omega) (by omega)
  have inc : addr c i+8 = addr c (i+1) := by simp [addr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  have n := live.count; have p := live.ptr; have a := live.zero
  unfold word at n p a
  rw [Thread.blockStep_enter lookup,Fn.memset.b11_eval]; dsimp only
  rw [n,p,a,live.df]
  simp only [nz,false_or,e.df,true_and,wr,↓reduceIte,sub,inc]
  by_cases more : i+1 < quads c
  · have nonzero : BitVec.ofNat 64 (quads c-(i+1)) ≠ 0 := by
      intro eq; have n := congrArg BitVec.toNat eq; change (quads c-(i+1))%2^64=0 at n; omega
    simp only [bne_iff_ne.mpr nonzero,more,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨fr,rfl,rfl,live.zero,live.base,live.sp,rfl,live.saved⟩
  · have none : quads c-(i+1)=0 := by omega
    simp only [none,show (BitVec.ofNat 64 0 != 0)=false from rfl,Bool.false_eq_true,more,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨fr,by change BitVec.ofNat 64 0 = BitVec.ofNat 64 (quads c-(i+1)); rw [none],
      rfl,live.zero,live.base,live.sp,rfl,live.saved⟩

theorem rep_run {c m v i} (e : Entry c) (frame : Frame c m) (live : Repeat c i v) (rem : i < quads c) :
    ∃ o, ExecWithin image (quads c-i+2) (block 11 Fn.memset.b11 v m) o ∧ Post c o := by
  obtain ⟨w,z,step,fr,more⟩ := rep_one e frame live rem
  by_cases go : i+1 < quads c
  · rw [ite_eq_left go] at step
    obtain ⟨o,run,post⟩ := rep_run e fr more go
    exact ⟨o,((StepsLe.blockAt lookup step (n:=1) (by decide)).exec run).mono (by omega),post⟩
  · rw [ite_eq_right go] at step
    obtain ⟨read,pc⟩ := retWord e fr
    have sp := more.sp; unfold word at sp
    have exit : ∃ o, (block 12 Fn.memset.b12 w z).blockStep image = .done o ∧ Post c o := by
      rw [Thread.blockStep_enter lookup,Fn.memset.b12_eval,sp,pc,ite_eq_left (And.intro read e.ret.2)]
      simp only [Thread.transfer_returned,Thread.ret_nil]
      exact ⟨_,rfl,⟨rfl,rfl,more.saved⟩,more.base,fr,more.df⟩
    obtain ⟨o,done_,post⟩ := exit
    exact ⟨o,((StepsLe.blockAt lookup step (n:=1) (by decide)).exec (ExecWithin.doneAt lookup done_ (n:=2) (by decide))).mono (by omega),post⟩
termination_by quads c-i

end ProvableZdr.Mallocng.Calloc.Fill
