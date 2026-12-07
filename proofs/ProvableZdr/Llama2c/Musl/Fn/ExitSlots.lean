import ProvableZdr.Llama2c.Basic.ExitSpec
import ProvableZdr.Llama2c.Musl.Fn.ExitGeometry

namespace ProvableZdr.Llama2c.Exit.History
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img

structure Slots (c : ExitCall) : Prop where
  read : Readable c.mem (c.rsp-1024) 1024
  write : Writable image.code c.mem (c.rsp-1024) 1024
  distinct : ∀ i j : Fin 7, i≠j → Apart c.mem (siteSlot c i) 8 (siteSlot c j) 8

theorem Slots.low {c} (s : Slots c) : 1024≤c.rsp.toNat ∧ c.rsp.toNat≤Memory.userLimit := by
  have bound := s.read.1
  change (c.rsp-BitVec.ofNat 64 1024).toNat+1024≤Memory.userLimit at bound
  rw [BitVec.toNat_sub] at bound
  change (2^64-1024+c.rsp.toNat)%(2^64)+1024≤Memory.userLimit at bound
  unfold Memory.userLimit at *
  have bits := c.rsp.isLt
  constructor <;> omega

theorem Slots.offset {c} (s : Slots c) (n : Nat) (lt : n≤1024) :
    (c.rsp-BitVec.ofNat 64 n).toNat=c.rsp.toNat-n := by
  have bits : (BitVec.ofNat 64 n).toNat=n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have valid : BitVec.ofNat 64 n≤c.rsp := BitVec.le_def.mpr (by rw [bits]; exact Nat.le_trans lt s.low.1)
  rw [BitVec.toNat_sub_of_le valid,bits]

theorem Slots.inScratch {c} (s : Slots c) (i : Nat) (bound : i≤6) :
    (c.rsp-64).toNat≤(siteSlot c i).toNat ∧ (siteSlot c i).toNat+8≤(c.rsp-64).toNat+64 ∧
      (c.rsp-64).toNat+64≤Memory.userLimit := by
  have here := s.offset (16+8*i) (by omega)
  have base := s.offset 64 (by decide)
  change (siteSlot c i).toNat=_ at here
  change (c.rsp-64).toNat=_ at base
  obtain ⟨lower,upper⟩ := s.low
  rw [base,here]; omega

theorem slotAt {a : Call} {c : ExitCall} (sp : a.rsp=c.rsp-16) {n : Nat} (i : Fin (n+1)) :
    StackWords.slot a i=siteSlot c i := by unfold StackWords.slot siteSlot; rw [sp,BitVec.ofNat_add]; bv_omega

theorem Slots.room {c} (s : Slots c) {a : Call} {W} (frame : KeptBytes c.mem a.mem W)
    (sp : a.rsp=c.rsp-16) {n : Nat} (fits : n≤6) : StackWords.Room n a := by
  have sub (i : Fin (n+1)) : (c.rsp-1024).toNat≤(siteSlot c i).toNat ∧ (siteSlot c i).toNat+8≤(c.rsp-1024).toNat+1024 := by
    have base := s.offset 1024 (by decide)
    change (c.rsp-1024).toNat=_ at base
    have index := s.offset (16+8*i.val) (by have := i.isLt; omega)
    change (siteSlot c i).toNat=_ at index
    have below := s.low.1
    rw [base,index]; omega
  constructor
  · intro i; rw [slotAt sp i]; exact frame.readable (s.read.sub (sub i).1 (sub i).2)
  · intro i _; rw [slotAt sp i]; exact frame.writable (s.write.sub (sub i).1 (sub i).2)
  · intro i j ne
    rw [slotAt sp i,slotAt sp j]
    let k (i : Fin (n+1)) : Fin 7 := ⟨i.val,by omega⟩
    exact Apart.of_space' frame.space (s.distinct (k i) (k j) (fun e => ne (Fin.ext (congrArg (fun t : Fin 7 => t.val) e))))

/-- The entry PC is the actual pushed word. Its readability follows from
    the shared stack window even if the original RSP held no return word. -/
theorem Slots.returnable {c : ExitCall} (s : Slots c) {w m i} (view : View c w m) {args : Regs}
    (atSp : args[4]=⟨64,word w 4-8⟩) (slot : Writable image.code m (word w 4-8) 8)
    (code : (pc i).toNat<Memory.userLimit) : (Call.mk args (push w m i)).Returnable := by
  let a : Call := ⟨args,push w m i⟩
  have stack : a.rsp=word w 4-8 := by change args[4].get 64=_; rw [atSp]; rfl
  have actual : a.rsp=c.rsp-16 := by rw [stack,view.sp]; bv_omega
  have ret : a.ret=pc i := by unfold Call.ret; rw [stack]; exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ slot
  have room := s.room (a:=a) (view.pushFrame ⟨Nat.le_trans (by decide) s.low.1,s.low.2⟩ i) actual (Nat.le_refl 6)
  have rd := room.read 0
  have zero : StackWords.slot (n:=6) a 0=a.rsp := BitVec.sub_zero _
  exact ⟨zero ▸ rd,ret ▸ code⟩

end ProvableZdr.Llama2c.Exit.History
