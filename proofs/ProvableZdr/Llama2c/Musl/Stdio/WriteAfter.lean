import ProvableZdr.Llama2c.Musl.Stdio.WriteResumeFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem remainingWord (c : Call) : BitVec.ofNat 64 (byteCount c)=buffered c+count c := by
  simp [byteCount,BitVec.ofNat_add]

theorem remainingBound {c} (small : byteCount c≤maxRwCount) :
    ¬Musl.ErrorResult (buffered c+count c) ∧ buffered c+count c≠ -1 := by
  rw [←remainingWord]
  have cap : maxRwCount<2^64 := by decide
  have low : (BitVec.ofNat 64 (byteCount c)).toNat=byteCount c := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_,?_⟩
  · change ¬0xfffffffffffff000<(BitVec.ofNat 64 (byteCount c)).toNat
    rw [low]; unfold maxRwCount at small; omega
  · intro eq
    have false_ := congrArg BitVec.toNat eq
    change (BitVec.ofNat 64 (byteCount c)).toNat=0xffffffffffffffff at false_
    rw [low] at false_; unfold maxRwCount at small; omega

theorem Effect.classify {k id bs raw out c} (e : Effect k id bs raw out) (total : byteCount c=bs.length) :
    Musl.ErrorResult raw ∨ raw=buffered c+count c := by
  cases e with
  | badFd | fault | noMemory => exact .inl (Musl.errorResult_result _)
  | empty nil =>
    rw [nil] at total
    exact .inr ((show (0 : Ptr)=BitVec.ofNat 64 (byteCount c) by rw [total]; rfl).trans (remainingWord c))
  | output => exact .inr (total ▸ remainingWord c)

structure Returned (c : Call) (v : Regs) (m : KernelData) (o : CFG.Output Value KernelData Reg.count) : Prop where
  abi : c.Returns o
  frame : KeptBytes m o.store (replyWrites v m++[(file c,232)])
  result : word o.values 0=(if Musl.ErrorResult (word v 0) then 0 else count c)
  store : ∃ mid, KeptBytes m mid (replyWrites v m) ∧
    (Musl.ErrorResult (word v 0) → memLoad mid (Musl.errnoSlot (spilled v m) (word v 53)) 32=(-(word v 0)).setWidth 32) ∧
    (¬Musl.ErrorResult (word v 0) → mid=spilled v m) ∧
    o.store=(if Musl.ErrorResult (word v 0) then failed c mid else completed c mid)

/-- From the post-syscall register state the callback takes at most 39 more
instructions. An error reports zero original bytes, including when a flush had
pending bytes. A full transfer returns the original caller count. -/
theorem after {c v m} (live : Loop c (iovAddr c) (iovCount c) (buffered c+count c) v)
    (shape : Musl.ErrorResult (word v 0) ∨ word v 0=buffered c+count c) (small : byteCount c≤maxRwCount)
    (ready : NormalReady v m) (room : ResumeFrame c m)
    (apart : ∀ i : Slot, i.val≤6 ∨ i=8 ∨ i=12 → ∀ r∈replyWrites v m, Apart m (slot c i) 8 r.1 r.2) :
    ∃ o, ExecWithin image 39 (block 12 Fn.__stdio_write.b12 v m []) o ∧ Returned c v m o := by
  obtain ⟨w,mid,before,live',raw,writes,errno,spilledEq⟩ := normalize [] live ready
  have frame : KeptBytes m mid (replyWrites v m) := by
    by_cases err : Musl.ErrorResult (word v 0)
    · simpa only [replyWrites,err,↓reduceIte] using writes
    · rw [replyWrites,ite_eq_right err,spilledEq err]; exact KeptBytes.store _ _ _
  have room' := room.keep frame apart
  obtain ⟨x,gate,liveX,valX⟩ := sizeTest mid [] live'
  obtain ⟨good,ne⟩ := remainingBound small
  rcases shape with err|full
  · rw [ite_eq_left err] at raw
    simp only [sizeSite,raw,ite_eq_right ne] at gate
    obtain ⟨y,sign,liveY,_⟩ := signTest mid [] liveX
    have bad : word x 0 = -1 := valX.trans raw
    simp only [signSite,bad,show (-1 : Ptr).toInt<0 by decide,↓reduceIte] at sign
    obtain ⟨rd,res⟩ := failedCount room'
    obtain ⟨o,exit_,abi,rv,store,changed⟩ := failure liveY room'.toFileRoom rd
    exact ⟨o,((before.trans gate).trans sign).exec exit_,abi,frame.trans changed,by rw [rv,res,ite_eq_left err],
      mid,frame,errno,spilledEq,by rw [ite_eq_left err]; exact store⟩
  · have ok : ¬Musl.ErrorResult (word v 0) := fun err => good (full ▸ err)
    rw [ite_eq_right ok,full] at raw
    simp only [sizeSite,raw,↓reduceIte] at gate
    obtain ⟨o,exit_,abi,rv,store,changed⟩ := complete liveX room'.toFileRoom
    exact ⟨o,((before.trans gate).exec exit_).mono (by decide),abi,frame.trans changed,by rw [rv,ite_eq_right ok],
      mid,frame,errno,spilledEq,by rw [ite_eq_right ok]; exact store⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
