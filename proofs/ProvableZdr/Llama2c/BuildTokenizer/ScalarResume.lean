import ProvableZdr.Llama2c.BuildTokenizer.ScalarNormalize
import ProvableZdr.Llama2c.BuildTokenizer.StoreCertificates
import ProvableZdr.Llama2c.BuildTokenizer.ScalarRefill
import ProvableZdr.Llama2c.Musl.Stdio.ReadFilePositive

namespace ProvableZdr.Llama2c.BuildTokenizer.ScalarFault
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.ReadReply

/-- Upstream: generalized StoreFaultSite, .movSibByte R12 RBP with
    R12 = 0 and RBP = 1. The indexed address is R12 + RBP - 1. -/
def Certificate (K : Knows) (tid : Tid) (u : Thread KernelData) (byte : BitVec 8) : Prop :=
  LastByte u byte → Thread.RegIs instrs.knows u 12 ⟨64,0⟩ → Thread.RegIs instrs.knows u 5 ⟨64,1⟩ →
    u.step image=.stuck → (Memory.space u.cursor.store).mappingAt? 0=none →
    Nonempty (StoreFaultThread K image tid u)

/-- Memory at the scalar syscall continuation. The normalizer's return
    address fits below RSP, separate from the iovec length and FILE. -/
structure ResumeRoom (v : Regs) (m : KernelData) (buf : Ptr) : Prop where
  spillRead : Readable m (word v 4-8) 8
  spillWrite : Writable code m (word v 4-8) 8
  lengthRead : Readable m (word v 4+8) 8
  lengthZero : memLoad m (word v 4+8) 64=0
  file : FileAccess m (word v 3)
  buffer : memLoad m (word v 3+88) 64=buf
  capacity : memLoad m (word v 3+96) 64=1024
  source : Readable m buf 1
  lengthApart : Apart m (word v 4+8) 8 (word v 4-8) 8
  fileApart : Apart m (word v 4-8) 8 (word v 3) 232
  sourceApart : Apart m buf 1 (word v 4-8) 8
  bufferApart : Apart m buf 1 (word v 3) 232
  hole : (Memory.space m).mappingAt? 0=none

/-- From the read return address through __syscall_ret, the signed-count
    branch and both FILE cursor writes. Exactly one return word is spilled. -/
theorem resumeAfter (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (buf : Ptr)
    (pos : 0 < (word v 0).toInt) (null : v[12]=⟨64,0⟩) (one : v[5]=⟨64,1⟩) (h : ResumeRoom v m buf) :
    ∃ t, StepsLe image 36 ((fromKernel true v m).withStack s) t ∧ LastByte t (memLoad m buf 8) ∧ t.stack=s ∧
      t.cursor.store=consumed (spilled true v m) (word v 3) buf (word v 0) ∧ ∀ k, (Memory.space k).mappingAt? 0 = none → (t.withStore k).step image = .stuck := by
  have ok : ¬Musl.ErrorResult (word v 0) := by
    have sign := BitVec.toInt_pos_iff.mp (Int.le_of_lt pos)
    unfold Musl.ErrorResult; bv_omega
  obtain ⟨w,⟨n,hn,start⟩,rc,sp,bx,bp,r12⟩ := normalizePositive v m ok h.spillRead h.spillWrite
  have frame : KeptBytes m (spilled true v m) [(word v 4-8,8)] := KeptBytes.store ..
  have load {p : Ptr} {n : Nat} (low : p.toNat+n/8 ≤ Memory.userLimit) (apart : Apart m p (n/8) (word v 4-8) 8) :=
    frame.load (n:=n) low (fun r mem => List.mem_singleton.mp mem ▸ apart)
  have field (off : Nat) (hi : off+8≤232) := load (n:=64) (h.file.readAt off 8 hi (by decide)).1
    (h.file.apartFrame h.fileApart off 8 hi (by decide)).symm
  obtain ⟨t,⟨d,hd,run⟩,last,stack,mem,stuck⟩ := positiveAfter w _ s buf (rc ▸ pos) (r12.trans null) (bp.trans one)
    (sp ▸ frame.readable h.lengthRead) (by rw [sp,load h.lengthRead.1 h.lengthApart,h.lengthZero])
    (bx ▸ WriteRequest.fileAccessOfSpace h.file frame.space)
    (by rw [bx]; exact (field 88 (by decide)).trans h.buffer) (by rw [bx]; exact (field 96 (by decide)).trans h.capacity)
    (frame.readable h.source) (bx ▸ Apart.of_space' frame.space h.bufferApart)
  rw [load h.source.1 h.sourceApart] at last
  rw [bx,rc] at mem
  exact ⟨t,⟨n+d,by omega,(start.append s).trans run⟩,last,stack,mem,stuck⟩

theorem resume (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (buf : Ptr)
    (pos : 0 < (word v 0).toInt) (null : v[12]=⟨64,0⟩) (one : v[5]=⟨64,1⟩) (h : ResumeRoom v m buf) :
    ∃ t, StepsLe image 36 ((fromKernel true v m).withStack s) t ∧ LastByte t (memLoad m buf 8) ∧ t.stack=s ∧
      t.cursor.store=consumed (spilled true v m) (word v 3) buf (word v 0) ∧ t.step image=.stuck := by
  obtain ⟨t,walk,last,stack,mem,blocked⟩ := resumeAfter v m s buf pos null one h
  have spill : KeptBytes m (spilled true v m) [(word v 4-8,8)] := KeptBytes.store ..
  have pair : KeptBytes _ (cursorPair (spilled true v m) (word v 3) buf (word v 0)) [(word v 3+8,16)] := KeptBytes.store ..
  have used : KeptBytes _ (consumed (spilled true v m) (word v 3) buf (word v 0)) [(word v 3+8,8)] := KeptBytes.store ..
  have holeAt : (Memory.space t.cursor.store).mappingAt? 0 = none := by rw [mem,used.space,pair.space,spill.space]; exact h.hole
  exact ⟨t,walk,last,stack,mem,by simpa only [Thread.withStore_eq_self (t:=t) rfl] using blocked _ holeAt⟩

theorem certificate {tid u byte} (last : LastByte u byte) (r12 : Represented.WordAt u 12 0)
    (bp : Represented.WordAt u 5 1) (stuck : u.step image=.stuck)
    (hole : (Memory.space u.cursor.store).mappingAt? 0=none) (cur : u.cursor.store.current=some tid)
    (process : FaultProcess u.cursor.store tid) (low : VectorNull.LowPages (Memory.space u.cursor.store)) :
    Nonempty (StoreFaultThread instrs.knows image tid u) :=
  NullStore.thread .scalar last.pc ⟨r12,bp⟩ stuck hole cur process low

end ProvableZdr.Llama2c.BuildTokenizer.ScalarFault
