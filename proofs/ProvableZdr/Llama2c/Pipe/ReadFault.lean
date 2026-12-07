import ProvableZdr.Llama2c.Pipe.SourceTransfer

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- The reported count is zero exactly when the first requested buffer share
has size zero or the scatter stopped before completing it. -/
theorem consumed_zero_iff {q : LinuxUser.Pipe} {b : LinuxUser.Pipe.Buffer} {bs}
    (head : q.buffers = b :: bs) (n copied : Nat) :
    q.consumedLength n copied = 0 ↔ min b.bytes.length n = 0 ∨ copied < min b.bytes.length n := by
  simp only [LinuxUser.Pipe.consumedLength,head,LinuxUser.Pipe.consumedLength.go]
  split <;> omega

/-- A read reaching the data path returns EFAULT precisely when no pipe-buffer
share completed. The scatter may already have copied a positive prefix. -/
theorem sourceResult_efault_iff {ctx after finished : Context} {id : PipeId}
    {q : LinuxUser.Pipe} {bs n copied v}
    (active : (n == 0 || q.isEmpty) = false) (bound : n ≤ maxRwCount)
    (scatter : (countedScatter bs (q.peek n)).run ctx = .ok (copied,after))
    (run : sourceResult ctx id q bs n = .ok (.returns v,finished)) :
    v = Errno.EFAULT.result ↔ q.consumedLength n copied = 0 := by
  have value : v = (if q.consumedLength n copied == 0 then Errno.EFAULT.result
        else BitVec.ofNat 64 (q.consumedLength n copied)) := by
    simp only [sourceResult,active,Bool.false_eq_true,ite_false,scatter] at run
    cases run; rfl
  rw [value]
  by_cases z : q.consumedLength n copied = 0
  · simp [z]
  · simp only [beq_iff_eq,z,ite_false,iff_false]
    intro eq
    have sign := signed_count (Nat.le_trans (consumed_le q n copied).1 bound)
    rw [eq] at sign
    exact z (sign.symm.trans (by decide))

/-- The zero count and one EFAULT answer: the copy step reads the count, takes the fault on the
first nonempty destination (`scatter_fault`), and accepts the count. -/
private theorem counted_fault (k : KernelData) (sp : AddressSpace) (b : UserBuffer) (bs : List UserBuffer)
    (bytes : List UInt8) (selected : k.currentSpace? = some sp) (nonempty : bytes ≠ [])
    (positive : b.length ≠ 0) (range : AddressSpace.isUserRange b.address
      (min b.length bytes.length) = true)
    (full : sp.accessiblePrefix k.backing .write b.address (min b.length bytes.length) =
      min b.length bytes.length) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (countedScatter (b :: bs) bytes).run ⟨k,[.value 0,.error Errno.EFAULT],[],g,cpu⟩ =
      .ok (0,⟨k,[],[],g,cpu⟩) := by
  have fault := scatter_fault k sp b bs bytes selected nonempty positive range full g cpu
  have load : readCount.run (⟨k,[.value 0,.error Errno.EFAULT],[],g,cpu⟩ : Context) =
      .ok (0,⟨k,[.error Errno.EFAULT],[],g,cpu⟩) := rfl
  simp only [countedScatter_run,load,ok_bind,fault,Nat.not_lt_zero,ite_false]
  rfl

/-- On a fully writable first destination, the model permits the zero-copy
EFAULT packet even when source bytes and destination space are available. The
vector version uses this packet after importing its array. -/
theorem sourceResult_writable_fault (k : KernelData) (sp : AddressSpace) (id : PipeId)
    (q : LinuxUser.Pipe) (n : Nat) (b : UserBuffer) (bs : List UserBuffer)
    (active : (n == 0 || q.isEmpty) = false) (bytes : q.peek n ≠ [])
    (selected : k.currentSpace? = some sp) (positive : b.length ≠ 0)
    (range : AddressSpace.isUserRange b.address (min b.length (q.peek n).length) = true)
    (mapped : sp.accessiblePrefix k.backing .write b.address (min b.length (q.peek n).length) =
      min b.length (q.peek n).length) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    sourceResult ⟨k,[.value 0,.error Errno.EFAULT],[],g,cpu⟩ id q (b::bs) n =
      .ok (.returns Errno.EFAULT.result,⟨afterRead k k.backing id q 0,[],[],g,cpu⟩) := by
  have fault := counted_fault k sp b bs (q.peek n) selected bytes positive range mapped g cpu
  have used : q.consumedLength n 0 = 0 := Nat.eq_zero_of_le_zero (consumed_le q n 0).2
  simp only [sourceResult,active,Bool.false_eq_true,ite_false,fault]
  change .ok (_,_) = (Except.ok (_,_) : Except Stop (Outcome × Context))
  rw [used]
  rfl

/-- The same fault packet works with leading zero-length iovecs. It reaches the
first nonempty slice after those entries and accepts an environment fault there. -/
theorem scatter_fault_slices (k : KernelData) (sp : AddressSpace) (bs : List UserBuffer) (bytes : List UInt8)
    (selected : k.currentSpace? = some sp) (nonempty : bytes ≠ []) (capacity : (bs.map (·.length)).sum ≠ 0)
    (mapped : WritableSlices sp k.backing bs bytes.length) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (countedScatter bs bytes).run ⟨k,[.value 0,.error Errno.EFAULT],[],g,cpu⟩ =
      .ok (0,⟨k,[],[],g,cpu⟩) := by
  induction bs with
  | nil => simp at capacity
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := mapped
    by_cases empty : b.length = 0
    · have skip (c : Context) : (scatterWithCount (b :: bs) bytes 0).run c =
          (scatterWithCount bs bytes 0).run c := by
        simp [scatterWithCount,List.forIn_cons,nonempty,empty,StateT.run_bind]
      have next := ih (by simpa [empty] using capacity) (by simpa [empty] using tail)
      have load : readCount.run (⟨k,[.value 0,.error Errno.EFAULT],[],g,cpu⟩ : Context) =
          .ok (0,⟨k,[.error Errno.EFAULT],[],g,cpu⟩) := rfl
      simp only [countedScatter_run,load,ok_bind] at next ⊢
      simpa only [skip] using next
    · have positive := List.length_pos_iff.mpr nonempty
      obtain ⟨range,full,_⟩ := head (by omega)
      exact counted_fault k sp b bs bytes selected nonempty empty range full g cpu

end ProvableZdr.Llama2c.Pipe
