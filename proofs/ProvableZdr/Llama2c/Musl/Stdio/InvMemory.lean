import ProvableZdr.Llama2c.Musl.Stdio.Inv
import ProvableZdr.Llama2c.Basic.Common
import LinuxUserProofs.Musl.WrapperCompose

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs LinuxUser LinuxUserProofs

/-- Reconstruct the tracked FILE fields after changing read orientation and cursor. -/
theorem FileRep.ofOrientedReadWindow {k m p kind} (h : FileRep k p kind) (view : Memory.space m=Memory.space k)
    (flags : field m p 0 32 &&& ~~~(48 : BitVec 32) = kind.baseFlags)
    (bounds : ReadBounds (kind.buffer p) (field m p 8 64) (field m p 16 64) kind.capacity)
    (idle : kind = .stdout ∨ kind = .stderr → field m p 8 64 = field m p 16 64)
    (fields : ∀ off bits, 24 ≤ off ∧ 0 < bits/8 ∧ off+bits/8 ≤ fileBytes ∧ (off+bits/8 ≤ 136 ∨ 140 ≤ off) →
      field m p off bits = field k p off bits) : FileRep m p kind := by
  have rd {a n} (r : Readable k a n) : Readable m a n := ⟨r.1,Accessible.of_space' view r.2⟩
  have wr {a n} (r : Writable Img.code k a n) : Writable Img.code m a n :=
    ⟨r.1,Accessible.of_space' view r.2.1,fun x hx => Apart.of_space' view (r.2.2 x hx)⟩
  refine ⟨h.nonnull,rd h.readable,wr h.writable,(fields 120 32 (by decide)).trans h.descriptor,
    (fields 168 64 (by decide)).trans h.getlnUnused,(fields 140 32 (by decide)).trans h.lock,
    (fun err => (fields 144 32 (by decide)).trans (h.stderrLbf err)),flags,?_,
    (fields 88 64 (by decide)).trans h.buf,(fields 96 64 (by decide)).trans h.size,h.bufLow,
    rd h.bufRead,wr h.bufWrite,bounds,?_,?_,idle⟩
  · have callbacks := h.callbacks
    cases kind <;> simpa only [Callbacks,fields 24 64 (by decide),fields 80 64 (by decide),
      fields 64 64 (by decide),fields 72 64 (by decide)] using callbacks
  · rw [fields 56 64 (by decide),fields 40 64 (by decide),fields 32 64 (by decide)]; exact h.writeBounds
  · rw [fields 40 64 (by decide),fields 56 64 (by decide)]; exact h.noPendingWrite

/-- Reconstruct a FILE after the read window or its flags change. -/
theorem FileRep.ofReadWindow {k m p kind} (h : FileRep k p kind) (view : Memory.space m=Memory.space k)
    (flags : field m p 0 32 &&& ~~~(48 : BitVec 32) = kind.baseFlags)
    (bounds : ReadBounds (kind.buffer p) (field m p 8 64) (field m p 16 64) kind.capacity)
    (idle : kind = .stdout ∨ kind = .stderr → field m p 8 64 = field m p 16 64)
    (fields : ∀ off bits, 24 ≤ off ∧ 0 < bits/8 ∧ off+bits/8 ≤ fileBytes →
      field m p off bits = field k p off bits) : FileRep m p kind := by
  exact h.ofOrientedReadWindow view flags bounds idle (fun off bits h => fields off bits ⟨h.1,h.2.1,h.2.2.1⟩)

theorem FileRep.ofFieldsWithFlags {k m p kind} (h : FileRep k p kind) (view : Memory.space m=Memory.space k)
    (flags : field m p 0 32 &&& ~~~(48 : BitVec 32) = kind.baseFlags)
    (fields : ∀ off bits, 8 ≤ off ∧ 0 < bits/8 ∧ off+bits/8 ≤ fileBytes →
      field m p off bits = field k p off bits) : FileRep m p kind := by
  apply h.ofReadWindow view flags
  · rw [fields 8 64 (by decide),fields 16 64 (by decide)]; exact h.readBounds
  · rw [fields 8 64 (by decide),fields 16 64 (by decide)]; exact h.noPendingRead
  · intro off bits size; exact fields off bits ⟨by omega,size.2⟩

theorem FileRep.ofFields {k m p kind} (h : FileRep k p kind) (view : Memory.space m=Memory.space k)
    (fields : ∀ off bits, off+bits/8 ≤ fileBytes → field m p off bits = field k p off bits) : FileRep m p kind :=
  h.ofFieldsWithFlags view (by rw [fields 0 32 (by decide)]; exact h.flags)
    (fun off bits bound => fields off bits bound.2.2)

/-- Preserve the complete call-boundary invariant across kernel-only updates.
A descriptor's offset or the task's phase can change. The allocator supplies
stability of its ownership predicate on the live FILE allocations. -/
theorem StdioInv.ofMemoryLive {s owns files phase k m} (h : StdioInv s owns files phase k)
    (selected : m.currentSpace?=k.currentSpace?) (backing : m.backing=k.backing)
    (standard : ∀ fd ∈ ([0,1,2] : List Nat), DescriptorIs m fd (.tty s.pty))
    (heap : ∀ f∈files, DescriptorIs m f.kind.fd (f.kind.target s.pty s.ckpt s.tok))
    (tty : m.tty? s.pty=k.tty? s.pty)
    (owned : ∀ f∈files, owns k f.ptr allocationBytes → owns m f.ptr allocationBytes) : StdioInv s owns files phase m := by
  have view : Memory.space m=Memory.space k := congrArg (·.getD {}) selected
  have load := Musl.memLoad_of_memory selected backing
  have eq (p off bits) : field m p off bits=field k p off bits := load _ _
  have rd {p n} (r : Readable k p n) : Readable m p n := ⟨r.1,Accessible.of_space' view r.2⟩
  have reflField {p kind} (f : FileRep k p kind) := f.ofFields view (fun i n _ => eq p i n)
  have links (xs : List OpenFileSlot) (prev head : Ptr) : Linked k prev head xs → Linked m prev head xs := by
    induction xs generalizing prev head with
    | nil => exact id
    | cons f xs ih =>
      rintro ⟨headEq,prior,tail⟩
      exact ⟨headEq,(eq _ _ _).trans prior,(by rw [eq f.ptr 112 64]; exact ih _ _ tail)⟩
  have linked : Linked m 0 (memLoad m 0x4177c0 64) files := by
    rw [load 0x4177c0 64]; exact links files 0 _ h.links
  have budget : written s m=written s k := by simp only [written,tty]
  refine ⟨reflField h.staticIn,reflField h.staticOut,reflField h.staticErr,?_,standard,
    ⟨rd h.noThreads.1,(load 0x417361 8).trans h.noThreads.2⟩,⟨rd h.needLocks.1,(load 0x417363 8).trans h.needLocks.2⟩,
    ⟨rd h.listLock.1,(load 0x4177b8 32).trans h.listLock.2⟩,⟨rd h.listHead.1,h.listHead.2.1,
      Accessible.of_space' view h.listHead.2.2.1,fun x hx => Apart.of_space' view (h.listHead.2.2.2 x hx)⟩,
    linked,h.distinct,h.kinds,h.two,?_,
    fun f hf g hg ne => Apart.of_space' view (h.slotsApart f hf g hg ne),
    fun f hf r hr => Apart.of_space' view (h.staticApart f hf r hr),h.phaseValid,?_,?_,?_,?_⟩
  · intro p hp; exact ⟨rd (h.references p hp).1,(load p.1 64).trans (h.references p hp).2⟩
  · intro f hf
    obtain ⟨kind,alloc,rep,_⟩ := h.heapFiles f hf
    exact ⟨kind,owned f hf alloc,reflField rep,heap f hf⟩
  · rw [tty]; exact h.queue
  · rw [eq]; exact h.eofFlag
  · rw [eq,eq]; exact h.eofDrained
  · simpa only [budget,pending,eq] using h.budget

theorem StdioInv.ofMemory {s owns files phase k m} (h : StdioInv s owns files phase k)
    (selected : m.currentSpace?=k.currentSpace?) (backing : m.backing=k.backing)
    (descriptors : ∀ fd target, DescriptorIs k fd target → DescriptorIs m fd target)
    (tty : m.tty? s.pty=k.tty? s.pty)
    (owned : ∀ f∈files, owns k f.ptr allocationBytes → owns m f.ptr allocationBytes) : StdioInv s owns files phase m :=
  h.ofMemoryLive selected backing (fun fd hf => descriptors _ _ (h.staticFds fd hf))
    (fun f hf => descriptors _ _ (h.heapFiles f hf).2.2.2) tty owned

end ProvableZdr.Llama2c.Musl.Stdio
