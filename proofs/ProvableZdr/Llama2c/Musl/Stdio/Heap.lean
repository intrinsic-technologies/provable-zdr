import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Mallocng.SyscallRecords
import ProvableZdr.Llama2c.Musl.Stdio.Inv

namespace ProvableZdr.Llama2c.Musl.Stdio

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

namespace FileHeap

/-- The allocator may request anonymous mappings, including the fixed guard page.
The checkpoint-file mapping admitted by the release claim belongs to the engine. -/
def rule (tid : Tid) (r : KernelState × Decision) : Prop :=
  ∀ answers, r.2 = .reply answers → ∀ c, Ladder.completedSyscall Spec.P r.1 answers = some c →
    Spec.Llama2c.TtyCallOk tid r.1 c ∧ c.number ∈ [Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_mmap,
      Spec.Llama2c.SYS_mprotect, Spec.Llama2c.SYS_munmap] ∧
    (c.number = Spec.Llama2c.SYS_mmap → c.arguments.arg5 = Spec.Llama2c.fdNone)

theorem heapRule {entry : Option Tid} {tid : Tid} (current : entry = some tid) : Mallocng.HeapRuleAt entry (rule tid) := by
  intro r witness answers _ c record
  obtain ⟨atReply, allowed, numbers, anonymous⟩ := witness.record record
  have same := Option.some.inj (atReply.symm.trans (witness.current.trans current))
  exact ⟨same ▸ allowed, numbers, anonymous⟩

/-- The ownership argument of StdioInv follows the heap ghost state. HeapInv
relates that state to the machine at each boundary. -/
def owns (H : Mallocng.HeapState) (_ : KernelData) (p : Ptr) (n : Nat) : Prop := (p, n) ∈ H.allocs

/-- Static FILEs, buffers (including unget), reference cells and global locks.
Live heap FILEs are already covered by the allocator's live-allocation frame.
Callers also supply their saved stack slots and other live data via HeapCall.keep. -/
def staticRanges : List Llama2c.Range :=
  [(stdin, fileBytes), (stdout, fileBytes), (stderr, fileBytes), (0x4177c8, 8), (0x4177e0, 1032),
   (0x417c00, 1032), (0x416fc0, 24), (0x417008, 8), (0x417108, 8), (0x417208, 8),
   (0x417361, 1), (0x417363, 1), (0x4177b8, 4), (0x4177c0, 8)]

/-- Reserve the budgets of A's actual implementation entries. The public symbol
trampolines still have to be composed at each call site. -/
theorem budgets {img : Image KernelData} {tid : Tid} (h : Mallocng.HeapContracts img (rule tid)) :
    CallsBudgetAt img "__libc_malloc_impl" (Mallocng.mallocSpec (rule tid)) 0
      (callsBudget img "__libc_malloc_impl" (Mallocng.mallocSpec (rule tid)) 0) ∧
    CallsBudgetAt img "__libc_free" (Mallocng.freeSpec (rule tid)) 0
      (callsBudget img "__libc_free" (Mallocng.freeSpec (rule tid)) 0) :=
  ⟨h.malloc.budget 0, h.free.budget 0⟩

/-- The shared malloc post at the measured __fdopen allocation size. Existing
FILEs retain their contents on either path, including allocation failure. -/
theorem malloc_result {tid : Tid} {c : Mallocng.HeapCall} {o rs}
    (size : Llama2c.word c.call.args 7 = BitVec.ofNat 64 allocationBytes)
    (post : (Mallocng.mallocSpec (rule tid)).post c o rs) :
    (∀ r ∈ rs, rule tid r) ∧ ∃ H', Mallocng.HeapPost c o H' ∧
      Mallocng.BytesKept c.call.mem o.store c.H.allocs ∧
      let p := Llama2c.word o.values 0
      (p = 0 ∧ H'.allocs = c.H.allocs) ∨
      (p ≠ 0 ∧ owns H' o.store p allocationBytes ∧ Readable o.store p allocationBytes ∧
        Writable c.E.code o.store p allocationBytes ∧ H'.allocs = (p, allocationBytes) :: c.H.allocs) := by
  obtain ⟨calls, H', done_, kept, failure | ⟨ne, allocs, read, write⟩⟩ := post
  · exact ⟨calls.allowed, H', done_, kept, Or.inl failure⟩
  · rw [size] at allocs read write
    change H'.allocs = (_, allocationBytes) :: c.H.allocs at allocs
    exact ⟨calls.allowed, H', done_, kept, Or.inr ⟨ne, by unfold owns; rw [allocs]; exact List.mem_cons_self ..,
      read, write, allocs⟩⟩

/-- Either fclose's null getln_buf or the FILE allocation it just unlinked
meets the pointer part of the actual free precondition. -/
theorem free_pre {tid : Tid} {c : Mallocng.HeapCall} {v k} (pre : Mallocng.HeapPre c v k Mallocng.freeScratch none)
    (current : c.call.mem.current = some tid)
    (ptr : Llama2c.word v 7 = 0 ∨ owns c.H k (Llama2c.word v 7) allocationBytes) :
    (Mallocng.freeSpec (rule tid)).pre c v k :=
  ⟨pre, ptr.imp_right (fun owned => ⟨allocationBytes, owned⟩), heapRule current⟩

theorem free_result {tid : Tid} {c : Mallocng.HeapCall} {o rs}
    (post : (Mallocng.freeSpec (rule tid)).post c o rs) :
    (∀ r ∈ rs, rule tid r) ∧ ∃ H', Mallocng.HeapPost c o H' Mallocng.freeScratch none ∧
      Mallocng.BytesKept c.call.mem o.store H'.allocs ∧
      (∀ p n, owns H' o.store p n ↔ owns c.H c.call.mem p n ∧ p ≠ Llama2c.word c.call.args 7) := by
  obtain ⟨calls, H', done_, allocs, kept⟩ := post
  refine ⟨calls.allowed, H', done_, kept, ?_⟩
  intro p n
  simp only [owns, allocs, List.mem_filter, bne_iff_ne]

/-- An allocator call preserves the lookup of every descriptor on a file, a tty or the outside,
including descriptors opened by the caller immediately before allocating a FILE. Timer
expiries during the call change only timerfd and epoll descriptions
(`Mallocng.HeapFrame.openFile_static`). -/
theorem descriptors {c m m' H' depth} (h : Mallocng.HeapFrame c m m' H' depth) (fd : Nat) {target : OpenTarget}
    (static : Mallocng.StaticTarget target) (old : DescriptorIs m fd target) :
    DescriptorIs m' fd target := by
  have table : m'.currentFileTable? = m.currentFileTable? := h.currentFileTable
  obtain ⟨tab, entry, description, ht, he, hd, htarget⟩ := old
  exact ⟨tab, entry, description, table.trans ht, he,
    h.openFile_static hd (htarget ▸ static), htarget⟩

theorem kindStatic (pty : TtyId) (ckpt tok : FileId) (kind : FileKind) :
    Mallocng.StaticTarget (kind.target pty ckpt tok) := by
  cases kind
  all_goals first
    | exact .inr (.inl ⟨pty, rfl⟩)
    | exact .inl ⟨_, rfl⟩

theorem ttyLookup {c m m' H' depth} (h : Mallocng.HeapFrame c m m' H' depth) (id : TtyId) :
    m'.tty? id = m.tty? id := by
  unfold KernelData.tty?; rw [h.ttys]

/-- Recover a FILE field from the allocator's per-byte keep contract. This
also covers FILEs inside live heap allocations, where mappings may change. -/
theorem fieldKept {m m' : KernelData} {ranges : List Llama2c.Range} {p n off bits}
    (keep : Mallocng.BytesKept m m' ranges) (inside : (p,n) ∈ ranges) (fits : off+bits/8 ≤ n) :
    field m' p off bits = field m p off bits := by
  apply memLoad_congr
  intro j hj
  simpa only [BitVec.ofNat_add,BitVec.add_assoc] using keep _ inside (off+j) (by omega)

theorem pendingKept {m m' : KernelData} {ranges : List Llama2c.Range} {p}
    (keep : Mallocng.BytesKept m m' ranges) (stream : (p,fileBytes) ∈ ranges) :
    pending m' p = pending m p := by
  unfold pending
  rw [fieldKept keep stream (show 40+64/8 ≤ fileBytes by decide),
      fieldKept keep stream (show 56+64/8 ≤ fileBytes by decide)]

/-- The stable descriptor, input and output facts at a malloc or free return.
The caller includes stdout and stderr in its keep list so their pending bytes
can be added to the unchanged tty output. -/
theorem afterHeap {s owns files phase c o H' depth request}
    (inv : StdioInv s owns files phase c.call.mem) (post : Mallocng.HeapPost c o H' depth request)
    (out : (stdout,fileBytes) ∈ c.keep) (err : (stderr,fileBytes) ∈ c.keep) :
    (∀ fd ∈ ([0,1,2] : List Nat), DescriptorIs o.store fd (.tty s.pty)) ∧
    (∀ f ∈ files, DescriptorIs o.store f.kind.fd (f.kind.target s.pty s.ckpt s.tok)) ∧
    (∃ tty, o.store.tty? s.pty = some tty ∧ tty.canonical = true ∧
      tty.remainingInput = phase.queue s.systemLine s.userLine s.tail) ∧
    written s o.store + pending o.store stdout + pending o.store stderr ≤ Spec.Llama2c.outMax := by
  have tty := ttyLookup post.frame s.pty
  have already : written s o.store = written s c.call.mem := by unfold written; rw [tty]
  exact ⟨fun fd hfd => descriptors post.frame fd (.inr (.inl ⟨s.pty, rfl⟩)) (inv.staticFds fd hfd),
    fun f hf => descriptors post.frame _ (kindStatic _ _ _ _) (inv.heapFiles f hf).2.2.2,
    tty ▸ inv.queue,by rw [already,pendingKept post.keep out,pendingKept post.keep err]; exact inv.budget⟩

end FileHeap
end ProvableZdr.Llama2c.Musl.Stdio
