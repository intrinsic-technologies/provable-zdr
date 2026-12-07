import ProvableZdr.Llama2c.Musl.Stdio.InvMemory
import ProvableZdr.Llama2c.Musl.Stdio.Heap

namespace ProvableZdr.Llama2c.Musl.Stdio.Refill
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

def globalWords : List (Ptr × Nat) :=
  [(0x416fc8,64),(0x417108,64),(0x416fd0,64),(0x417208,64),(0x416fc0,64),(0x417008,64),
   (0x417361,8),(0x417363,8),(0x4177b8,32),(0x4177c0,64)]

/-- Carry the global invariant across an operation that updates the represented streams. -/
theorem preserveWithBudget {s : Session} {H files} {old new : InputPhase} {k m}
    (inv : StdioInv s (FileHeap.owns H) files old k) (view : Memory.space m = Memory.space k)
    (desc : ∀ {fd target}, DescriptorIs k fd target → DescriptorIs m fd target)
    (cell : ∀ {p bits}, (p,bits) ∈ globalWords → memLoad m p bits = memLoad k p bits)
    (streams : ∀ {p kind}, FileRep k p kind →
      (p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) → FileRep m p kind)
    (linksOut : ∀ f ∈ files, ∀ off ∈ [104,112], field m f.ptr off 64 = field k f.ptr off 64)
    (stdinRep : FileRep m stdin .stdin) (valid : new.valid s.systemLine s.userLine)
    (queue : ∃ tty, m.tty? s.pty = some tty ∧ tty.canonical = true ∧ tty.remainingInput = new.queue s.systemLine s.userLine s.tail)
    (flags : new = .eof ↔ (field m stdin 0 32 &&& 16) ≠ 0)
    (drained : new = .eof → field m stdin 8 64 = field m stdin 16 64)
    (budget : written s m + pending m stdout + pending m stderr ≤ Spec.Llama2c.outMax) : StdioInv s (FileHeap.owns H) files new m := by
  have rd {p n} (r : Readable k p n) : Readable m p n := ⟨r.1,Accessible.of_space' view r.2⟩
  have wr {p n} (r : Writable Img.code k p n) : Writable Img.code m p n :=
    ⟨r.1,Accessible.of_space' view r.2.1,fun j hj => Apart.of_space' view (r.2.2 j hj)⟩
  have links (xs : List OpenFileSlot) (sub : ∀ f ∈ xs, f ∈ files) (prev head : Ptr) :
      Linked k prev head xs → Linked m prev head xs := by
    induction xs generalizing prev head with
    | nil => exact id
    | cons f xs ih =>
      rintro ⟨eq,prior,tail⟩
      have h := sub f (List.mem_cons_self ..)
      exact ⟨eq,(linksOut f h 104 (by decide)).trans prior,by
        rw [linksOut f h 112 (by decide)]; exact ih (fun g hg => sub g (.tail _ hg)) _ _ tail⟩
  refine ⟨stdinRep,streams inv.staticOut (.inl rfl),streams inv.staticErr (.inr (.inl rfl)),?_,
    fun fd h => desc (inv.staticFds fd h),⟨rd inv.noThreads.1,(cell (by decide)).trans inv.noThreads.2⟩,
    ⟨rd inv.needLocks.1,(cell (by decide)).trans inv.needLocks.2⟩,⟨rd inv.listLock.1,(cell (by decide)).trans inv.listLock.2⟩,
    ⟨rd inv.listHead.1,wr inv.listHead.2⟩,?_,inv.distinct,inv.kinds,inv.two,?_,
    fun f hf g hg ne => Apart.of_space' view (inv.slotsApart f hf g hg ne),
    fun f hf r hr => Apart.of_space' view (inv.staticApart f hf r hr),valid,queue,flags,drained,?_⟩
  · intro p hp
    have where_ : (p.1,64) ∈ globalWords := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact ⟨rd (inv.references p hp).1,(cell where_).trans (inv.references p hp).2⟩
  · rw [cell (p:=0x4177c0) (bits:=64) (by decide)]
    exact links files (fun _ h => h) _ _ inv.links
  · intro f h
    obtain ⟨kind,owned,file,fd⟩ := inv.heapFiles f h
    exact ⟨kind,owned,streams file (.inr (.inr ⟨f,h,rfl⟩)),desc fd⟩
  · exact budget

/-- A read leaves the pending and observed output byte counts unchanged. -/
theorem preserveDescriptors {s : Session} {H files} {old new : InputPhase} {k m}
    (inv : StdioInv s (FileHeap.owns H) files old k) (view : Memory.space m = Memory.space k)
    (desc : ∀ {fd target}, DescriptorIs k fd target → DescriptorIs m fd target)
    (cell : ∀ {p bits}, (p,bits) ∈ globalWords → memLoad m p bits = memLoad k p bits)
    (streams : ∀ {p kind}, FileRep k p kind →
      (p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) → FileRep m p kind)
    (linksOut : ∀ f ∈ files, ∀ off ∈ [104,112], field m f.ptr off 64 = field k f.ptr off 64)
    (pendingOut : ∀ p ∈ [stdout,stderr], pending m p = pending k p)
    (stdinRep : FileRep m stdin .stdin) (valid : new.valid s.systemLine s.userLine)
    (queue : ∃ tty, m.tty? s.pty = some tty ∧ tty.canonical = true ∧ tty.remainingInput = new.queue s.systemLine s.userLine s.tail)
    (flags : new = .eof ↔ (field m stdin 0 32 &&& 16) ≠ 0)
    (drained : new = .eof → field m stdin 8 64 = field m stdin 16 64)
    (budget : written s m = written s k) : StdioInv s (FileHeap.owns H) files new m := by
  apply preserveWithBudget inv view desc cell streams linksOut stdinRep valid queue flags drained
  rw [budget,pendingOut stdout (by decide),pendingOut stderr (by decide)]
  exact inv.budget

/-- A transfer with unchanged descriptor tables retains each descriptor witness. -/
theorem preserveStreams {s : Session} {H files} {old new : InputPhase} {k m}
    (inv : StdioInv s (FileHeap.owns H) files old k) (view : Memory.space m = Memory.space k)
    (table : m.currentFileTable? = k.currentFileTable?) (opened : m.openFiles = k.openFiles)
    (cell : ∀ {p bits}, (p,bits) ∈ globalWords → memLoad m p bits = memLoad k p bits)
    (streams : ∀ {p kind}, FileRep k p kind →
      (p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) → FileRep m p kind)
    (linksOut : ∀ f ∈ files, ∀ off ∈ [104,112], field m f.ptr off 64 = field k f.ptr off 64)
    (pendingOut : ∀ p ∈ [stdout,stderr], pending m p = pending k p)
    (stdinRep : FileRep m stdin .stdin) (valid : new.valid s.systemLine s.userLine)
    (queue : ∃ tty, m.tty? s.pty = some tty ∧ tty.canonical = true ∧ tty.remainingInput = new.queue s.systemLine s.userLine s.tail)
    (flags : new = .eof ↔ (field m stdin 0 32 &&& 16) ≠ 0)
    (drained : new = .eof → field m stdin 8 64 = field m stdin 16 64)
    (budget : written s m = written s k) : StdioInv s (FileHeap.owns H) files new m := by
  have desc {fd target} (h : DescriptorIs k fd target) : DescriptorIs m fd target := by
    obtain ⟨tab,entry,file,selected,slot,found,kind⟩ := h
    exact ⟨tab,entry,file,table.trans selected,slot,opened ▸ found,kind⟩
  apply preserveDescriptors inv view (fun h => desc h) cell streams linksOut pendingOut stdinRep valid queue flags drained budget

/-- Common propagation of FILE and allocator state for a stdin refill. Only
the changed input FILE, input phase and tty effects depend on which read ran. -/
theorem preserve {s : Session} {H files} {old new : InputPhase} {k m}
    (inv : StdioInv s (FileHeap.owns H) files old k) (view : Memory.space m = Memory.space k)
    (table : m.currentFileTable? = k.currentFileTable?) (opened : m.openFiles = k.openFiles)
    (cell : ∀ {p bits}, (p,bits) ∈ globalWords → memLoad m p bits = memLoad k p bits)
    (fields : ∀ {p kind}, FileRep k p kind → ∀ {off bits}, 0 < bits/8 ∧ off+bits/8 ≤ fileBytes →
      (p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) → field m p off bits = field k p off bits)
    (stdinRep : FileRep m stdin .stdin) (valid : new.valid s.systemLine s.userLine)
    (queue : ∃ tty, m.tty? s.pty = some tty ∧ tty.canonical = true ∧ tty.remainingInput = new.queue s.systemLine s.userLine s.tail)
    (flags : new = .eof ↔ (field m stdin 0 32 &&& 16) ≠ 0)
    (drained : new = .eof → field m stdin 8 64 = field m stdin 16 64)
    (budget : written s m = written s k) : StdioInv s (FileHeap.owns H) files new m := by
  have inode {p kind} (file : FileRep k p kind) (member : p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) : FileRep m p kind := by
    apply file.ofFieldsWithFlags view
    · rw [fields file (off:=0) (bits:=32) (by decide) member]; exact file.flags
    · intro off bits bounds
      exact fields file bounds.2 member
  apply preserveStreams inv view table opened cell inode _ _ stdinRep valid queue flags drained budget
  · intro f hf off ho
    have rep := (inv.heapFiles f hf).2.2.1
    apply fields rep _ (.inr (.inr ⟨f,hf,rfl⟩))
    rcases List.mem_cons.mp ho with rfl|ho
    · decide
    · obtain rfl := List.mem_singleton.mp ho; decide
  · intro p hp
    have keep {p kind} (file : FileRep k p kind) (member : p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) :
        pending m p = pending k p := by
      unfold pending
      rw [fields file (off:=40) (bits:=64) (by decide) member,fields file (off:=56) (bits:=64) (by decide) member]
    rcases List.mem_cons.mp hp with rfl|hp
    · exact keep inv.staticOut (.inl rfl)
    · obtain rfl := List.mem_singleton.mp hp; exact keep inv.staticErr (.inr (.inl rfl))

end ProvableZdr.Llama2c.Musl.Stdio.Refill
