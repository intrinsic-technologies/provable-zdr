import ProvableZdr.Llama2c.BuildTokenizer.Data
import ProvableZdr.Llama2c.BuildTokenizer.FreeEdges
import ProvableZdr.Llama2c.Musl.Stdio.HeapKeptRange

namespace ProvableZdr.Llama2c.BuildTokenizer.Free
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio

structure Plan where
  outer : Call
  env : HeapEnv
  initial : HeapState
  tables : Tables
  sorted : BitVec 64
  tid : Tid
  frame : KernelData → HeapState → Prop

def Plan.obj (p : Plan) := word p.outer.args 7
def Plan.bank (p : Plan) := p.outer.rsp-16
def Plan.sp (p : Plan) := p.outer.rsp-24
def Plan.piece (p : Plan) (i : Nat) := p.tables.ptr p.outer.mem i
def Plan.address (p : Plan) (i : Nat) : BitVec 64 :=
  if i<32000 then p.piece i else if i=32000 then p.tables.vocab else if i=32001 then p.tables.scores else p.sorted

def Plan.remaining (p : Plan) : Nat → List Range
  | 0 => p.initial.allocs
  | n+1 => (p.remaining n).filter (·.1 != p.address n)

/-- The tokenizer object and the caller's saved words are outside the heap.
    The initial 32,000 pointers are read only while their table remains live. -/
structure MemoryAt (p : Plan) (i : Nat) (m : KernelData) : Prop where
  object : Readable m p.obj 32
  table : memLoad m p.obj 64=p.tables.vocab
  score : memLoad m (p.obj+8) 64=p.tables.scores
  sorted : memLoad m (p.obj+16) 64=p.sorted
  count : memLoad m (p.obj+24) 32=32000
  bank : Readable m p.bank 24
  bx : memLoad m p.bank 64=word p.outer.args 3
  bp : memLoad m (p.bank+8) 64=word p.outer.args 5
  ret : memLoad m (p.bank+16) 64=p.outer.ret
  vocab : i<32000 → Readable m p.tables.vocab 256000
  cells : ∀ j, i≤j → j<32000 → p.tables.ptr m j=p.piece j

/-- Each protected byte in the original caller words or the tokenizer
    object survives the hardware push and at the allocator return. -/
theorem MemoryAt.transport {p i j m k} (old : MemoryAt p i m) (le : i≤j)
    (rd : Readable k p.obj 32) (bank : Readable k p.bank 24)
    (obj : ∀ off bits, off+bits/8≤32 → field k p.obj off bits=field m p.obj off bits)
    (stk : ∀ off bits, off+bits/8≤24 → field k p.bank off bits=field m p.bank off bits)
    (vocab : j<32000 → Readable k p.tables.vocab 256000)
    (table : ∀ n, j≤n → n<32000 → p.tables.ptr k n=p.tables.ptr m n) : MemoryAt p j k := by
  have o0 : memLoad k p.obj 64=memLoad m p.obj 64 := by simpa [field] using obj 0 64 (by decide)
  have s0 : memLoad k p.bank 64=memLoad m p.bank 64 := by simpa [field] using stk 0 64 (by decide)
  exact ⟨rd,o0.trans old.table,(obj 8 64 (by decide)).trans old.score,(obj 16 64 (by decide)).trans old.sorted,
    (obj 24 32 (by decide)).trans old.count,bank,s0.trans old.bx,(stk 8 64 (by decide)).trans old.bp,
    (stk 16 64 (by decide)).trans old.ret,vocab,fun n lo hi => (table n lo hi).trans (old.cells n (Nat.le_trans le lo) hi)⟩

structure GuardApart (p : Plan) (i : Nat) (m : KernelData) (q : BitVec 64) : Prop where
  obj : Apart m p.obj 32 q 8
  bank : Apart m p.bank 24 q 8
  table : i<32000 → Apart m p.tables.vocab 256000 q 8

private theorem keptWord {m k addr len q} (old : Readable m addr len) (fr : KeptBytes m k [(q,8)])
    (apart : Apart m addr len q 8) {off bits} (fit : off+bits/8≤len) (pos : 0<bits/8) :
    field k addr off bits=field m addr off bits := by
  have a := toNat_add_ofNat old.1 (by omega : off<len)
  have bound := old.1
  exact fr.load (by change (addr+BitVec.ofNat 64 off).toNat+bits/8≤Memory.userLimit; omega)
    (fun z hz => List.mem_singleton.mp hz ▸ (apart.symm.sub old.1 (by omega) (by omega)).symm)

theorem MemoryAt.push {p i m q} (old : MemoryAt p i m) (g : GuardApart p i m q) (guard : BitVec 64) :
    MemoryAt p i (memStore m q guard) := by
  let fr := KeptBytes.store m q guard
  have keep {addr len} (r : Readable m addr len) (a : Apart m addr len q 8) (off bits) (fit : off+bits/8≤len) :
      field (memStore m q guard) addr off bits=field m addr off bits := by
    by_cases pos : 0<bits/8
    · exact keptWord r fr a fit pos
    · apply memLoad_congr; intro n hn; omega
  apply old.transport (Nat.le_refl _) (fr.readable old.object) (fr.readable old.bank) (keep old.object g.obj) (keep old.bank g.bank)
    (fun hi => fr.readable (old.vocab hi))
  intro n lo hi
  exact keep (old.vocab (by omega)) (g.table (by omega)) (8*n) 64 (by omega)

/-- The public free post preserves the tokenizer object and caller spills
    in `keep` and the still-needed vocabulary pointer table in live allocations. -/
theorem MemoryAt.afterFree {p i hc o H} (old : MemoryAt p i hc.call.mem) (post : HeapPost hc o H freeScratch none)
    (kept : BytesKept hc.call.mem o.store H.allocs) (obj : (p.obj,32)∈hc.keep) (bank : (p.bank,24)∈hc.keep)
    (owned : i+1<32000 → (p.tables.vocab,256000)∈H.allocs) : MemoryAt p (i+1) o.store := by
  apply old.transport (Nat.le_succ _) (post.keepAfter _ obj).2 (post.keepAfter _ bank).2
    (fun off bits fit => FileHeap.fieldKept post.keep obj fit) (fun off bits fit => FileHeap.fieldKept post.keep bank fit)
    (fun hi => (FileHeap.allocationAccess post.inv (owned hi)).1)
  intro n lo hi
  exact FileHeap.fieldKept (off:=8*n) (bits:=64) kept (owned (by omega)) (by omega)

end ProvableZdr.Llama2c.BuildTokenizer.Free
