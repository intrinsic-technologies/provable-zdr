import ProvableZdr.Llama2c.BuildTokenizer.Data
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Fread

namespace ProvableZdr.Llama2c.BuildTokenizer
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Calls.Tokenizer Basic.Frame

/-- Each completed pointer, score and piece lies away from these writes. A
    later score may be written elsewhere in the same score array. -/
structure RecordsApart (t : Tables) (m : KernelData) (n : Nat) (writes : List Range) : Prop where
  pointer : ∀ i<n, ∀ r∈writes, Apart m (t.cell i) 8 r.1 r.2
  score : ∀ i<n, ∀ r∈writes, Apart m (t.score i) 4 r.1 r.2
  piece : ∀ i<n, ∀ r∈writes, Apart m (t.ptr m i) ((Calls.Tokenizer.piece i).length+1) r.1 r.2

theorem Records.acrossWrites {t H m m' n E W} (h : Records t H m n) (heap : HeapInv E m H)
    (fr : Survives m m' W) (away : RecordsApart t m n W) : Records t H m' n := by
  have stable (i : Nat) (hi : i<n) : t.ptr m' i=t.ptr m i :=
    fr.load (Mapped.of_readable (h.operand heap hi).ptr) (away.pointer i hi)
  refine ⟨h.bound,h.vocab,h.scores,?_,fun i hi j hj ne => by
    rw [stable i hi,stable j hj]; exact h.distinct i hi j hj ne⟩
  intro i hi
  have e := h.entries i hi
  have table := (FileHeap.allocationAccess heap h.scores).1
  have bound := h.bound
  have addr : (t.score i).toNat=t.scores.toNat+4*i := toNat_add_ofNat table.1 (by omega : 4*i<128000)
  have scoreRead : Readable m (t.score i) 4 := table.sub (by omega) (by omega)
  have ptr := stable i hi
  have sc : memLoad m' (t.score i) 32=memLoad m (t.score i) 32 := fr.load (Mapped.of_readable scoreRead) (away.score i hi)
  refine ⟨ptr ▸ e.owned,?_,sc.trans e.score⟩
  rw [ptr]
  have rd := e.string.2.1
  refine ⟨e.string.1,fr.readable rd (away.piece i hi),?_⟩
  intro j hj
  have inPiece : j<(piece i).length+1 := by simpa using hj
  have addr := toNat_add_ofNat rd.1 inPiece
  have byte : Readable m (t.ptr m i+BitVec.ofNat 64 j) 1 := rd.sub (by omega) (by omega)
  have eq : memLoad m' (t.ptr m i+BitVec.ofNat 64 j) 8=memLoad m (t.ptr m i+BitVec.ofNat 64 j) 8 :=
    fr.load (Mapped.of_readable byte) (fun r hr => Survives.byte_apart inPiece (away.piece i hi r hr))
  exact eq.trans (e.string.2.2 j hj)

/-- Buffered copies and every regular-file refill preserve all completed
    records, whether the current one-item read succeeds or stops short. -/
theorem Records.afterRead {t H n E c o rs} (h : Records t H c.mem n) (heap : HeapInv E c.mem H)
    (ready : Fread.RegularReady c) (post : Fread.regularSpec.post c o rs)
    (stack : 256≤c.rsp.toNat) (file : (Fread.fp c).toNat+allocationBytes≤Memory.userLimit)
    (dest : (Fread.dst c).toNat+(Fread.size c).toNat≤Memory.userLimit)
    (fs : ∀ r∈freadWrites c, Apart c.mem (word c.args 53) 8 r.1 r.2)
    (away : RecordsApart t c.mem n (freadWrites c)) : Records t H o.store n :=
  h.acrossWrites heap (fread_survives ready post stack file dest fs) away

end ProvableZdr.Llama2c.BuildTokenizer
