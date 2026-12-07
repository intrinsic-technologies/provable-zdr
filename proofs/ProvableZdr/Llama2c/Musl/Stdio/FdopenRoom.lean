import ProvableZdr.Llama2c.Musl.Stdio.FdopenRep

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev StackSlot := Fin 6
def Allowed (b : Call) (p : Ptr) (r : Range) := r=(p,232) ∨ ∃ i : StackSlot, r=(slot b i,8)

/-- Live "rb", the allowed-mode table, libc's thread flag and the constant
read callback must survive both the FILE stores and the two nested searches. -/
structure HeaderRoom (c : Call) (p : Ptr) (b : Call) : Prop where
  layout : ModeSearch.Layout 5 b (mode c)
  file : FileHeap.Storage b.mem p
  fileStack : ∀ i : StackSlot, Apart b.mem p 232 (slot b i) 8
  tableFile : Apart b.mem ModeSearch.allowed 8 p 232
  modeFile : Apart b.mem (mode c) 10 p 232
  globals : ∀ x∈[(threaded,1),(readPtr,8)], ∀ r, Allowed b p r → Apart b.mem x.1 x.2 r.1 r.2
  threadRead : Readable b.mem threaded 1
  single : memLoad b.mem threaded 8=0
  reader : Readable b.mem readPtr 8
  value : memLoad b.mem readPtr 64=0x40ef2c

theorem HeaderRoom.advance {c p b d xs} (h : HeaderRoom c p b) (kept : KeptBytes b.mem d.mem xs) (sp : d.rsp=b.rsp)
    (writes : ∀ x∈xs, Allowed b p x) : HeaderRoom c p d := by
  have slots (i : StackSlot) : slot d i=slot b i := by simp only [slot,sp]
  have sep (q : Ptr) (n : Nat) (file : Apart b.mem q n p 232)
      (stack : ∀ i : StackSlot, Apart b.mem q n (slot b i) 8) (r : Range) (hr : r∈xs) : Apart b.mem q n r.1 r.2 := by
    rcases writes r hr with rfl|⟨i,rfl⟩
    · exact file
    · exact stack i
  have byte (q : Ptr) (n i : Nat) (rd : Readable b.mem q n) (file : Apart b.mem q n p 232)
      (stack : ∀ j : StackSlot, Apart b.mem q n (slot b j) 8) (inside : i<n) :
      memLoad d.mem (q+BitVec.ofNat 64 i) 8=memLoad b.mem (q+BitVec.ofNat 64 i) 8 := by
    have a := toNat_add_ofNat rd.1 inside
    apply kept.load (by have := rd.1; omega)
    intro r hr; exact ((sep q n file stack r hr).symm.sub rd.1 (by omega) (by omega)).symm
  have tab := byte _ _ 0 h.layout.literals.tableRead h.tableFile h.layout.tableApart (by decide)
  have lit := byte _ _ 0 h.layout.literals.modeRead h.modeFile h.layout.modeApart (by decide)
  simp at tab lit
  have storage := h.file
  refine ⟨⟨⟨?_,?_,?_⟩,⟨kept.readable h.layout.literals.tableRead,tab.trans h.layout.literals.tableHead,
    kept.readable h.layout.literals.modeRead,lit.trans h.layout.literals.readMode,
    (byte _ _ 1 h.layout.literals.modeRead h.modeFile h.layout.modeApart (by decide)).trans h.layout.literals.binary,
    (byte _ _ 2 h.layout.literals.modeRead h.modeFile h.layout.modeApart (by decide)).trans h.layout.literals.nul⟩,?_,?_⟩,
    ⟨storage.nonnull,storage.aligned,WriteRequest.fileAccessOfSpace storage.header kept.space,kept.readable storage.bufferRead,
     kept.writable storage.bufferWrite,Apart.of_space' kept.space storage.separate⟩,?_,Apart.of_space' kept.space h.tableFile,
    Apart.of_space' kept.space h.modeFile,?_,kept.readable h.threadRead,?_,kept.readable h.reader,?_⟩
  · intro i; rw [slots]; exact kept.readable (h.layout.room.read i)
  · intro i hi; rw [slots]; exact kept.writable (h.layout.room.write i hi)
  · intro i j ne; rw [slots,slots]; exact Apart.of_space' kept.space (h.layout.room.apart i j ne)
  · intro i; rw [slots]; exact Apart.of_space' kept.space (h.layout.tableApart i)
  · intro i; rw [slots]; exact Apart.of_space' kept.space (h.layout.modeApart i)
  · intro i; rw [slots]; exact Apart.of_space' kept.space (h.fileStack i)
  · intro x hx r hr
    apply Apart.of_space' kept.space (h.globals x hx r ?_)
    rcases hr with rfl|⟨i,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨i,by rw [slots]⟩
  · exact (kept.load h.threadRead.1 (fun r hr => h.globals (threaded,1) (by simp) r (writes r hr))).trans h.single
  · exact (kept.load h.reader.1 (fun r hr => h.globals (readPtr,8) (by simp) r (writes r hr))).trans h.value

theorem HeaderRoom.saved {c p b} (h : HeaderRoom c p b) (xs : List (StackSlot × Ptr)) (v : Regs)
    (sp : word v 4=b.rsp) : HeaderRoom c p ⟨v,save b xs b.mem⟩ := by
  refine h.advance (save_kept b xs b.mem) sp ?_
  intro _ hr; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr; exact .inr ⟨x.1,rfl⟩

theorem HeaderRoom.stored {c p b d} (h : HeaderRoom c p b) (kept : KeptBytes b.mem d.mem [(p,232)]) (sp : d.rsp=b.rsp) :
    HeaderRoom c p d := h.advance kept sp (by intro r hr; exact .inl (List.mem_singleton.mp hr))

theorem HeaderRoom.savedField {c p b} (h : HeaderRoom c p b) (xs : List (StackSlot × Ptr)) (off len : Nat)
    (pos : 0<len) (fit : off+len≤232) :
    field (save b xs b.mem) p off (8*len)=field b.mem p off (8*len) := by
  have f := h.file.header
  apply (save_kept b xs b.mem).load (by simpa using (f.readAt off len fit pos).1)
  intro _ hr; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  simpa using (f.apartFrame (h.fileStack x.1).symm off len fit pos).symm

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
