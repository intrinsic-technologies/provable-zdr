import ProvableZdr.Llama2c.Musl.Stdio.Toread
import ProvableZdr.Llama2c.Musl.Stdio.RefillInv
import ProvableZdr.Mallocng.MemOps

namespace ProvableZdr.Llama2c.Musl.Stdio.Toread
open X86 X86Proofs X86Proofs.CFG LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Physical separation of the two writable regions from other persistent
streams and the stdio globals. The saved RBX slot may share a page with them. -/
structure Retained (c : Call) (files : List OpenFileSlot) : Prop where
  cells : ∀ r ∈ Refill.globalWords, ∀ w ∈ ([(c.rsp - 8, 8), (stdin, fileBytes)] : List Range),
    Apart c.mem r.1 (r.2/8) w.1 w.2
  streams : ∀ p, (p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) →
    ∀ w ∈ ([(c.rsp - 8, 8), (stdin, fileBytes)] : List Range), Apart c.mem p fileBytes w.1 w.2

private theorem pair {k : KernelData} {p : Ptr} (last : Ptr) (wr : Writable Img.code k (p+8) 16) :
    let m := memStore k (p+8) (Towrite.writePair last last)
    field m p 8 64 = last ∧ field m p 16 64 = last := by
  have lo := Mallocng.load_store128 (Towrite.writePair last last) wr 0 (by decide)
  have hi := Mallocng.load_store128 (Towrite.writePair last last) wr 8 (by decide)
  have a : p+8+BitVec.ofNat 64 0 = p+8 := by bv_omega
  have b : p+8+BitVec.ofNat 64 8 = p+16 := by bv_omega
  rw [a] at lo
  rw [b] at hi
  exact ⟨lo.trans (Mallocng.punpck_lane0 last),hi.trans (Mallocng.punpck_lane1 last)⟩

set_option maxHeartbeats 650000 in
/-- The five stores performed by the input transition set both read
pointers to the represented buffer's end and clear all output pointers. -/
theorem streamState {c : Call} {p : Ptr} {kind : FileKind} (room : Room c p) (rep : FileRep c.mem p kind) :
    let m := resetInput (clearOutput (setMode c p) p) p
    let limit := kind.buffer p + BitVec.ofNat 64 kind.capacity
    FileRep m p kind ∧ field m p 0 32 = field c.mem p 0 32 ∧
    field m p 8 64 = limit ∧ field m p 16 64 = limit := by
  let mode := memLoad c.mem (p+136) 32
  let a := setMode c p
  let b := memStore a (p+56) (0 : BitVec 64)
  let d := clearOutput a p
  let last := memLoad d (p+96) 64 + memLoad d (p+88) 64
  let m := resetInput d p
  let tailWrites : List (Nat × Nat) := [(136,4),(56,8),(32,16)]
  have sa := KeptBytes.store c.mem (c.rsp-8) (word c.args 3)
  have ma := KeptBytes.store (push c) (p+136) ((mode-1) ||| mode)
  have wb := KeptBytes.store a (p+56) (0 : BitVec 64)
  have wd := KeptBytes.store b (p+32) (0 : BitVec 128)
  have wi := KeptBytes.store d (p+8) (Towrite.writePair last last)
  have before := ((sa.trans ma).trans wb).trans wd
  have prior (off bits : Nat) (lo : 0 < bits/8) (hi : off+bits/8 ≤ 232)
      (away : ∀ w ∈ tailWrites, off+bits/8 ≤ w.1 ∨ w.1+w.2 ≤ off) :
      field d p off bits = field c.mem p off bits := by
    apply before.load (room.file.readAt off _ hi lo).1
    intro w hw
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact (room.file.apartFrame room.slotFile off _ hi lo).symm
    · exact room.file.apartAt off _ 136 4 hi (by decide) lo (by decide) (away (136,4) (by decide))
    · exact room.file.apartAt off _ 56 8 hi (by decide) lo (by decide) (away (56,8) (by decide))
    · exact room.file.apartAt off _ 32 16 hi (by decide) lo (by decide) (away (32,16) (by decide))
  have stable (off bits : Nat) (lo : 0 < bits/8) (hi : off+bits/8 ≤ 232)
      (away : ∀ w ∈ tailWrites, off+bits/8 ≤ w.1 ∨ w.1+w.2 ≤ off)
      (outside : off+bits/8 ≤ 8 ∨ 24 ≤ off) : field m p off bits = field c.mem p off bits := by
    apply (wi.load (n := bits) (room.file.readAt off _ hi lo).1 ?_).trans (prior off bits lo hi away)
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' before.space (room.file.apartAt off _ 8 16 hi (by decide) lo (by decide) outside)
  have endEq : last = kind.buffer p + BitVec.ofNat 64 kind.capacity := by
    have size : field d p 96 64 = BitVec.ofNat 64 kind.capacity := (prior 96 64 (by decide) (by decide) (by decide)).trans rep.size
    have buf := (prior 88 64 (by decide) (by decide) (by decide)).trans rep.buf
    change field d p 96 64 + field d p 88 64 = _; rw [size,buf,BitVec.add_comm]
  have write := before.writable (room.file.writeAt 8 16 (by decide) (by decide))
  have ⟨pos,end_⟩ : field m p 8 64 = last ∧ field m p 16 64 = last := pair last write
  change field m p 8 64 = last at pos
  change field m p 16 64 = last at end_
  have out0 := Mallocng.load_store128 (0 : BitVec 128) (((sa.trans ma).trans wb).writable
    (room.file.writeAt 32 16 (by decide) (by decide))) 0 (by decide)
  have out1 := Mallocng.load_store128 (0 : BitVec 128) (((sa.trans ma).trans wb).writable
    (room.file.writeAt 32 16 (by decide) (by decide))) 8 (by decide)
  have after (off : Nat) (hi : off+8 ≤ 232) (apart : 24 ≤ off) :
      field m p off 64 = field d p off 64 := by
    apply wi.load (room.file.readAt off 8 hi (by decide)).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' before.space (room.file.apartAt off 8 8 16 hi (by decide) (by decide) (by decide) (.inr apart))
  have base : field m p 56 64 = 0 := by
    rw [after 56 (by decide) (by decide)]
    apply (wd.load (n := 64) (room.file.readAt 56 8 (by decide) (by decide)).1 ?_).trans
      (memLoad_memStore_kernel Img.code a _ (by decide) (by decide) _ ((sa.trans ma).writable
        (room.file.writeAt 56 8 (by decide) (by decide))))
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' ((sa.trans ma).trans wb).space
      (room.file.apartAt 56 8 32 16 (by decide) (by decide) (by decide) (by decide) (by decide))
  change memLoad d ((p+32)+0) 64=(0 : Ptr) at out0
  rw [show (p+32)+0=p+32 by bv_omega] at out0
  change memLoad d ((p+32)+8) 64=(0 : Ptr) at out1
  rw [show (p+32)+8=p+40 by bv_omega] at out1
  have wend : field m p 32 64 = 0 := (after 32 (by decide) (by decide)).trans out0
  have wpos : field m p 40 64 = 0 := (after 40 (by decide) (by decide)).trans out1
  have frame := before.trans wi
  have flags := stable 0 32 (by decide) (by decide) (by decide) (by decide)
  have flagsOk := (congrArg (fun f : BitVec 32 => f &&& ~~~48) flags).trans rep.flags
  change FileRep m p kind ∧ field m p 0 32 = field c.mem p 0 32 ∧
    field m p 8 64 = kind.buffer p + BitVec.ofNat 64 kind.capacity ∧ field m p 16 64 = kind.buffer p + BitVec.ofNat 64 kind.capacity
  refine ⟨⟨rep.nonnull,frame.readable rep.readable,frame.writable rep.writable,?_,?_,?_,?_,flagsOk,?_,
    ?_,?_,rep.bufLow,frame.readable rep.bufRead,frame.writable rep.bufWrite,?_,.inl ⟨base,wpos,wend⟩,
    fun _ _ => wpos.trans base.symm,fun _ => pos.trans end_.symm⟩,flags,pos.trans endEq,end_.trans endEq⟩
  · exact (stable 120 32 (by decide) (by decide) (by decide) (by decide)).trans rep.descriptor
  · exact (stable 168 64 (by decide) (by decide) (by decide) (by decide)).trans rep.getlnUnused
  · exact (stable 140 32 (by decide) (by decide) (by decide) (by decide)).trans rep.lock
  · exact fun err => (stable 144 32 (by decide) (by decide) (by decide) (by decide)).trans (rep.stderrLbf err)
  · have closeEq := stable 24 64 (by decide) (by decide) (by decide) (by decide)
    have seekEq := stable 80 64 (by decide) (by decide) (by decide) (by decide)
    have readEq := stable 64 64 (by decide) (by decide) (by decide) (by decide)
    have writeEq := stable 72 64 (by decide) (by decide) (by decide) (by decide)
    cases kind <;> simpa only [Callbacks,closeEq,seekEq,readEq,writeEq] using rep.callbacks
  · exact (stable 88 64 (by decide) (by decide) (by decide) (by decide)).trans rep.buf
  · exact (stable 96 64 (by decide) (by decide) (by decide) (by decide)).trans rep.size
  · apply Or.inr
    rw [pos.trans endEq,end_.trans endEq]
    have low := rep.bufLow
    change (kind.buffer p).toNat + kind.capacity ≤ 0x800000000000 at low
    have cap : (BitVec.ofNat 64 kind.capacity).toNat = kind.capacity := Nat.mod_eq_of_lt (by omega)
    change (kind.buffer p).toNat ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
    bv_omega

theorem state {c : Call} (room : Room c stdin) (rep : FileRep c.mem stdin .stdin) :
    let m := resetInput (clearOutput (setMode c stdin) stdin) stdin
    FileRep m stdin .stdin ∧ field m stdin 0 32 = field c.mem stdin 0 32 ∧
    field m stdin 8 64 = FileKind.buffer stdin .stdin + 1024 ∧
    field m stdin 16 64 = FileKind.buffer stdin .stdin + 1024 := streamState room rep

/-- The read transition drains stdin to the end of its buffer and preserves
the current input phase, including sticky EOF, under the caller's frame. -/
theorem preserve {c o s H files phase} (post : spec.post c o) (ptr : word c.args 7 = stdin)
    (room : Room c stdin) (inv : StdioInv s (FileHeap.owns H) files phase c.mem) (away : Retained c files) :
    StdioInv s (FileHeap.owns H) files phase o.store ∧
    field o.store stdin 8 64 = FileKind.buffer stdin .stdin + 1024 ∧
    field o.store stdin 16 64 = FileKind.buffer stdin .stdin + 1024 := by
  obtain ⟨_,store,_,frame⟩ := post
  rw [ptr] at store frame
  have actual : FileRep o.store stdin .stdin ∧ field o.store stdin 0 32 = field c.mem stdin 0 32 ∧
      field o.store stdin 8 64 = FileKind.buffer stdin .stdin + 1024 ∧
      field o.store stdin 16 64 = FileKind.buffer stdin .stdin + 1024 := by
    rw [store]; exact state room inv.staticIn
  obtain ⟨rep,flags,pos,last⟩ := actual
  refine ⟨?_,pos,last⟩
  obtain ⟨back,eq⟩ := frame.eq
  apply Refill.preserve inv frame.space (by rw [eq]; rfl) (by rw [eq])
  · intro p bits hr
    have low : ∀ r ∈ Refill.globalWords, r.1.toNat + r.2/8 ≤ Memory.userLimit := by decide +kernel
    exact frame.load (low (p,bits) hr) (away.cells _ hr)
  · intro p kind f off bits bounds member
    have start := toNat_add_ofNat f.readable.1 (show off < fileBytes by omega)
    have limit := f.readable.1
    apply frame.load (by rw [start]; omega)
    intro w hw
    exact ((away.streams p member w hw).symm.sub limit (by rw [start]; omega) (by rw [start]; omega)).symm
  · exact rep
  · exact inv.phaseValid
  · rw [eq]; exact inv.queue
  · rw [flags]; exact inv.eofFlag
  · exact fun _ => pos.trans last.symm
  · rw [eq]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Toread
