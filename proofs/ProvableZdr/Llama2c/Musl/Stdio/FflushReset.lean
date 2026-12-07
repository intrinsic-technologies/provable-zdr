import ProvableZdr.Llama2c.Musl.Stdio.FflushWindow
import ProvableZdr.Mallocng.MemOps

namespace ProvableZdr.Llama2c.Musl.Stdio.Fflush
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Reset (m : KernelData) (p : Ptr) : Prop where
  rpos : field m p 8 64=0
  rend : field m p 16 64=0
  wend : field m p 32 64=0
  wpos : field m p 40 64=0
  wbase : field m p 56 64=0

private theorem zeroPair {k : KernelData} {p : Ptr} (wr : Writable code k p 16) :
    let m := memStore k p (0 : BitVec 128)
    memLoad m p 64=0 ∧ memLoad m (p+8) 64=0 := by
  have lo := Mallocng.load_store128 (0 : BitVec 128) wr 0 (by decide)
  have hi := Mallocng.load_store128 (0 : BitVec 128) wr 8 (by decide)
  exact ⟨by simpa using lo,hi⟩

theorem reset {m p} (file : FileAccess m p) : Reset (cleared m p) p := by
  let a := memStore m (p+56) (0 : Ptr)
  let b := memStore a (p+32) (0 : BitVec 128)
  have fa := KeptBytes.store m (p+56) (0 : Ptr)
  have fb := KeptBytes.store a (p+32) (0 : BitVec 128)
  have fc := KeptBytes.store b (p+8) (0 : BitVec 128)
  have base : memLoad a (p+56) 64=0 := memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (file.writeAt 56 8 (by decide) (by decide))
  have ⟨we,wp⟩ := zeroPair (fa.writable (file.writeAt 32 16 (by decide) (by decide)))
  have ⟨rp,re⟩ := zeroPair ((fa.trans fb).writable (file.writeAt 8 16 (by decide) (by decide)))
  have end_ : field (cleared m p) p 16 64=0 := by
    change memLoad (cleared m p) (p+16) 64=0
    change memLoad (cleared m p) ((p+8)+8) 64=0 at re
    rwa [show p+8+8=p+16 by bv_omega] at re
  have pos : field b p 40 64=0 := by
    change memLoad b (p+40) 64=0
    change memLoad b ((p+32)+8) 64=0 at wp
    rwa [show p+32+8=p+40 by bv_omega] at wp
  have keep (off : Nat) (hi : off+8≤fileBytes) (away : 24≤off) : field (cleared m p) p off 64=field b p off 64 := by
    apply fc.load (file.readAt off 8 hi (by decide)).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' (fa.trans fb).space (file.apartAt off 8 8 16 hi (by decide) (by decide) (by decide) (.inr away))
  refine ⟨rp,end_,(keep 32 (by decide) (by decide)).trans we,(keep 40 (by decide) (by decide)).trans pos,?_⟩
  apply (keep 56 (by decide) (by decide)).trans
  apply Eq.trans _ base
  apply fb.load (n:=64) (file.readAt 56 8 (by decide) (by decide)).1
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  exact Apart.of_space' fa.space (file.apartAt 56 8 32 16 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem resetRep {m p kind} (file : FileAccess m p) (rep : FileRep m p kind) : FileRep (cleared m p) p kind := by
  have fr := clearFrame m p
  have z := reset file
  have rd {a n} (h : Readable m a n) := fr.readable h
  have wr {a n} (h : Writable code m a n) := fr.writable h
  have keep (off bits : Nat) (h : 0<bits/8 ∧ off+bits/8≤fileBytes ∧
      (off+bits/8≤56 ∨ 64≤off) ∧ (off+bits/8≤32 ∨ 48≤off) ∧ (off+bits/8≤8 ∨ 24≤off)) :
      field (cleared m p) p off bits=field m p off bits := by
    apply fr.load (file.readAt off _ h.2.1 h.1).1
    intro w hw; simp only [clearWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact file.apartAt off _ 56 8 h.2.1 (by decide) h.1 (by decide) h.2.2.1
    · exact file.apartAt off _ 32 16 h.2.1 (by decide) h.1 (by decide) h.2.2.2.1
    · exact file.apartAt off _ 8 16 h.2.1 (by decide) h.1 (by decide) h.2.2.2.2
  refine ⟨rep.nonnull,rd rep.readable,wr rep.writable,(keep 120 32 (by decide)).trans rep.descriptor,
    (keep 168 64 (by decide)).trans rep.getlnUnused,(keep 140 32 (by decide)).trans rep.lock,
    (fun err => (keep 144 32 (by decide)).trans (rep.stderrLbf err)),?_,?_,
    (keep 88 64 (by decide)).trans rep.buf,(keep 96 64 (by decide)).trans rep.size,rep.bufLow,rd rep.bufRead,wr rep.bufWrite,
    .inl ⟨z.rpos,z.rend⟩,.inl ⟨z.wbase,z.wpos,z.wend⟩,fun _ _ => z.wpos.trans z.wbase.symm,fun _ => z.rpos.trans z.rend.symm⟩
  · rw [keep 0 32 (by decide)]; exact rep.flags
  · cases kind <;> simpa only [Callbacks,keep 24 64 (by decide),keep 64 64 (by decide),keep 72 64 (by decide),keep 80 64 (by decide)] using rep.callbacks

end ProvableZdr.Llama2c.Musl.Stdio.Fflush
