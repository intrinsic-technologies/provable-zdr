import ProvableZdr.Llama2c.Musl.Stdio.WriteReset
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords

namespace ProvableZdr.Llama2c.Musl.Stdio.Towrite
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev markedWrites (p : Ptr) : List Range := [(p+136,4)]
abbrev windowWrites (p : Ptr) : List Range := [(p+8,16),(p+56,8),(p+32,16)]
abbrev win (m : KernelData) (p : Ptr) := asWriter (markMode m p) p
abbrev writes (p : Ptr) := markedWrites p++windowWrites p

theorem markFrame (m : KernelData) (p : Ptr) : KeptBytes m (markMode m p) (markedWrites p) := KeptBytes.store _ _ _

theorem windowFrame (m : KernelData) (p : Ptr) : KeptBytes m (asWriter m p) (windowWrites p) := by
  let buf := field m p 88 64
  let last := field m p 96 64+buf
  exact ((KeptBytes.store m (p+8) (0 : BitVec 128)).trans (KeptBytes.store _ (p+56) buf)).trans
    (KeptBytes.store _ (p+32) (writePair last buf))

theorem frame (m : KernelData) (p : Ptr) : KeptBytes m (win m p) (writes p) := (markFrame m p).trans (windowFrame _ _)

theorem markedRep {m p k} (file : FileAccess m p) (rep : FileRep m p k) : FileRep (markMode m p) p k := by
  have fr := markFrame m p
  apply rep.words (fr.readable rep.readable) (fr.writable rep.writable) (fr.readable rep.bufRead) (fr.writable rep.bufWrite)
  intro off bits inside
  have fit := repWordsFit _ inside
  have clean : ∀ x∈repWords, x.1+x.2/8≤136 ∨ 140≤x.1 := by decide
  apply fr.load (file.readAt off _ fit.2 fit.1).1
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  exact file.apartAt off _ 136 4 fit.2 (by decide) fit.1 (by decide) (clean _ inside)

theorem readZero {m p} (file : FileAccess m p) :
    field (asWriter m p) p 8 64=0 ∧ field (asWriter m p) p 16 64=0 := by
  let first := field m p 88 64
  let last := field m p 96 64+first
  let read_ := memStore m (p+8) (0 : BitVec 128)
  have base := KeptBytes.store m (p+8) (0 : BitVec 128)
  have fr : KeptBytes read_ (asWriter m p) [(p+56,8),(p+32,16)] :=
    (KeptBytes.store read_ (p+56) first).trans (KeptBytes.store _ (p+32) (writePair last first))
  have keep (off : Nat) (where_ : off=8 ∨ off=16) : field (asWriter m p) p off 64=field read_ p off 64 := by
    apply fr.load (file.readAt off 8 (by rcases where_ with rfl|rfl <;> decide) (by decide)).1
    intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · apply Apart.of_space' base.space; apply file.apartAt off 8 56 8 <;> rcases where_ with rfl|rfl <;> decide
    · apply Apart.of_space' base.space; apply file.apartAt off 8 32 16 <;> rcases where_ with rfl|rfl <;> decide
  have wr := file.writeAt 8 16 (by decide) (by decide)
  have lo := Mallocng.load_store128 (0 : BitVec 128) wr 0 (by decide)
  have hi := Mallocng.load_store128 (0 : BitVec 128) wr 8 (by decide)
  rw [keep 8 (.inl rfl),keep 16 (.inr rfl)]
  refine ⟨by simpa [field,read_] using lo,?_⟩
  change memLoad read_ (p+8+BitVec.ofNat 64 8) 64=0 at hi
  rw [show p+8+BitVec.ofNat 64 8=p+16 by bv_omega] at hi; exact hi

theorem asRep {m p k} (file : FileAccess m p) (rep : FileRep m p k) :
    FileRep (asWriter m p) p k ∧ pending (asWriter m p) p=0 := by
  let buf := field m p 88 64
  let last := field m p 96 64+buf
  have fr := windowFrame m p
  have z := readZero file
  have clear := KeptBytes.store m (p+8) (0 : BitVec 128)
  have w : WriteRequest.Reset (asWriter m p) p buf last := WriteRequest.resetWindow (WriteRequest.fileAccessOfSpace file clear.space) _ _
  have keep (off bits : Nat) (fit : 0<bits/8 ∧ off+bits/8≤fileBytes ∧
      (off+bits/8≤8 ∨ 24≤off) ∧ (off+bits/8≤56 ∨ 64≤off) ∧ (off+bits/8≤32 ∨ 48≤off)) :
      field (asWriter m p) p off bits=field m p off bits := by
    apply fr.load (file.readAt off _ fit.2.1 fit.1).1
    intro a ha; simp only [windowWrites,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact file.apartAt off _ 8 16 fit.2.1 (by decide) fit.1 (by decide) fit.2.2.1
    · exact file.apartAt off _ 56 8 fit.2.1 (by decide) fit.1 (by decide) fit.2.2.2.1
    · exact file.apartAt off _ 32 16 fit.2.1 (by decide) fit.1 (by decide) fit.2.2.2.2
  refine ⟨⟨rep.nonnull,fr.readable rep.readable,fr.writable rep.writable,(keep 120 32 (by decide)).trans rep.descriptor,
    (keep 168 64 (by decide)).trans rep.getlnUnused,(keep 140 32 (by decide)).trans rep.lock,
    (fun err => (keep 144 32 (by decide)).trans (rep.stderrLbf err)),?_,?_,
    (keep 88 64 (by decide)).trans rep.buf,(keep 96 64 (by decide)).trans rep.size,rep.bufLow,
    fr.readable rep.bufRead,fr.writable rep.bufWrite,.inl z,?_,fun _ _ => w.pos.trans w.base.symm,fun _ => z.1.trans z.2.symm⟩,?_⟩
  · rw [keep 0 32 (by decide)]; exact rep.flags
  · cases k <;> simpa only [Callbacks,keep 24 64 (by decide),keep 80 64 (by decide),keep 64 64 (by decide),keep 72 64 (by decide)] using rep.callbacks
  · rw [w.base,w.pos,w.end_]; unfold last buf; rw [rep.buf,rep.size]
    have short : k.capacity<2^64 := by cases k <;> decide
    have size : (BitVec.ofNat 64 k.capacity).toNat=k.capacity := by simp [Nat.mod_eq_of_lt short]
    have low := rep.bufLow
    change (k.buffer p).toNat+k.capacity≤2^47 at low
    have end_ : (BitVec.ofNat 64 k.capacity+k.buffer p).toNat=(k.buffer p).toNat+k.capacity := by bv_omega
    exact .inr ⟨Nat.le_refl _,Nat.le_refl _,by rw [end_]; omega,by rw [end_]; omega⟩
  · unfold pending; rw [w.pos,w.base]; omega

theorem enabledRep {m p k} (file : FileAccess m p) (rep : FileRep m p k) : FileRep (win m p) p k ∧ pending (win m p) p=0 :=
  asRep (WriteRequest.fileAccessOfSpace file (markFrame m p).space) (markedRep file rep)

end ProvableZdr.Llama2c.Musl.Stdio.Towrite
