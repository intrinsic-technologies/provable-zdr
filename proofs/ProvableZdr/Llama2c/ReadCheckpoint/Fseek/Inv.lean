import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public
import ProvableZdr.Llama2c.Musl.Stdio.RegularChange
import ProvableZdr.Llama2c.Musl.Stdio.StackInv
import ProvableZdr.Mallocng.MemOps

/-! `StdioInv` across public `fseek(f, 0, SEEK_END)`: the stack spills, the cleared write window,
the seek callback (offset := file size) and the cleared read window with `F_EOF` cleared. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.Fseek
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

theorem RegularRetained.restrict {k m sel files W U} (g : RegularRetained k sel files W)
    (view : Memory.space m=Memory.space k) (sub : ∀ w ∈ U, w ∈ W) : RegularRetained m sel files U :=
  ⟨g.distinct,fun r hr w hw => Apart.of_space' view (g.globals r hr w (sub w hw)),
   fun p mem ne w hw => Apart.of_space' view (g.other p mem ne w (sub w hw)),
   fun f hf off ho w hw => Apart.of_space' view (g.links f hf off ho w (sub w hw))⟩

/-- Reconstruct a FILE whose flags, read window and write window are given anew; every field from
offset 64 on and the close callback are kept. -/
theorem ofWindows {k m p kind} (h : FileRep k p kind) (view : Memory.space m=Memory.space k)
    (flags : field m p 0 32 &&& ~~~(48 : BitVec 32)=kind.baseFlags)
    (rb : ReadBounds (kind.buffer p) (field m p 8 64) (field m p 16 64) kind.capacity)
    (idle : kind=.stdout ∨ kind=.stderr → field m p 8 64=field m p 16 64)
    (wb : WriteBounds (kind.buffer p) (field m p 56 64) (field m p 40 64) (field m p 32 64) kind.capacity)
    (npw : kind≠.stdout → kind≠.stderr → field m p 40 64=field m p 56 64)
    (close : field m p 24 64=field k p 24 64)
    (fields : ∀ off bits, 64≤off → 0<bits/8 → off+bits/8≤Musl.Stdio.fileBytes → field m p off bits=field k p off bits) :
    FileRep m p kind := by
  have rd {a n} (r : Readable k a n) : Readable m a n := ⟨r.1,Accessible.of_space' view r.2⟩
  have wr {a n} (r : Writable Img.code k a n) : Writable Img.code m a n :=
    ⟨r.1,Accessible.of_space' view r.2.1,fun x hx => Apart.of_space' view (r.2.2 x hx)⟩
  refine ⟨h.nonnull,rd h.readable,wr h.writable,(fields 120 32 (by decide) (by decide) (by decide)).trans h.descriptor,
    (fields 168 64 (by decide) (by decide) (by decide)).trans h.getlnUnused,
    (fields 140 32 (by decide) (by decide) (by decide)).trans h.lock,
    (fun err => (fields 144 32 (by decide) (by decide) (by decide)).trans (h.stderrLbf err)),flags,?_,
    (fields 88 64 (by decide) (by decide) (by decide)).trans h.buf,(fields 96 64 (by decide) (by decide) (by decide)).trans h.size,
    h.bufLow,rd h.bufRead,wr h.bufWrite,rb,wb,npw,idle⟩
  have callbacks := h.callbacks
  cases kind <;> simpa only [Callbacks,close,fields 80 64 (by decide) (by decide) (by decide),
    fields 64 64 (by decide) (by decide) (by decide),fields 72 64 (by decide) (by decide) (by decide)] using callbacks

theorem zeroLane (o : Nat) : (0 : BitVec 128).extractLsb' (8*o) 64=0 := by
  simp

/-- The write window cleared by block 5. -/
theorem streamCleared {k p kind} (h : FileRep k p kind) (file : FileAccess k p) :
    FileRep (memStore (memStore k (p+32) (0 : BitVec 128)) (p+56) (0 : BitVec 64)) p kind := by
  have s₁ := KeptBytes.store k (p+32) (0 : BitVec 128)
  have f₁ := WriteRequest.fileAccessOfSpace file s₁.space
  have s₂ := KeptBytes.store (memStore k (p+32) (0 : BitVec 128)) (p+56) (0 : BitVec 64)
  have fr := s₁.trans s₂
  have keep (off bits : Nat) (lo : 0<bits/8) (hi : off+bits/8≤Musl.Stdio.fileBytes) (away : off+bits/8≤32 ∨ 64≤off) :
      field (memStore (memStore k (p+32) (0 : BitVec 128)) (p+56) (0 : BitVec 64)) p off bits=field k p off bits := by
    apply fr.load (file.readAt off _ hi lo).1
    intro w hw
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact file.apartAt off _ 32 16 hi (by decide) lo (by decide) (by omega)
    · exact file.apartAt off _ 56 8 hi (by decide) lo (by decide) (by omega)
  have w32 := file.writeAt 32 16 (by decide) (by decide)
  have w56 := f₁.writeAt 56 8 (by decide) (by decide)
  have base : field (memStore (memStore k (p+32) (0 : BitVec 128)) (p+56) (0 : BitVec 64)) p 56 64=0 :=
    memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ w56
  have lane (o : Nat) (ho : o+8≤16) :
      field (memStore (memStore k (p+32) (0 : BitVec 128)) (p+56) (0 : BitVec 64)) p (32+o) 64=0 := by
    have l := Mallocng.load_store128 (0 : BitVec 128) w32 o ho
    rw [zeroLane] at l
    unfold field
    rw [s₂.load (f₁.readAt (32+o) 8 (by omega) (by decide)).1 (fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      exact f₁.apartAt (32+o) 8 56 8 (by omega) (by decide) (by decide) (by decide) (by omega))]
    rw [show p+BitVec.ofNat 64 (32+o)=p+32+BitVec.ofNat 64 o by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp]
    exact l
  have wend := lane 0 (by decide)
  have wpos := lane 8 (by decide)
  simp only [Nat.add_zero] at wend
  apply ofWindows h fr.space
  · rw [keep 0 32 (by decide) (by decide) (by decide)]; exact h.flags
  · rw [keep 8 64 (by decide) (by decide) (by decide),keep 16 64 (by decide) (by decide) (by decide)]; exact h.readBounds
  · rw [keep 8 64 (by decide) (by decide) (by decide),keep 16 64 (by decide) (by decide) (by decide)]; exact h.noPendingRead
  · exact .inl ⟨base,wpos,wend⟩
  · intro _ _; rw [wpos,base]
  · exact keep 24 64 (by decide) (by decide) (by decide)
  · intro off bits ho lo hi; exact keep off bits lo hi (.inr ho)

/-- The 128-bit zero store clears both 64-bit read pointers. -/
theorem finalReadWindow {k : KernelData} {p : Ptr} (file : FileAccess k p) :
    field (memStore (memStore k p (memLoad k p 32 &&& 4294967279)) (p+8) (0 : BitVec 128)) p 8 64=0 ∧
    field (memStore (memStore k p (memLoad k p 32 &&& 4294967279)) (p+8) (0 : BitVec 128)) p 16 64=0 := by
  have f₁ := WriteRequest.fileAccessOfSpace file (KeptBytes.store k p (memLoad k p 32 &&& 4294967279)).space
  have w8 := f₁.writeAt 8 16 (by decide) (by decide)
  have lane (o : Nat) (ho : o+8≤16) :
      field (memStore (memStore k p (memLoad k p 32 &&& 4294967279)) (p+8) (0 : BitVec 128)) p (8+o) 64=0 := by
    have l := Mallocng.load_store128 (0 : BitVec 128) w8 o ho
    rw [zeroLane] at l
    unfold field
    rw [show p+BitVec.ofNat 64 (8+o)=p+8+BitVec.ofNat 64 o by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp]
    exact l
  have pos := lane 0 (by decide)
  have last := lane 8 (by decide)
  simp only [Nat.add_zero] at pos
  exact ⟨pos,last⟩

/-- `F_EOF` and the read window cleared by block 7. -/
theorem streamFinal {k p kind} (h : FileRep k p kind) (file : FileAccess k p) :
    FileRep (memStore (memStore k p (memLoad k p 32 &&& 4294967279)) (p+8) (0 : BitVec 128)) p kind := by
  have s₁ := KeptBytes.store k p (memLoad k p 32 &&& 4294967279)
  have f₁ := WriteRequest.fileAccessOfSpace file s₁.space
  have s₂ := KeptBytes.store (memStore k p (memLoad k p 32 &&& 4294967279)) (p+8) (0 : BitVec 128)
  have fr := s₁.trans s₂
  have z0 : p+BitVec.ofNat 64 0=p := by simp
  have keep (off bits : Nat) (lo : 0<bits/8) (hi : off+bits/8≤Musl.Stdio.fileBytes) (away : 24≤off) :
      field (memStore (memStore k p (memLoad k p 32 &&& 4294967279)) (p+8) (0 : BitVec 128)) p off bits=field k p off bits := by
    apply fr.load (file.readAt off _ hi lo).1
    intro w hw
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · have a := file.apartAt off _ 0 4 hi (by decide) lo (by decide) (by omega)
      rw [z0] at a; simpa using a
    · exact file.apartAt off _ 8 16 hi (by decide) lo (by decide) (by omega)
  have w0 : Writable Img.code k p 4 := by have := file.writeAt 0 4 (by decide) (by decide); rwa [z0] at this
  obtain ⟨pos,last⟩ := finalReadWindow file
  have flag : field (memStore (memStore k p (memLoad k p 32 &&& 4294967279)) (p+8) (0 : BitVec 128)) p 0 32=
      memLoad k p 32 &&& 4294967279 := by
    unfold field; rw [z0]
    rw [s₂.load (n := 32) w0.1 (fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      have a := f₁.apartAt 0 4 8 16 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [z0] at a; simpa using a)]
    exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ w0
  apply ofWindows h fr.space
  · rw [flag]
    have base := h.flags
    unfold field at base; rw [z0] at base
    rw [← base, BitVec.and_assoc, (by decide : (4294967279 : BitVec 32) &&& ~~~(48 : BitVec 32) = ~~~48)]
  · exact .inl ⟨pos,last⟩
  · intro _; rw [pos,last]
  · rw [keep 56 64 (by decide) (by decide) (by decide),keep 40 64 (by decide) (by decide) (by decide),
      keep 32 64 (by decide) (by decide) (by decide)]; exact h.writeBounds
  · intro a b; rw [keep 40 64 (by decide) (by decide) (by decide),keep 56 64 (by decide) (by decide) (by decide)]
    exact h.noPendingWrite a b
  · exact keep 24 64 (by decide) (by decide) (by decide)
  · intro off bits ho lo hi; exact keep off bits lo hi (by omega)

abbrev fileWrites (c : Call) : List Range := [(fp c+32,16),(fp c+56,8),(fp c,4),(fp c+8,16)]
abbrev stackWrites (c : Call) : List Range := ranges c (Fflush.spills c)++[(seekSlot c,8)]

/-- **`StdioInv` across `__fseeko_unlocked(f, 0, SEEK_END)`.** -/
theorem Post.preserve {a o rs s H files phase} (p : Post a o rs) (h : Ready a)
    (inv : StdioInv s (FileHeap.owns H) files phase a.caller.mem)
    (away : StackApart a.caller.mem files (stackWrites a.caller))
    (g : RegularRetained a.caller.mem (fp a.caller) files (fileWrites a.caller)) :
    StdioInv s (FileHeap.owns H) files phase o.store := by
  let c := a.caller
  obtain ⟨_,_,v,inner,eq,mid,child,seek,mem⟩ := p
  have pf := Fflush.pushFrame c
  have i₁ := inv.afterStack pf (away.restrict rfl (fun w hw => List.mem_append_left _ hw))
  have file₁ := WriteRequest.fileAccessOfSpace h.entry.file pf.space
  have kc : KeptBytes (Fflush.pushed c) (cleared c) _ :=
    (KeptBytes.store (Fflush.pushed c) (fp c+32) (0 : BitVec 128)).trans
      (KeptBytes.store _ (fp c+56) (0 : BitVec 64))
  have i₂ := preserveRegular i₁ (RegularRetained.restrict g pf.space (by
      intro w hw; simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl <;> simp [c])) kc.space (.kept kc) (fun _ _ => kc.load)
    (fun rep => streamCleared rep file₁)
  have viewC : Memory.space (cleared c)=Memory.space c.mem := kc.space.trans pf.space
  have ks := KeptBytes.store (cleared c) (seekSlot c) seekPC
  have i₃ : StdioInv s (FileHeap.owns H) files phase (linked c) :=
    i₂.afterStack ks (away.restrict viewC (fun w hw => by
      obtain rfl := List.mem_singleton.mp hw; exact List.mem_append_right _ (List.mem_singleton_self _)))
  have i₄ : StdioInv s (FileHeap.owns H) files phase mid.store := Seek.preserve seek (by
    change StdioInv s (FileHeap.owns H) files phase inner.mem; rw [child.memory]; exact i₃)
  have space := seek.2.1
  have backing := seek.2.2.1
  change mid.store.currentSpace?=inner.mem.currentSpace? at space
  rw [child.memory] at space
  have viewM : Memory.space mid.store=Memory.space c.mem :=
    (congrArg (·.getD {}) space).trans ((linkedFrame c).space)
  have fileM := WriteRequest.fileAccessOfSpace h.entry.file viewM
  have kf : KeptBytes mid.store (final c mid.store) _ :=
    (KeptBytes.store mid.store (fp c) (memLoad mid.store (fp c) 32 &&& 4294967279)).trans
      (KeptBytes.store _ (fp c+8) (0 : BitVec 128))
  have i₅ := preserveRegular i₄ (RegularRetained.restrict g viewM (by
      intro w hw; simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl <;> simp [c])) kf.space (.kept kf) (fun _ _ => kf.load)
    (fun rep => streamFinal rep fileM)
  rw [mem]; exact i₅

/-- **`StdioInv` across public `fseek(f, 0, SEEK_END)`.** -/
theorem Public.Post.preserve {a o rs s H files phase} (p : Public.Post a o rs) (h : Public.Ready a)
    (inv : StdioInv s (FileHeap.owns H) files phase a.caller.mem)
    (away : StackApart a.caller.mem files (stackWrites a.caller))
    (g : RegularRetained a.caller.mem (fp a.caller) files (fileWrites a.caller)) :
    StdioInv s (FileHeap.owns H) files phase o.store := by
  obtain ⟨_,_,inner,tail,body⟩ := p
  let c := a.caller
  have pf := Fflush.pushFrame c
  have view : Memory.space inner.mem=Memory.space c.mem := tail.memory ▸ pf.space
  have i₁ : StdioInv s (FileHeap.owns H) files phase inner.mem := by
    rw [tail.memory]; exact inv.afterStack pf (away.restrict rfl (fun w hw => List.mem_append_left _ hw))
  have sameSlot (i : Fflush.Slot) : StackWords.slot inner i=StackWords.slot c i := by unfold StackWords.slot; rw [tail.stack]
  have sameFile : fp inner=fp c := tail.file
  apply ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Post.preserve body (h.core tail) i₁
  · apply away.restrict view
    intro w hw
    simp only [stackWrites,ranges,Fflush.spills,seekSlot,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw ⊢
    rw [sameSlot,sameSlot,sameSlot,sameSlot] at hw; exact hw
  · have g' := RegularRetained.restrict g view (U := fileWrites c) (fun w hw => hw)
    rw [show fileWrites inner=fileWrites c by unfold fileWrites; rw [sameFile]]
    exact sameFile ▸ g'

end ProvableZdr.Llama2c.ReadCheckpoint.Fseek
