import ProvableZdr.Llama2c.Musl.Stdio.FdopenSuccess

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The offsets of prev and next are the only fields in the persistent FILE
representation that the list routines may need to change. -/
theorem repAfterLinks {m k p kind} (r : FileRep m p kind) (view : Memory.space k=Memory.space m)
    (eq : ∀ off bits, 0<bits/8 → off+bits/8≤232 → (off+bits/8≤104 ∨ 120≤off) →
      field k p off bits=field m p off bits) : FileRep k p kind := by
  have rd {a n} (h : Readable m a n) : Readable k a n := ⟨h.1,Accessible.of_space' view h.2⟩
  have wr {a n} (h : Writable code m a n) : Writable code k a n :=
    ⟨h.1,Accessible.of_space' view h.2.1,fun q hq => Apart.of_space' view (h.2.2 q hq)⟩
  refine ⟨r.nonnull,rd r.readable,wr r.writable,(eq 120 32 (by decide) (by decide) (by decide)).trans r.descriptor,
    (eq 168 64 (by decide) (by decide) (by decide)).trans r.getlnUnused,(eq 140 32 (by decide) (by decide) (by decide)).trans r.lock,
    (fun err => (eq 144 32 (by decide) (by decide) (by decide)).trans (r.stderrLbf err)),
    ?_,?_,(eq 88 64 (by decide) (by decide) (by decide)).trans r.buf,(eq 96 64 (by decide) (by decide) (by decide)).trans r.size,
    r.bufLow,rd r.bufRead,wr r.bufWrite,?_,?_,?_,?_⟩
  · rw [eq 0 32 (by decide) (by decide) (by decide)]; exact r.flags
  · have cb := r.callbacks
    cases kind <;> simpa only [Callbacks,eq 24 64 (by decide) (by decide) (by decide),eq 80 64 (by decide) (by decide) (by decide),
      eq 64 64 (by decide) (by decide) (by decide),eq 72 64 (by decide) (by decide) (by decide)] using cb
  · rw [eq 8 64 (by decide) (by decide) (by decide),eq 16 64 (by decide) (by decide) (by decide)]; exact r.readBounds
  · rw [eq 56 64 (by decide) (by decide) (by decide),eq 40 64 (by decide) (by decide) (by decide),eq 32 64 (by decide) (by decide) (by decide)]
    exact r.writeBounds
  · rw [eq 40 64 (by decide) (by decide) (by decide),eq 56 64 (by decide) (by decide) (by decide)]; exact r.noPendingWrite
  · rw [eq 8 64 (by decide) (by decide) (by decide),eq 16 64 (by decide) (by decide) (by decide)]; exact r.noPendingRead

structure Opened (k : KernelData) (p old : Ptr) (kind : FileKind) : Prop where
  rep : FileRep k p kind
  flags : field k p 0 32=8
  mode : field k p 136 32=0
  rpos : field k p 8 64=0
  rend : field k p 16 64=0
  wbase : field k p 56 64=0
  wpos : field k p 40 64=0
  wend : field k p 32 64=0
  lbf : field k p 144 32= -1
  head : memLoad k ListAdd.head 64=p
  prev : field k p 104 64=0
  next : field k p 112 64=old
  back : old≠0 → field k old 104 64=p

theorem Inserted.opened {c p old v m k kind} (post : Inserted c p old m k) (g : SuccessRoom c p old ⟨v,m⟩)
    (start : Fresh m p kind) : Opened k p old kind := by
  obtain ⟨child,ptr,sp,mem,rfl⟩ := post
  have room := g.list.child ptr sp mem
  have f := g.hdr.file.header
  have push := KeptBytes.store m (childSlot c) insertPC
  obtain ⟨head,next,back,fr⟩ := ListAdd.effect room
  have view : Memory.space child.mem=Memory.space m := mem ▸ push.space
  have same (off bits : Nat) (pos : 0<bits/8) (fit : off+bits/8≤232) (away : off+bits/8≤112 ∨ 120≤off) :
      field (ListAdd.result child old) p off bits=field m p off bits := by
    have low := (f.readAt off (bits/8) fit pos).1
    refine (ListAdd.fieldKept room p off bits low ?_).trans ?_
    · intro i vi _
      rw [listAddr (c:=c) ptr sp]; apply Apart.of_space' view
      by_cases ne : i=.next
      · subst i; exact f.apartAt off (bits/8) 112 8 fit (by decide) pos (by decide) away
      · exact (f.apartFrame (g.separateFile i vi ne).symm off _ fit pos).symm
    · rw [mem]; apply push.load low
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact (f.apartFrame (g.separateFile .ret (by simp [ListAdd.Cell.Valid]) (by decide)).symm off _ fit pos).symm
  refine ⟨repAfterLinks start.rep (fr.space.trans view) (fun i n nz fit away => same i n nz fit (by omega)),
    (same 0 32 (by decide) (by decide) (by decide)).trans start.flags,(same 136 32 (by decide) (by decide) (by decide)).trans start.mode,
    (same 8 64 (by decide) (by decide) (by decide)).trans start.rpos,(same 16 64 (by decide) (by decide) (by decide)).trans start.rend,
    (same 56 64 (by decide) (by decide) (by decide)).trans start.wbase,(same 40 64 (by decide) (by decide) (by decide)).trans start.wpos,
    (same 32 64 (by decide) (by decide) (by decide)).trans start.wend,(same 144 32 (by decide) (by decide) (by decide)).trans start.lbf,
    head.trans ptr,(same 104 64 (by decide) (by decide) (by decide)).trans start.prev,ptr ▸ next,fun ne => (back ne).trans ptr⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
