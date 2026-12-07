import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenTempGeometry

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Fmt Musl.Fmt.Print Vfprintf

/-- The seventeen emitted bytes change the formatter stack, its buffer and
stderr's wpos. Undoing the temporary FILE restores the original representation. -/
theorem openTempRender {vf core : Call} {B : Ptr} {m : KernelData}
    (h : Build.OpenFlush vf core.mem) (fin : ErrFinal (requireQuiet:=false) B 17 core m)
    (sp : vf.rsp=B+808#64) (floor : 0x419000≤B.toNat)
    (rep : FileRep (unbuffer vf core.mem) (stream vf) .stderr)
    (buf : memLoad core.mem (oldBuffer vf) 64=FileKind.stderr.buffer (stream vf))
    (saved : memLoad core.mem (errSlot vf) 32=oldError vf vf.mem) :
    FileRep (unbuffer vf m) (stream vf) .stderr ∧
    memLoad m (oldBuffer vf) 64=FileKind.stderr.buffer (stream vf) ∧
    memLoad m (errSlot vf) 32=oldError vf vf.mem ∧
    ∀ a bits, a.toNat+bits/8≤0x419000 → NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes) →
      memLoad m a bits=memLoad core.mem a bits := by
  have room := h.afterEmit sp fin
  have limit := fin.file.low
  have n440 : (B+440#64).toNat=B.toNat+440 := toNat_add_ofNat limit (by decide : 440<592)
  have n512 := fin.file.bufNat
  have inj := fin.file.inj.of_space fin.kept.space.symm
  have wall (a : Ptr) (bits : Nat) (bound : a.toNat+bits/8≤Memory.userLimit)
      (stack : a.toNat+bits/8≤B.toNat ∨ (B.toNat+392≤a.toNat ∧ a.toNat+bits/8≤B.toNat+440))
      (field_ : a.toNat+bits/8≤0x417048 ∨ 0x417050≤a.toNat) : memLoad m a bits=memLoad core.mem a bits := by
    apply fin.kept.load_disj inj bound
    intro w hw
    simp only [errWall,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    all_goals simp only [NumDisjoint,n440,n512,stderr40] <;> omega
  have old : oldBuffer vf=B+424#64 := by unfold oldBuffer base; rw [sp]; bv_omega
  have err : errSlot vf=B+412#64 := by unfold errSlot base; rw [sp]; bv_omega
  have bo : (oldBuffer vf).toNat=B.toNat+424 := old ▸ toNat_add_ofNat limit (by decide : 424<592)
  have eo : (errSlot vf).toNat=B.toNat+412 := err ▸ toNat_add_ofNat limit (by decide : 412<592)
  have buffer := (wall (oldBuffer vf) 64 (by omega) (by omega) (by omega)).trans buf
  have error := (wall (errSlot vf) 32 (by omega) (by omega) (by omega)).trans saved
  have file := room.call.file
  have undo := WriteRequest.fileAccessOfSpace file (unbufferFrame vf m).space
  have view : Memory.space (unbuffer vf m)=Memory.space (unbuffer vf core.mem) :=
    (unbufferFrame vf m).space.trans (fin.kept.space.trans (unbufferFrame vf core.mem).space.symm)
  have keep (off bits : Nat) (member : (off,bits)∈(0,32)::stableWords) :
      field (unbuffer vf m) (stream vf) off bits=field (unbuffer vf core.mem) (stream vf) off bits := by
    have bounds : ∀ z ∈ (0,32)::stableWords, 0<z.2/8 ∧ z.1+z.2/8≤Musl.Stdio.fileBytes ∧
      (z.1+z.2/8≤32 ∨ 48≤z.1) ∧ (z.1+z.2/8≤56 ∨ 64≤z.1) ∧ (z.1+z.2/8≤88 ∨ 104≤z.1) := by decide +kernel
    obtain ⟨nz,fit,we,wb,ptr⟩ := bounds (off,bits) member
    dsimp only at nz fit we wb ptr
    have pos : (stream vf+BitVec.ofNat 64 off).toNat=stderr.toNat+off := by
      rw [h.stderr]; exact toNat_add_ofNat (by decide : stderr.toNat+233≤Memory.userLimit) (by change off<233; change off+bits/8≤232 at fit; omega)
    have start : stderr.toNat=0x417020 := rfl
    have limit_ : Memory.userLimit=2^47 := rfl
    change off+bits/8≤232 at fit
    exact (undoOther file off bits nz fit we wb ptr).trans
      ((wall _ bits (by rw [pos]; omega) (.inl (by rw [pos]; omega)) (by rw [pos]; omega)).trans
        (undoOther h.call.file off bits nz fit we wb ptr).symm)
  have flags := congrArg (fun n : BitVec 32 => n &&& ~~~48) (keep 0 32 (by decide))
  have cleared := unbuffered (c:=vf) file
  have window (off : Nat) (lo : 4≤off) (fit : off+8≤232) := (restoreOther undo off 64 (by decide) fit lo).symm
  have read (off : Nat) (which : off=8 ∨ off=16) : field (unbuffer vf m) (stream vf) off 64=0 := by
    rcases which with rfl|rfl
    · exact (undoOther file 8 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans room.window.rpos
    · exact (undoOther file 16 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans room.window.rend
  have rd {a n} (r : Readable (unbuffer vf core.mem) a n) : Readable (unbuffer vf m) a n :=
    ⟨r.1,Accessible.of_space' view r.2⟩
  have wr {a n} (w : Writable code (unbuffer vf core.mem) a n) : Writable code (unbuffer vf m) a n :=
    ⟨w.1,Accessible.of_space' view w.2.1,fun x hx => Apart.of_space' view (w.2.2 x hx)⟩
  have zero := (window 40 (by decide) (by decide)).trans cleared.pos
  have empty := (window 56 (by decide) (by decide)).trans cleared.base
  refine ⟨⟨rep.nonnull,rd rep.readable,wr rep.writable,(keep 120 32 (by decide)).trans rep.descriptor,
    (keep 168 64 (by decide)).trans rep.getlnUnused,(keep 140 32 (by decide)).trans rep.lock,
    fun err => (keep 144 32 (by decide)).trans (rep.stderrLbf err),flags.trans rep.flags,?_,
    (window 88 (by decide) (by decide)).trans (cleared.buffer.trans buffer),
    (window 96 (by decide) (by decide)).trans cleared.size,rep.bufLow,rd rep.bufRead,wr rep.bufWrite,
    .inl ⟨read 8 (.inl rfl),read 16 (.inr rfl)⟩,
    .inl ⟨empty,zero,(window 32 (by decide) (by decide)).trans cleared.end_⟩,
    fun _ _ => zero.trans empty.symm,fun _ => (read 8 (.inl rfl)).trans (read 16 (.inr rfl)).symm⟩,buffer,error,?_⟩
  · exact ⟨(keep 24 64 (by decide)).trans rep.callbacks.1,(keep 80 64 (by decide)).trans rep.callbacks.2.1,
      (keep 64 64 (by decide)).trans rep.callbacks.2.2.1,(keep 72 64 (by decide)).trans rep.callbacks.2.2.2⟩
  · intro a bits limit_ off
    apply wall _ _ (Nat.le_trans limit_ (by decide)) (.inl (Nat.le_trans limit_ floor))
    change a.toNat+bits/8≤0x417020 ∨ 0x417020+232≤a.toNat at off
    omega

end ProvableZdr.Llama2c.BuildTokenizer.Machine
