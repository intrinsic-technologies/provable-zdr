import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempPrepare

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem projectStderr {c m} (rep : FileRep m (stream c) .stderr) (h : FreshRoom .temporary c m) (saved : TempSlots c m)
    (words : ∀ r∈stableWords, ∀ w∈projectWrites c, Apart m (stream c+BitVec.ofNat 64 r.1) (r.2/8) w.1 w.2)
    (flagsAway : ∀ w∈installWrites c, Apart m (stream c) 4 w.1 w.2) : FileRep (projected c m) (stream c) .stderr ∧ pending (projected c m) (stream c)=0 := by
  let p := stream c
  let raw := freshMem .temporary c m
  let shadow := projected c m
  have fr := projectFrame c m
  have clear := KeptBytes.store m p (memLoad m p 32 &&& 0xffffffdf)
  have tail_ := installFrame c m
  have file := WriteRequest.fileAccessOfSpace h.file (clear.trans tail_).space
  have active := WriteRequest.fileAccessOfSpace file (unbufferFrame c raw).space
  have clean := unbuffered (c:=c) file
  have preserved (off : Nat) (lo : 4≤off) (hi : off+8≤232) := restoreOther active off 64 (by decide) hi lo
  have base := (preserved 56 (by decide) (by decide)).symm.trans clean.base
  have pos := (preserved 40 (by decide) (by decide)).symm.trans clean.pos
  have last := (preserved 32 (by decide) (by decide)).symm.trans clean.end_
  have buf := (preserved 88 (by decide) (by decide)).symm.trans (clean.buffer.trans (tempSaved h saved).1)
  have size := (preserved 96 (by decide) (by decide)).symm.trans clean.size
  have read := projectRead h
  have fields (off bits : Nat) (member : (off,bits)∈stableWords) : field shadow p off bits=field m p off bits := by
    have fits : ∀ r∈stableWords, 0<r.2/8 ∧ r.1+r.2/8≤232 := by decide
    obtain ⟨nz,hi⟩ := fits _ member
    exact fr.load (h.file.readAt off _ hi nz).1 (words _ member)
  have flags : field shadow p 0 32 &&& ~~~48=FileKind.stderr.baseFlags := by
    have wr : Writable code m p 4 := by simpa using h.file.writeAt 0 4 (by decide) (by decide)
    have eq := memLoad_memStore_kernel code m p (by decide) (by decide) (memLoad m p 32 &&& 0xffffffdf) wr
    have orig := tail_.load (n:=32) (a:=p) wr.1 (fun w hw => Apart.of_space' clear.space (flagsAway w hw))
    have field_ := undoOther file 0 32 (by decide) (by decide) (by decide) (by decide) (by decide)
    have rawFlag : field raw p 0 32=memLoad m p 32 &&& 0xffffffdf := by simpa [field,raw,p,cleared] using orig.trans eq
    rw [field_,rawFlag,BitVec.and_assoc]; simpa [field,p] using rep.flags
  refine ⟨⟨rep.nonnull,fr.readable rep.readable,fr.writable rep.writable,(fields 120 32 (by decide)).trans rep.descriptor,
    (fields 168 64 (by decide)).trans rep.getlnUnused,(fields 140 32 (by decide)).trans rep.lock,
    (fun err => (fields 144 32 (by decide)).trans (rep.stderrLbf err)),flags,?_,buf.trans rep.buf,size,
    rep.bufLow,fr.readable rep.bufRead,fr.writable rep.bufWrite,.inl ⟨read 8 (by decide),read 16 (by decide)⟩,.inl ⟨base,pos,last⟩,
    fun _ _ => pos.trans base.symm,fun _ => (read 8 (by decide)).trans (read 16 (by decide)).symm⟩,?_⟩
  · exact ⟨(fields 24 64 (by decide)).trans rep.callbacks.1,(fields 80 64 (by decide)).trans rep.callbacks.2.1,
    (fields 64 64 (by decide)).trans rep.callbacks.2.2.1,(fields 72 64 (by decide)).trans rep.callbacks.2.2.2⟩
  · unfold pending; rw [pos,base]; rfl

theorem projectRep {c m fs} (rep : FileRep m (stream c) .stderr) (h : FreshRoom .temporary c m) (saved : TempSlots c m)
    (g : ProjectRoom c m fs) : FileRep (projected c m) (stream c) .stderr ∧ pending (projected c m) (stream c)=0 :=
  projectStderr rep h saved g.words g.flags

theorem projectInvariant {c m s H fs phase} (inv : StdioInv s (FileHeap.owns H) fs phase m) (stderr_ : stream c=stderr) (h : FreshRoom .temporary c m) (saved : TempSlots c m)
    (g : ProjectRoom c m fs) : StdioInv s (FileHeap.owns H) fs phase (projected c m) := by
  have rep : FileRep m (stream c) .stderr := stderr_ ▸ inv.staticErr
  obtain ⟨after_,zero⟩ := projectRep rep h saved g
  apply preserveOutputBound (n:=0) inv (projectFrame c m) g.keep (.inr stderr_) _ (by rw [zero]; omega) inv.budget
  intro k old which
  have eq := old.descriptor.symm.trans rep.descriptor
  rcases which with rfl|rfl
  · contradiction
  · exact after_

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
