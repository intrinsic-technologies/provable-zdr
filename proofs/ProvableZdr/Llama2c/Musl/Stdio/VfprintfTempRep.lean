import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFormat
import ProvableZdr.Llama2c.Musl.Stdio.WriteInvTarget

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

private abbrev otherWords : List (Nat × Nat) := [(8,64),(16,64),(24,64),(64,64),(72,64),(80,64),(120,32),(140,32),(144,32),(168,64)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Restore stderr from the actual reset and the two saved words. The
callback may target a tty or a pipe. -/
theorem flushRepAfterReset {c mid writer k} (sub : FlushAt c mid writer)
    (access : FileAccess writer.mem (WriteRequest.file writer))
    (space : Memory.space k=Memory.space writer.mem)
    (before : ∃ m, Memory.space m=Memory.space writer.mem ∧
      (∀ off bits, 0<bits/8 → off+bits/8≤fileBytes →
        field m (WriteRequest.file writer) off bits=field writer.mem (WriteRequest.file writer) off bits) ∧
      (k=WriteRequest.failed writer m ∨ k=WriteRequest.completed writer m))
    (file : FileAccess mid.store (stream c)) (apart : Apart mid.store (coreSlot c) 8 (stream c) fileBytes)
    (old : memLoad k (oldBuffer c) 64=FileKind.stderr.buffer (stream c))
    (saved : memLoad (unbuffer c k) (errSlot c) 32=oldError c c.mem)
    (rep : FileRep (unbuffer c mid.store) (stream c) .stderr) :
    FileRep (restored c (unbuffer c k)) (stream c) .stderr := by
  let p := stream c
  let fin := restored c (unbuffer c k)
  have fp : WriteRequest.file writer=p := sub.file
  obtain ⟨m,vm,initial,changed⟩ := before
  have f := WriteRequest.fileAccessOfSpace access vm
  have fOut := WriteRequest.fileAccessOfSpace access space
  rw [fp] at fOut
  have undo := WriteRequest.fileAccessOfSpace fOut (unbufferFrame c k).space
  have link := sub.field file apart
  have view : Memory.space fin=Memory.space (unbuffer c mid.store) := by
    have pushed : KeptBytes mid.store writer.mem [(coreSlot c,8)] := sub.memory ▸ KeptBytes.store _ _ _
    exact (space_memStore ..).trans ((unbufferFrame c k).space.trans
      (space.trans (pushed.space.trans (unbufferFrame c mid.store).space.symm)))
  have keep (off bits : Nat) (member : (off,bits)∈otherWords) : field fin p off bits=field (unbuffer c mid.store) p off bits := by
    have props : ∀ x∈otherWords, 0<x.2/8 ∧ x.1+x.2/8≤fileBytes ∧ 4≤x.1 ∧ (x.1+x.2/8≤32 ∨ 48≤x.1) ∧
        (x.1+x.2/8≤56 ∨ 64≤x.1) ∧ (x.1+x.2/8≤88 ∨ 104≤x.1) := by decide +kernel
    obtain ⟨nz,hi,lo,we,wb,buf⟩ := props _ member
    have field_ := WriteRequest.resetOther f changed off bits nz hi lo we wb
    have orig := initial off bits nz hi
    rw [fp] at field_ orig
    exact (restoreOther undo off bits nz hi lo).trans ((undoOther fOut off bits nz hi we wb buf).trans
      (field_.trans (orig.trans ((link off bits hi nz).trans (undoOther file off bits nz hi we wb buf).symm))))
  have flags := WriteRequest.resetFlags f changed
  have orig := initial 0 32 (by decide) (by decide)
  rw [fp] at flags orig
  have before := undoOther file 0 32 (by decide) (by decide) (by decide) (by decide) (by decide)
  have after := undoOther fOut 0 32 (by decide) (by decide) (by decide) (by decide) (by decide)
  have from_ : memLoad (unbuffer c k) p 32 &&& ~~~48=FileKind.stderr.baseFlags := by
    have h : field (unbuffer c k) p 0 32 &&& ~~~48=FileKind.stderr.baseFlags := by
      rw [after,flags,orig,link 0 32 (by decide) (by decide),←before]; exact rep.flags
    simpa [field] using h
  have flagWord := memLoad_memStore_kernel code (unbuffer c k) p (by decide) (by decide)
    (memLoad (unbuffer c k) p 32 ||| memLoad (unbuffer c k) (errSlot c) 32)
    (show Writable code (unbuffer c k) p 4 by simpa using undo.writeAt 0 4 (by decide) (by decide))
  have status_ : field fin p 0 32 &&& ~~~48=FileKind.stderr.baseFlags := by
    have e : oldError c c.mem &&& ~~~48=0 := by rw [oldError,BitVec.and_assoc]; simp
    have t := congrArg (fun x : BitVec 32 => x &&& ~~~48) flagWord
    simp only [saved,BitVec.and_or_distrib_right,e] at t
    simpa [field,fin,restored,p,saved] using t.trans (BitVec.or_zero.trans from_)
  have rd {q n} (h : Readable (unbuffer c mid.store) q n) : Readable fin q n := ⟨h.1,Accessible.of_space' view h.2⟩
  have wr {q n} (h : Writable code (unbuffer c mid.store) q n) : Writable code fin q n :=
    ⟨h.1,Accessible.of_space' view h.2.1,fun x hx => Apart.of_space' view (h.2.2 x hx)⟩
  have z := unbuffered (c:=c) fOut
  refine ⟨rep.nonnull,rd rep.readable,wr rep.writable,(keep 120 32 (by decide)).trans rep.descriptor,
    (keep 168 64 (by decide)).trans rep.getlnUnused,(keep 140 32 (by decide)).trans rep.lock,
    (fun err => (keep 144 32 (by decide)).trans (rep.stderrLbf err)),status_,?_,
    z.buffer.trans old,z.size,rep.bufLow,rd rep.bufRead,wr rep.bufWrite,(by rw [keep 8 64 (by decide),keep 16 64 (by decide)]; exact rep.readBounds),
    .inl ⟨z.base,z.pos,z.end_⟩,fun _ _ => z.pos.trans z.base.symm,fun why => (keep 8 64 (by decide)).trans ((rep.noPendingRead why).trans (keep 16 64 (by decide)).symm)⟩
  exact ⟨(keep 24 64 (by decide)).trans rep.callbacks.1,(keep 80 64 (by decide)).trans rep.callbacks.2.1,
    (keep 64 64 (by decide)).trans rep.callbacks.2.2.1,(keep 72 64 (by decide)).trans rep.callbacks.2.2.2⟩

theorem flushRep {c mid a after_ rs} (sub : FlushAt c mid a.caller) (ready : WriteRequest.Ready a)
    (post : WriteRequest.Post a after_ rs) (win : TemporaryWindow c a.caller.mem)
    (file : FileAccess mid.store (stream c)) (apart : Apart mid.store (coreSlot c) 8 (stream c) fileBytes)
    (tls : ∀ w∈WriteRequest.errnoRanges a.caller, Apart a.caller.mem (stream c) fileBytes w.1 w.2)
    (old : memLoad after_.store (oldBuffer c) 64=FileKind.stderr.buffer (stream c))
    (saved : memLoad (unbuffer c after_.store) (errSlot c) 32=oldError c c.mem)
    (rep : FileRep (unbuffer c mid.store) (stream c) .stderr) :
    FileRep (restored c (unbuffer c after_.store)) (stream c) .stderr := by
  have fp : WriteRequest.file a.caller=stream c := sub.file
  have _ := win
  exact flushRepAfterReset sub ready.input.access (post.boundary ready).2.1
    (post.beforeReset ready (by rw [fp]; exact tls)) file apart old saved rep

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
