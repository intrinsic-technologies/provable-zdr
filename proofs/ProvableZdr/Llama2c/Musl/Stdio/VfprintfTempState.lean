import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempRep
import ProvableZdr.Llama2c.Musl.Stdio.OutputHeadroom

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

noncomputable abbrev flushWrites (c : Call) (w : WriteRequest.Activation) :=
  [(stream c,fileBytes),(coreSlot c,8)]++WriteRequest.footprint w.caller

theorem finalFrame {c m} (file : FileAccess m (stream c)) :
    KeptBytes m (restored c (unbuffer c m)) [(stream c,fileBytes)] := by
  simpa [restored,fileBytes] using file.storeField (undoFrame c file) 0 32
    (memLoad (unbuffer c m) (stream c) 32 ||| memLoad (unbuffer c m) (errSlot c) 32) (by decide) (by decide)

theorem flushBudget {c mid} {a : WriteRequest.Activation} (sub : FlushAt c mid a.caller) (win : TemporaryWindow c a.caller.mem)
    (f : FileAccess mid.store (stream c)) (apart : Apart mid.store (coreSlot c) 8 (stream c) fileBytes) :
    WriteRequest.byteCount a.caller=pending mid.store (stream c) := by
  have bound := win.bounds
  have ordered : (WriteRequest.base a.caller).toNat≤(WriteRequest.pos a.caller).toNat := by
    change (field a.caller.mem (word a.caller.args 7) 56 64).toNat≤(field a.caller.mem (word a.caller.args 7) 40 64).toNat
    rw [sub.file]; rcases bound with ⟨x,y,_⟩|⟨_,h,_⟩
    · rw [x,y]; exact Nat.le_refl _
    · exact h
  have cnt : WriteRequest.count a.caller=0 := sub.count
  simp only [WriteRequest.byteCount,cnt,WriteRequest.buffered]
  have eq : (WriteRequest.pos a.caller-WriteRequest.base a.caller).toNat=(WriteRequest.pos a.caller).toNat-(WriteRequest.base a.caller).toNat := by bv_omega
  rw [eq]; unfold WriteRequest.pos WriteRequest.base WriteRequest.file; rw [sub.file]
  rw [sub.field f apart 40 64 (by decide) (by decide),sub.field f apart 56 64 (by decide) (by decide)]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- Rebuild the global invariant after the temporary writer. The projected
memory restores the permanent stderr header before applying the core's
invariant. Its output headroom includes every pending temporary byte. -/
theorem flushInvariant {c mid a after_ rs s H fs phase} (sub : FlushAt c mid a.caller) (ready : WriteRequest.Ready a)
    (post : WriteRequest.Post a after_ rs) (win : TemporaryWindow c a.caller.mem) (stderr_ : stream c=stderr)
    (file : FileAccess mid.store (stream c)) (apart : Apart mid.store (coreSlot c) 8 (stream c) fileBytes)
    (tls : ∀ w∈WriteRequest.errnoRanges a.caller, Apart a.caller.mem (stream c) fileBytes w.1 w.2)
    (old : memLoad after_.store (oldBuffer c) 64=FileKind.stderr.buffer (stream c))
    (saved : memLoad (unbuffer c after_.store) (errSlot c) 32=oldError c c.mem) (target : a.tty=s.pty)
    (keep : OutputRetained mid.store (stream c) fs (flushWrites c a))
    (inv : StdioInv s (FileHeap.owns H) fs phase (unbuffer c mid.store))
    (room : OutputRoom s (unbuffer c mid.store) (pending mid.store (stream c))) :
    StdioInv s (FileHeap.owns H) fs phase (restored c (unbuffer c after_.store)) := by
  let p := stream c
  have pre := undoFrame c file
  have push : KeptBytes mid.store a.caller.mem [(coreSlot c,8)] := sub.memory ▸ KeptBytes.store _ _ _
  have b := post.boundary ready
  have out := WriteRequest.fileAccessOfSpace file (b.2.1.trans push.space)
  have back := finalFrame (c:=c) out
  obtain ⟨_,orig⟩ := pre.eq
  obtain ⟨_,link⟩ := push.eq
  obtain ⟨_,last⟩ := back.eq
  have fp : WriteRequest.file a.caller=p := sub.file
  have writtenIn : written s a.caller.mem=written s (unbuffer c mid.store) := by rw [orig,link]; rfl
  have writtenOut : written s (restored c (unbuffer c after_.store))=written s after_.store := by rw [last]; rfl
  obtain ⟨tab,descs,tty⟩ := post.kernel
  obtain ⟨t,found,canon,queue⟩ := inv.queue
  have hit : a.caller.mem.tty? s.pty=some t := by rw [link]; rw [orig] at found; exact found
  have changed := tty t (target ▸ hit)
  rw [target] at changed
  have cost := post.budget target hit
  rw [flushBudget sub win file apart,writtenIn] at cost
  have z := unbuffered (c:=c) out
  apply preserveOutputState inv (back.space.trans (b.2.1.trans (push.space.trans pre.space.symm))) _ _ _
    (keep.ofSpace pre.space) (.inr stderr_) _ _ room
  · intro q bits low away
    have rule (w : Range) (hw : w∈flushWrites c a) : Apart mid.store q (bits/8) w.1 w.2 := Apart.of_space' pre.space.symm (away w hw)
    have onlyFile : Apart mid.store q (bits/8) p fileBytes := rule (p,fileBytes) (List.mem_cons_self ..)
    have fromFile := pre.load low (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact onlyFile)
    apply (back.load low ?_).trans ((b.2.2.2 q bits low ?_).trans ((push.load low ?_).trans fromFile.symm))
    · intro w hw; obtain rfl := List.mem_singleton.mp hw; exact Apart.of_space' (b.2.1.trans push.space) onlyFile
    · intro w hw; exact Apart.of_space' push.space (rule _ (List.mem_append_right _ hw))
    · intro w hw; obtain rfl := List.mem_singleton.mp hw; exact rule (coreSlot c,8) (List.Mem.tail _ (List.mem_cons_self ..))
  · intro fd dest d
    obtain ⟨table,e,ofd,ht,he,ho,kind⟩ := d
    rw [orig] at ht ho
    rw [last]; rw [link] at tab descs
    exact ⟨table,e,ofd,tab.trans ht,he,descs ▸ ho,kind⟩
  · rw [last]; rcases changed with same|sent
    · exact ⟨t,same,canon,queue⟩
    · exact ⟨_,sent,canon,queue⟩
  · intro k rep which
    have kind : k=.stderr := by
      rcases which with rfl|yes
      · have same := rep.descriptor.symm.trans (stderr_ ▸ inv.staticErr.descriptor)
        contradiction
      · exact yes
    subst k; exact flushRep sub ready post win file apart tls old saved rep
  · rw [writtenOut]; unfold pending at *; rw [z.pos,z.base]; omega

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
