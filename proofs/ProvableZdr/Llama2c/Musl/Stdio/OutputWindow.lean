import ProvableZdr.Llama2c.Musl.Stdio.InvMemory

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Advance wpos inside an oriented stdout or stderr buffer. All
other tracked FILE fields retain their values. -/
theorem FileRep.advanceOutput {k m p kind} (h : FileRep k p kind) (which : kind=.stdout ∨ kind=.stderr)
    (view : Memory.space m=Memory.space k) (n : Ptr) (live : field k p 32 64≠0)
    (fits : n.toNat≤(field k p 32 64-field k p 40 64).toNat) (pos : field m p 40 64=field k p 40 64+n)
    (keep : ∀ off bits, 0<bits/8 → off+bits/8≤fileBytes → (off+bits/8≤40 ∨ 48≤off) →
      field m p off bits=field k p off bits) :
    FileRep m p kind ∧ pending m p=pending k p+n.toNat := by
  have rd {a len} (r : Readable k a len) : Readable m a len := ⟨r.1,Accessible.of_space' view r.2⟩
  have wr {a len} (w : Writable Img.code k a len) : Writable Img.code m a len :=
    ⟨w.1,Accessible.of_space' view w.2.1,fun x hx => Apart.of_space' view (w.2.2 x hx)⟩
  rcases h.writeBounds with empty|⟨buf,base,span,limit⟩
  · exact False.elim (live empty.2.2)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr span)] at fits
  have bounded := (field k p 32 64).isLt
  have sum : (field k p 40 64+n).toNat=(field k p 40 64).toNat+n.toNat := by bv_omega
  have same (off bits : Nat) (facts : 0<bits/8 ∧ off+bits/8≤fileBytes ∧ (off+bits/8≤40 ∨ 48≤off)) :=
    keep off bits facts.1 facts.2.1 facts.2.2
  constructor
  · refine ⟨h.nonnull,rd h.readable,wr h.writable,(same 120 32 (by decide)).trans h.descriptor,
      (same 168 64 (by decide)).trans h.getlnUnused,(same 140 32 (by decide)).trans h.lock,
    (fun err => (same 144 32 (by decide)).trans (h.stderrLbf err)),?_,?_,
      (same 88 64 (by decide)).trans h.buf,(same 96 64 (by decide)).trans h.size,h.bufLow,rd h.bufRead,wr h.bufWrite,?_,?_,?_,?_⟩
    · rw [same 0 32 (by decide)]; exact h.flags
    · cases kind <;> simpa only [Callbacks,same 24 64 (by decide),same 80 64 (by decide),
        same 64 64 (by decide),same 72 64 (by decide)] using h.callbacks
    · rw [same 8 64 (by decide),same 16 64 (by decide)]; exact h.readBounds
    · rw [same 56 64 (by decide),same 32 64 (by decide),pos]
      exact .inr ⟨buf,by rw [sum]; omega,by rw [sum]; omega,limit⟩
    · intro noOut noErr; exact False.elim (which.elim noOut noErr)
    · rw [same 8 64 (by decide),same 16 64 (by decide)]; exact h.noPendingRead
  · unfold pending; rw [same 56 64 (by decide),pos,sum]; omega

end ProvableZdr.Llama2c.Musl.Stdio
