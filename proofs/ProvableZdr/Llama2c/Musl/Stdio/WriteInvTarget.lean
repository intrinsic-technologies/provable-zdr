import ProvableZdr.Llama2c.Musl.Stdio.WriteInvFields
import ProvableZdr.Llama2c.Musl.Stdio.WriteInvKernel

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private theorem completedBounds {c m kind} (rep : FileRep m (file c) kind) (acc : FileAccess m (file c)) :
    WriteBounds (kind.buffer (file c)) (field (completed c m) (file c) 56 64)
      (field (completed c m) (file c) 40 64) (field (completed c m) (file c) 32 64) kind.capacity := by
  have win := completedReset (c:=c) acc
  rw [win.base,win.pos,win.end_,rep.buf,rep.size]
  have short : kind.capacity<2^64 := by cases kind <;> decide
  have val : (BitVec.ofNat 64 kind.capacity).toNat=kind.capacity := by simp [Nat.mod_eq_of_lt short]
  have low := rep.bufLow
  have size : (BitVec.ofNat 64 kind.capacity+kind.buffer (file c)).toNat=(kind.buffer (file c)).toNat+kind.capacity := by
    change (kind.buffer (file c)).toNat+kind.capacity≤2^47 at low
    bv_omega
  exact .inr ⟨Nat.le_refl _,Nat.le_refl _,by rw [size]; omega,by rw [size]; omega⟩

/-- The FILE representation depends only on the physical normalizer and
cursor reset, so pipe writes and tty writes use the same proof. -/
theorem streamAfterReset {c : Call} {k : KernelData} {kind}
    (rep : FileRep c.mem (file c) kind) (which : kind=.stdout ∨ kind=.stderr)
    (input : FileAccess c.mem (file c)) (overall : Memory.space k=Memory.space c.mem)
    (before : ∃ m, Memory.space m=Memory.space c.mem ∧
      (∀ off bits, 0<bits/8 → off+bits/8≤fileBytes → field m (file c) off bits=field c.mem (file c) off bits) ∧
      (k=failed c m ∨ k=completed c m)) :
    FileRep k (file c) kind ∧ pending k (file c)=0 := by
  let p := file c
  obtain ⟨m,view,orig,changed⟩ := before
  have current : FileRep m p kind := rep.ofFieldsWithFlags view
    ((congrArg (fun b : BitVec 32 => b &&& ~~~48) (orig 0 32 (by decide) (by decide))).trans rep.flags)
    (fun off bits h => orig off bits h.2.1 h.2.2)
  have access := fileAccessOfSpace input view
  have keep (off bits : Nat) := resetOther access changed off bits
  have sameSpec {k n : Nat} (h : 0<n/8 ∧ k+n/8≤fileBytes ∧ 4≤k ∧ (k+n/8≤32 ∨ 48≤k) ∧ (k+n/8≤56 ∨ 64≤k)) :=
    keep k n h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have same (off bits : Nat) := @sameSpec off bits
  have rd {q n} (h : Readable c.mem q n) : Readable k q n := ⟨h.1,Accessible.of_space' overall h.2⟩
  have wr {q n} (h : Writable code c.mem q n) : Writable code k q n :=
    ⟨h.1,Accessible.of_space' overall h.2.1,fun x hx => Apart.of_space' overall (h.2.2 x hx)⟩
  have drained : field k p 40 64=field k p 56 64 := by
    rcases changed with eq|eq
    · rw [eq]; exact (failedReset access).pos.trans (failedReset access).base.symm
    · rw [eq]; exact (completedReset access).pos.trans (completedReset access).base.symm
  refine ⟨⟨rep.nonnull,rd rep.readable,wr rep.writable,(same 120 32 (by decide)).trans current.descriptor,
    (same 168 64 (by decide)).trans current.getlnUnused,(same 140 32 (by decide)).trans current.lock,
    (fun err => (same 144 32 (by decide)).trans (current.stderrLbf err)),
    (resetFlags access changed).trans current.flags,?_,(same 88 64 (by decide)).trans current.buf,
    (same 96 64 (by decide)).trans current.size,rep.bufLow,rd rep.bufRead,wr rep.bufWrite,?_,?_,fun _ _ => drained,?_⟩,?_⟩
  · cases kind <;> simpa only [Callbacks,same 24 64 (by decide),same 80 64 (by decide),same 64 64 (by decide),same 72 64 (by decide)] using current.callbacks
  · rw [same 8 64 (by decide),same 16 64 (by decide)]; exact current.readBounds
  · rcases changed with fail|success
    · rw [fail]; have clear := failedReset (c:=c) access; exact .inl ⟨clear.base,clear.pos,clear.end_⟩
    · rw [success]; exact completedBounds current access
  · intro _; rw [same 8 64 (by decide),same 16 64 (by decide)]; exact current.noPendingRead which
  · unfold pending; rw [drained]; exact Nat.sub_self _

/-- Both callback implementations preserve the FILE representation when they
    restore or clear its output window after the kernel reply. -/
theorem streamOfReset {c : Call} {m dst : KernelData} {kind : FileKind}
    (rep : FileRep c.mem (file c) kind) (which : kind=.stdout ∨ kind=.stderr)
    (fileAccess : FileAccess c.mem (file c)) (overall : Memory.space dst=Memory.space c.mem)
    (view : Memory.space m=Memory.space c.mem)
    (orig : ∀ off bits, 0<bits/8 → off+bits/8≤fileBytes →
      field m (file c) off bits=field c.mem (file c) off bits)
    (changed : dst=failed c m ∨ dst=completed c m) :
    FileRep dst (file c) kind ∧ pending dst (file c)=0 :=
  streamAfterReset rep which fileAccess overall ⟨m,view,orig,changed⟩

/-- The actual FILE is valid after every ordinary writer reply, with error
flags masked as in FileRep and no pending data after success or failure. -/
theorem Post.stream {a o rs kind} (post : Post a o rs) (ready : Ready a)
    (rep : FileRep a.caller.mem (file a.caller) kind) (which : kind=.stdout ∨ kind=.stderr)
    (apart : ∀ w∈errnoRanges a.caller, Apart a.caller.mem (file a.caller) fileBytes w.1 w.2) :
    FileRep o.store (file a.caller) kind ∧ pending o.store (file a.caller)=0 := by
  exact streamAfterReset rep which ready.input.access (post.boundary ready).2.1 (post.beforeReset ready apart)

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
